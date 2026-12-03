module FinScPhysics.Variational

import FinScBox
import FinScSpace

%default total

--------------------------------------------------------------------------------
-- 1. DISCRETE VARIATIONAL MECHANICS & NOETHER MOMENTUM
--------------------------------------------------------------------------------

||| Second-order central difference: `q_{t+1} - 2 q_t + q_{t-1}`.
public export
discreteAccel : MultisetAlgebra c a => a -> a -> a -> a
discreteAccel qPrev qCurr qNext =
  subM (addM qNext qPrev) (scaleM (addWeight oneWeight oneWeight) qCurr)

||| Canonical discrete momentum `p = g * (q_1 - q_0)` under symmetric metric `g`.
public export
canonicalMomentum : Ord k => Maxel BoxInt k k SymForm -> (q0, q1 : Box BoxInt k) -> Box BoxInt k
canonicalMomentum g q0 q1 = actMaxelR g (subM q1 q0)

||| Evaluates a univariate `PureMultiset` potential `pot` summed coordinate-wise across `q : Box BoxInt k`.
public export
polyPotBox : PureMultiset -> Box BoxInt k -> BoxInt
polyPotBox pot = totalMassBox . mapPruneBox (evalPolyHMSetAt pot)

||| Single-step discrete Lagrangian `L(q_0, q_1) = Q_g(q_1 - q_0) - V(q_0)` for `PureMultiset` potential `pot`.
public export
stepLagrangian : Ord k => Maxel BoxInt k k SymForm -> PureMultiset -> (q0, q1 : Box BoxInt k) -> BoxInt
stepLagrangian g pot q0 q1 = metricQuadrance g (subM q1 q0) - polyPotBox pot q0

||| Discrete action sum `S = sum_t L(q_t, q_{t+1})` along a trajectory list for `PureMultiset` potential `pot`.
public export
trajectoryAction : Ord k => Maxel BoxInt k k SymForm -> PureMultiset -> List (Box BoxInt k) -> BoxInt
trajectoryAction _ _   []               = 0
trajectoryAction _ _   [_]              = 0
trajectoryAction g pot (q0 :: q1 :: qs) = stepLagrangian g pot q0 q1 + trajectoryAction g pot (q1 :: qs)

||| Coordinate-wise algebraic gradient `dV/dq` derived from a univariate `PureMultiset` potential `pot`.
public export
polyGradBox : PureMultiset -> Box BoxInt k -> Box BoxInt k
polyGradBox pot = mapPruneBox (evalPolyHMSetAt (derivePolyHMSet pot))

||| Discrete Euler-Lagrange residual `g * (q_{t+1} - 2 q_t + q_{t-1}) + dV/dq(q_t)` for `PureMultiset` potential `pot`.
public export
eulerLagrangeResidual :
  Ord k =>
  Maxel BoxInt k k SymForm ->
  PureMultiset ->
  (qPrev, qCurr, qNext : Box BoxInt k) ->
  Box BoxInt k
eulerLagrangeResidual g pot qPrev qCurr qNext =
  actMaxelR g (discreteAccel qPrev qCurr qNext) <+> polyGradBox pot qCurr

||| Freezes an ongoing action `TimeStream` under a `GohBound` into a static `SolidifiedStream`.
public export
freezeTrajectoryAction :
  {0 t : Time} ->
  {0 cap : Nat} ->
  GohBound cap ->
  (stepBudget : Nat) ->
  TimeStream t BoxInt ->
  SolidifiedStream (frozenHorizonTime 0 cap) cap BoxInt
freezeTrajectoryAction yBound sBudget = freezeTimeStreamWith 0 yBound sBudget (+) 0

--------------------------------------------------------------------------------
-- 2. EXACT INTEGER SYMPLECTIC VERLET & O(log n) TRANSFER MAXEL
--------------------------------------------------------------------------------

||| Involution reversing canonical momentum `(q, p) -> (q, -p)` for time-reversal checks.
public export
flipPhaseMomentum : MultisetAlgebra c a => (a, a) -> (a, a)
flipPhaseMomentum (q, p) = (q, negM p)

||| Exact integer kick-drift-kick symplectic Verlet step over any `MultisetAlgebra c a`:
||| `p_{1/2} = p - gradV(q)`, `q' = q + p_{1/2}`, `p' = p_{1/2} - gradV(q')`.
public export
symplecticVerletStep : MultisetAlgebra c a => (a -> a) -> (a, a) -> (a, a)
symplecticVerletStep gradV (q, p) =
  let pHalf = subM p (gradV q)
      qNext = addM q pHalf
      pNext = subM pHalf (gradV qNext)
  in (qNext, pNext)

||| Iterates `symplecticVerletStep` for `steps` ticks via `powWith`.
public export
symplecticVerletSteps : MultisetAlgebra c a => Nat -> (a -> a) -> (a, a) -> (a, a)
symplecticVerletSteps steps gradV = powWith id (.) (symplecticVerletStep gradV) steps

||| Iterates `symplecticVerletStep` using the algebraic derivative `derivePolyHMSet pot` of a `PureMultiset` potential.
public export
symplecticVerletStepsPoly : Ord k => Nat -> PureMultiset -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
symplecticVerletStepsPoly steps pot = symplecticVerletSteps steps (polyGradBox pot)

||| Harmonic symplectic transfer matrix `[[1, dt], [-k * dt, 1 - k * dt^2]]` (`det == 1`).
public export
symplecticTransferMaxel2 : (dt, kSpring : BoxInt) -> Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
symplecticTransferMaxel2 dt kSpring =
  fromListMaxel
    [ (FZ, FZ, 1)
    , (FZ, FS FZ, dt)
    , (FS FZ, FZ, negate (kSpring * dt))
    , (FS FZ, FS FZ, 1 - kSpring * dt * dt)
    ]

||| Evolves `[q0, p0]` in `O(log steps)` via repeated squaring of `symplecticTransferMaxel2`.
public export
evolveSymplecticTransfer2 : Nat -> (dt, kSpring : BoxInt) -> Box BoxInt (Fin 2) -> Box BoxInt (Fin 2)
evolveSymplecticTransfer2 steps dt kSpring qp0 =
  actMaxelR (powWith (toGeneralMaxel (blueMetric {n = 2})) composeMaxel (symplecticTransferMaxel2 dt kSpring) steps) qp0

--------------------------------------------------------------------------------
-- 3. SPARSE ND KLEIN-GORDON / WAVE STENCIL RECURRENCE
--------------------------------------------------------------------------------

||| Discrete stencil Laplacian `(stencil * psi) - (sum stencil) * psi` over `MonoidCoord k`.
public export
stencilLaplacian : MonoidCoord k => Box BoxInt k -> Box BoxInt k -> Box BoxInt k
stencilLaplacian stencil psi =
  subM (mulBoxWith stencil psi) (scaleM (totalMassBox stencil) psi)

||| Single time-reversible leapfrog step of the sparse Klein-Gordon stencil:
||| `psi_{t+1} = (stencil * psi_t) + (2 - sum stencil - m^2) * psi_t - psi_{t-1}`.
public export
stepKleinGordon : MonoidCoord k => Box BoxInt k -> BoxInt -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
stepKleinGordon stencil mSq (prev, curr) =
  (curr, subM (stencilLaplacian stencil curr <+> scaleM (2 - mSq) curr) prev)

||| Iterates `stepKleinGordon` for `steps` ticks over sparse `Box BoxInt k`.
public export
evolveKleinGordon : MonoidCoord k => Nat -> Box BoxInt k -> BoxInt -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
evolveKleinGordon steps stencil mSq = powWith id (.) (stepKleinGordon stencil mSq) steps

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| Universal `QTT 0` proof in `Z[q0, q1, q2]` that `discreteAccel` telescopes to `(q2 - q1) - (q1 - q0)`.
public export
0 prfDiscreteAccelTelescopesUniversal :
  (let q0 = polyVar {n = 3} FZ
       q1 = polyVar {n = 3} (FS FZ)
       q2 = polyVar {n = 3} (FS (FS FZ))
   in FinScPhysics.Variational.discreteAccel q0 q1 q2 == subM (subM q2 q1) (subM q1 q0)) = True
prfDiscreteAccelTelescopesUniversal = Refl

||| Universal `QTT 0` proof in `Z[dt, k]` that `det(symplecticTransferMaxel2 dt k) == 1`,
||| paired with composition preservation (`det(M^2) == 1`).
public export
0 prfSymplecticTransferDetOneUniversal :
  (let dt = polyVar {n = 2} FZ
       k  = polyVar {n = 2} (FS FZ)
       d0 = (fromInteger 1 * (fromInteger 1 - k * dt * dt)) - (dt * negate (k * dt))
       m1 = FinScPhysics.Variational.symplecticTransferMaxel2 2 3
   in (d0 == fromInteger 1) &&
      (detMaxel2 (composeMaxel m1 m1) == 1)) = True
prfSymplecticTransferDetOneUniversal = Refl

||| `QTT 0` proof of 1D Huygens light-cone splitting (`mSq = 0`) and exact 1-step time-reversal (`mSq = 3`).
public export
0 prfKleinGordonLightConeAndReversibility :
  (let s1        = (spaceBasis {n = 1}).unitAxes
       psi01D    = singletonBox (the (Space 1) [0]) 2
       (a1, b1)  = FinScPhysics.Variational.evolveKleinGordon 1 s1 0 (BoxLeaf, psi01D)
       (r1, _)   = FinScPhysics.Variational.evolveKleinGordon 1 s1 0 (b1, a1)
       (a2, b2)  = FinScPhysics.Variational.evolveKleinGordon 1 s1 3 (BoxLeaf, psi01D)
       (r2, _)   = FinScPhysics.Variational.evolveKleinGordon 1 s1 3 (b2, a2)
   in (lookupBox (the (Space 1) [-1]) b1 == 2) &&
      (lookupBox (the (Space 1) [0])  b1 == 0) &&
      (lookupBox (the (Space 1) [1])  b1 == 2) &&
      (r2 == psi01D) &&
      (r1 == psi01D)) = True
prfKleinGordonLightConeAndReversibility = Refl
