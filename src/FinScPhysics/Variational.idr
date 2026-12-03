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

||| Exact integer kick-drift-kick symplectic Verlet step derived from `PureMultiset` potential `pot`:
||| `p_{1/2} = p - gradV(q)`, `q' = q + p_{1/2}`, `p' = p_{1/2} - gradV(q')`.
public export
symplecticVerletStep : Ord k => PureMultiset -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
symplecticVerletStep pot (q, p) =
  let grad  = polyGradBox pot
      pHalf = subM p (grad q)
      qNext = addM q pHalf
      pNext = subM pHalf (grad qNext)
  in (qNext, pNext)

||| Iterates `symplecticVerletStep` for `steps` ticks via `iterateN`.
public export
symplecticVerletSteps : Ord k => Nat -> PureMultiset -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
symplecticVerletSteps steps pot = iterateN steps (symplecticVerletStep pot)

||| Block-structured N-DOF symplectic harmonic transfer `Maxel` over `(Fin 2, k)` for domain
||| `dom : Box d k` and symmetric stiffness `kStiff : Maxel BoxInt k k SymForm`:
||| `[[I_k, dt * I_k], [-dt * K, I_k - dt^2 * K]]` (`kroneckerMaxel` composition).
public export
symplecticTransferMaxel :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Box d k ->
  (dt : BoxInt) ->
  Maxel BoxInt k k SymForm ->
  Maxel BoxInt (Fin 2, k) (Fin 2, k) GeneralForm
symplecticTransferMaxel dom dt kStiff =
  let idK = toGeneralMaxel (idMaxelOn dom)
      kG  = toGeneralMaxel kStiff
  in kroneckerMaxel (fromListMaxel [(FZ, FZ, 1), (FZ, FS FZ, dt)]) idK <+>
     kroneckerMaxel (singletonMaxelEdge (FS FZ) (FS FZ) 1) idK <+>
     kroneckerMaxel (fromListMaxel [(FS FZ, FZ, negate dt), (FS FZ, FS FZ, negate (dt * dt))]) kG

||| Evolves `(q0, p0) : Box BoxInt (Fin 2, k)` in `O(log steps)` via repeated squaring of `symplecticTransferMaxel`.
public export
evolveSymplecticTransfer :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Nat ->
  Box d k ->
  (dt : BoxInt) ->
  Maxel BoxInt k k SymForm ->
  Box BoxInt (Fin 2, k) ->
  Box BoxInt (Fin 2, k)
evolveSymplecticTransfer steps dom dt kStiff qp0 =
  let idFull = kroneckerMaxel (toGeneralMaxel (blueMetric {n = 2})) (toGeneralMaxel (idMaxelOn dom))
  in actMaxelR (powWith idFull composeMaxel (symplecticTransferMaxel dom dt kStiff) steps) qp0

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
evolveKleinGordon steps stencil mSq = iterateN steps (stepKleinGordon stencil mSq)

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

||| Universal `QTT 0` proof in `Z[dt, k]` that `det(T(dt, k)) == 1`,
||| paired with composition preservation (`det(T(2, 3)^2) == 1`) on `symplecticTransferMaxel`.
public export
0 prfSymplecticTransferDetOneUniversal :
  (let dt  = polyVar {n = 2} FZ
       k   = polyVar {n = 2} (FS FZ)
       d0  = (fromInteger 1 * (fromInteger 1 - k * dt * dt)) - (dt * negate (k * dt))
       dom = singletonBox (the (Fin 1) FZ) (MkBoxInt 1)
       m1  = FinScPhysics.Variational.symplecticTransferMaxel dom 2 (singletonMaxelEdge FZ FZ 3)
       m2  = composeMaxel m1 m1
       det2 = lookupMaxel (FZ, FZ) (FZ, FZ) m2 * lookupMaxel (FS FZ, FZ) (FS FZ, FZ) m2 -
              lookupMaxel (FZ, FZ) (FS FZ, FZ) m2 * lookupMaxel (FS FZ, FZ) (FZ, FZ) m2
   in (d0 == fromInteger 1) && (det2 == 1)) = True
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
