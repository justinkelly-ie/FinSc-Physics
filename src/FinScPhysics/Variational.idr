module FinScPhysics.Variational

import FinScBox
import FinScSpaceTime

%default total

--------------------------------------------------------------------------------
-- 1. DISCRETE VARIATIONAL MECHANICS & NOETHER MOMENTUM
--------------------------------------------------------------------------------

||| Second-order central difference: `q_{t+1} - 2 q_t + q_{t-1}`.
public export
discreteAccel : ZeroGroup a => a -> a -> a -> a
discreteAccel qPrev qCurr qNext =
  subM (addM qNext qPrev) (addM qCurr qCurr)

||| Canonical discrete momentum `p = g * (q_1 - q_0)` under symmetric metric `g`.
public export
canonicalMomentum : Ord k => Box (Box BoxInt k) k -> (q0, q1 : Box BoxInt k) -> Box BoxInt k
canonicalMomentum g q0 q1 = actNestedR g (subM q1 q0)

||| Evaluates a univariate `(RecBox BoxInt)` potential `pot` summed coordinate-wise across `q : Box BoxInt k`.
public export
polyPotBox : (RecBox BoxInt) -> Box BoxInt k -> BoxInt
polyPotBox pot = totalMassBox . mapPruneBox (evalPolyAt pot)

||| Single-step discrete Lagrangian `L(q_0, q_1) = Q_g(q_1 - q_0) - V(q_0)` for `(RecBox BoxInt)` potential `pot`.
public export
stepLagrangian : Ord k => Box (Box BoxInt k) k -> (RecBox BoxInt) -> (q0, q1 : Box BoxInt k) -> BoxInt
stepLagrangian g pot q0 q1 = metricQuadrance g (subM q1 q0) - polyPotBox pot q0

||| Discrete action sum `S = sum_{t = 0 .. n-2} L(q_t, q_{t+1})` over a finite trajectory `Box (Box BoxInt k) (Fin n)`.
public export
trajectoryAction : {n : Nat} -> Ord k => Box (Box BoxInt k) k -> RecBox BoxInt -> Box (Box BoxInt k) (Fin n) -> BoxInt
trajectoryAction {n = Z}         _ _   _    = 0
trajectoryAction {n = S Z}       _ _   _    = 0
trajectoryAction {n = S (S rem)} g pot traj = go rem id 0
  where
    go : (m : Nat) -> (Fin (S (S m)) -> Fin (S (S rem))) -> BoxInt -> BoxInt
    go Z     inj acc = acc + stepLagrangian g pot (lookupBox (inj FZ) traj) (lookupBox (inj (FS FZ)) traj)
    go (S s) inj acc =
      let stepL = stepLagrangian g pot (lookupBox (inj FZ) traj) (lookupBox (inj (FS FZ)) traj)
      in go s (inj . FS) (acc + stepL)

||| Coordinate-wise algebraic gradient `dV/dq` derived from a univariate `(RecBox BoxInt)` potential `pot`.
public export
polyGradBox : (RecBox BoxInt) -> Box BoxInt k -> Box BoxInt k
polyGradBox pot = mapPruneBox (evalPolyAt (derivePoly pot))

||| Discrete Euler-Lagrange residual `g * (q_{t+1} - 2 q_t + q_{t-1}) + dV/dq(q_t)` for `(RecBox BoxInt)` potential `pot`.
public export
eulerLagrangeResidual :
  Ord k =>
  Box (Box BoxInt k) k ->
  (RecBox BoxInt) ->
  (qPrev, qCurr, qNext : Box BoxInt k) ->
  Box BoxInt k
eulerLagrangeResidual g pot qPrev qCurr qNext =
  actNestedR g (discreteAccel qPrev qCurr qNext) <+> polyGradBox pot qCurr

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
-- 2. EXACT INTEGER SYMPLECTIC VERLET & O(log n) NESTED TRANSFER OPERATOR
--------------------------------------------------------------------------------

||| Involution reversing canonical momentum `(q, p) -> (q, -p)` for time-reversal checks.
public export
flipPhaseMomentum : ZeroGroup a => (a, a) -> (a, a)
flipPhaseMomentum (q, p) = (q, negM p)

||| Exact integer kick-drift-kick symplectic Verlet step derived from `(RecBox BoxInt)` potential `pot`:
||| `p_{1/2} = p - gradV(q)`, `q' = q + p_{1/2}`, `p' = p_{1/2} - gradV(q')`.
public export
symplecticVerletStep : Ord k => (RecBox BoxInt) -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
symplecticVerletStep pot (q, p) =
  let grad  = polyGradBox pot
      pHalf = subM p (grad q)
      qNext = addM q pHalf
      pNext = subM pHalf (grad qNext)
  in (qNext, pNext)

||| Iterates `symplecticVerletStep` for `steps` ticks via `iterateN`.
public export
symplecticVerletSteps : Ord k => Nat -> (RecBox BoxInt) -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
symplecticVerletSteps steps pot = iterateN steps (symplecticVerletStep pot)

||| Block-structured N-DOF symplectic harmonic transfer `Box` over `(Fin 2, k)` for domain
||| `dom : Box d k` and symmetric stiffness `kStiff : Box (Box BoxInt k) k`:
||| `[[I_k, dt * I_k], [-dt * K, I_k - dt^2 * K]]` (`kroneckerNested` composition).
public export
symplecticTransferBox :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Box d k ->
  (dt : BoxInt) ->
  Box (Box BoxInt k) k ->
  Box (Box BoxInt (Fin 2, k)) (Fin 2, k)
symplecticTransferBox dom dt kStiff =
  let idK : Box (Box BoxInt k) k
      idK = idNestedOn dom
  in kroneckerNested (fromListNestedBox [(FZ, FZ, MkBoxInt 1), (FZ, FS FZ, dt), (FS FZ, FS FZ, MkBoxInt 1)]) idK <+>
     kroneckerNested (fromListNestedBox [(FS FZ, FZ, negate dt), (FS FZ, FS FZ, negate (dt * dt))]) kStiff

||| Evolves `(q0, p0) : Box BoxInt (Fin 2, k)` in `O(log steps)` via repeated squaring of `symplecticTransferBox`.
public export
evolveSymplecticTransfer :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Nat ->
  Box d k ->
  (dt : BoxInt) ->
  Box (Box BoxInt k) k ->
  Box BoxInt (Fin 2, k) ->
  Box BoxInt (Fin 2, k)
evolveSymplecticTransfer steps dom dt kStiff qp0 =
  let idFull = kroneckerNested (blueMetric {n = 2}) (the (Box (Box BoxInt k) k) (idNestedOn dom))
  in actNestedR (powWith idFull composeNested (symplecticTransferBox dom dt kStiff) steps) qp0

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
||| paired with composition preservation (`det(T(2, 3)^2) == 1`) on `symplecticTransferBox`.
public export
0 prfSymplecticTransferDetOneUniversal :
  (let dt  = polyVar {n = 2} FZ
       k   = polyVar {n = 2} (FS FZ)
       d0  = (fromInteger 1 * (fromInteger 1 - k * dt * dt)) - (dt * negate (k * dt))
       dom = singletonBox (the (Fin 1) FZ) (MkBoxInt 1)
       m1  = FinScPhysics.Variational.symplecticTransferBox dom 2 (singletonNestedBox FZ FZ (MkBoxInt 3))
       m2  = composeNested m1 m1
   in (d0 == fromInteger 1) && (detOn (setBox (FZ, FZ) OneBit (singletonBox (FS FZ, FZ) OneBit)) m2 == 1)) = True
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
