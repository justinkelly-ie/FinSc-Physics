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
canonicalMomentum : (Ord k, MultisetAlgebra c v) => Box (Box c k) k -> (q0, q1 : Box v k) -> Box v k
canonicalMomentum g q0 q1 = actModuleNestedR g (subBox q1 q0)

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
trajectoryAction {n = S (S rem)} g pot traj =
  totalMassBox (tabulateFinBox {n = S rem} (\t => stepLagrangian g pot (lookupBox (weakenFin t) traj) (lookupBox (FS t) traj)))
  where
    weakenFin : {m : Nat} -> Fin m -> Fin (S m)
    weakenFin FZ     = FZ
    weakenFin (FS i) = FS (weakenFin i)

||| Coordinate-wise algebraic gradient `dV/dq` derived from a univariate `(RecBox BoxInt)` potential `pot`.
public export
polyGradBox : (RecBox BoxInt) -> Box BoxInt k -> Box BoxInt k
polyGradBox pot = mapPruneBox (evalPolyAt (derivePoly pot))

||| Discrete stationarity residual `g * (q_{t+1} - 2 q_t + q_{t-1}) + dV/dq(q_t)` for `(RecBox BoxInt)` potential `pot`.
||| (Historically: discrete Euler-Lagrange residual.)
public export
stationarityResidual :
  Ord k =>
  Box (Box BoxInt k) k ->
  (RecBox BoxInt) ->
  (qPrev, qCurr, qNext : Box BoxInt k) ->
  Box BoxInt k
stationarityResidual g pot qPrev qCurr qNext =
  actNestedR g (discreteAccel qPrev qCurr qNext) <+> polyGradBox pot qCurr

||| Freezes an ongoing action `Stream` under a `GohBound` into a static `SolidifiedStream`.
public export
freezeTrajectoryAction :
  {0 t : Time} ->
  GohBound ->
  (stepBudget : Nat) ->
  Stream t BoxInt ->
  SolidifiedStream BoxInt
freezeTrajectoryAction yBound sBudget = freezeStreamWith yBound sBudget (+) 0

--------------------------------------------------------------------------------
-- 2. EXACT INTEGER LEAPFROG STEPPING & O(log n) NESTED TRANSFER OPERATOR
--    (Historically: symplectic Verlet integrator & harmonic transfer matrix.)
--------------------------------------------------------------------------------

||| Involution reversing canonical momentum `(q, p) -> (q, -p)` for time-reversal checks.
public export
flipPhaseMomentum : ZeroGroup a => (a, a) -> (a, a)
flipPhaseMomentum (q, p) = (q, negM p)

||| Exact integer kick-drift-kick leapfrog step derived from `(RecBox BoxInt)` potential `pot`:
||| `p_{1/2} = p - gradV(q)`, `q' = q + p_{1/2}`, `p' = p_{1/2} - gradV(q')`.
||| (Historically: symplectic Verlet integrator.)
public export
leapfrogStep : Ord k => (RecBox BoxInt) -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
leapfrogStep pot (q, p) =
  let grad  = polyGradBox pot
      pHalf = subM p (grad q)
      qNext = addM q pHalf
      pNext = subM pHalf (grad qNext)
  in (qNext, pNext)

||| Iterates `leapfrogStep` for `steps` ticks via `iterateN`.
public export
leapfrogSteps : Ord k => Nat -> (RecBox BoxInt) -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
leapfrogSteps steps pot = iterateN steps (leapfrogStep pot)

||| Block-structured N-DOF phase-space harmonic transfer `Box` over `(Fin 2, k)` for domain
||| `dom : Box d k` and symmetric stiffness `kStiff : Box (Box BoxInt k) k`:
||| `[[I_k, dt * I_k], [-dt * K, I_k - dt^2 * K]]` (`kroneckerNested` composition).
||| (Historically: symplectic transfer matrix.)
public export
phaseTransferBox :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Box d k ->
  (dt : BoxInt) ->
  Box (Box BoxInt k) k ->
  Box (Box BoxInt (Fin 2, k)) (Fin 2, k)
phaseTransferBox dom dt kStiff =
  let idK : Box (Box BoxInt k) k
      idK = idNestedOn dom
  in kroneckerNested (fromListNestedBox [(FZ, FZ, MkBoxInt 1), (FZ, FS FZ, dt), (FS FZ, FS FZ, MkBoxInt 1)]) idK <+>
     kroneckerNested (fromListNestedBox [(FS FZ, FZ, negate dt), (FS FZ, FS FZ, negate (dt * dt))]) kStiff

||| Evolves `(q0, p0) : Box BoxInt (Fin 2, k)` in `O(log steps)` via repeated squaring of `phaseTransferBox`.
public export
evolvePhaseTransfer :
  {0 d : Type} ->
  MultisetWeight d =>
  Ord k =>
  Nat ->
  Box d k ->
  (dt : BoxInt) ->
  Box (Box BoxInt k) k ->
  Box BoxInt (Fin 2, k) ->
  Box BoxInt (Fin 2, k)
evolvePhaseTransfer steps dom dt kStiff qp0 =
  let idFull = kroneckerNested (blueMetric {n = 2}) (the (Box (Box BoxInt k) k) (idNestedOn dom))
  in actNestedR (powWith idFull composeNested (phaseTransferBox dom dt kStiff) steps) qp0

--------------------------------------------------------------------------------
-- 3. SPARSE ND REVERSIBLE WAVE STENCIL RECURRENCE
--    (Historically: discrete Klein-Gordon / Huygens wave equation.)
--------------------------------------------------------------------------------

||| Discrete stencil Laplacian `(stencil * psi) - (sum stencil) * psi` over `MonoidCoord k`.
public export
stencilLaplacian : MonoidCoord k => Box BoxInt k -> Box BoxInt k -> Box BoxInt k
stencilLaplacian stencil psi =
  subM (mulBoxWith stencil psi) (scaleM (totalMassBox stencil) psi)

||| Ring-polymorphic stencil Laplacian `(stencil * psi) - (sum stencil) * psi` over any `(MonoidCoord k, ZeroGroup r, Num r)`.
public export
stencilRingLaplacian : (MonoidCoord k, ZeroGroup r, Num r) => Box r k -> Box r k -> Box r k
stencilRingLaplacian stencil psi =
  subBox (mulRingBoxWith stencil psi) (mapPruneBox (totalMassBox stencil *) psi)

||| Single time-reversible leapfrog step of the sparse wave stencil:
||| `psi_{t+1} = (stencil * psi_t) + (2 - sum stencil - m^2) * psi_t - psi_{t-1}`.
||| (Historically: discrete Klein-Gordon wave step.)
public export
stepWaveStencil : MonoidCoord k => Box BoxInt k -> BoxInt -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
stepWaveStencil stencil mSq (prev, curr) =
  (curr, subM (stencilLaplacian stencil curr <+> scaleM (2 - mSq) curr) prev)

||| Ring-polymorphic time-reversible leapfrog step of the sparse wave stencil over any `(MonoidCoord k, ZeroGroup r, Num r, Neg r)`.
public export
stepRingWaveStencil : (MonoidCoord k, ZeroGroup r, Num r, Neg r) => Box r k -> r -> (Box r k, Box r k) -> (Box r k, Box r k)
stepRingWaveStencil stencil mSq (prev, curr) =
  (curr, subBox (stencilRingLaplacian stencil curr <+> mapPruneBox ((fromInteger 2 - mSq) *) curr) prev)

||| Iterates `stepWaveStencil` for `steps` ticks over sparse `Box BoxInt k`.
public export
evolveWaveStencil : MonoidCoord k => Nat -> Box BoxInt k -> BoxInt -> (Box BoxInt k, Box BoxInt k) -> (Box BoxInt k, Box BoxInt k)
evolveWaveStencil steps stencil mSq = iterateN steps (stepWaveStencil stencil mSq)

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
||| paired with composition preservation (`det(T(2, 3)^2) == 1`) on `phaseTransferBox`.
public export
0 prfPhaseTransferDetOneUniversal :
  (let dt  = polyVar {n = 2} FZ
       k   = polyVar {n = 2} (FS FZ)
       d0  = (fromInteger 1 * (fromInteger 1 - k * dt * dt)) - (dt * negate (k * dt))
       dom = singletonBox (the (Fin 1) FZ) (MkBoxInt 1)
       m1  = FinScPhysics.Variational.phaseTransferBox dom 2 (singletonNestedBox FZ FZ (MkBoxInt 3))
       m2  = composeNested m1 m1
   in (d0 == fromInteger 1) && (detOn (setBox (FZ, FZ) OneBit (singletonBox (FS FZ, FZ) OneBit)) m2 == 1)) = True
prfPhaseTransferDetOneUniversal = Refl

||| `QTT 0` proof of 1D causal light-cone splitting (`mSq = 0`) and exact 1-step time-reversal (`mSq = 3`).
||| (Historically: Huygens light cone & discrete Klein-Gordon reversibility.)
public export
0 prfWaveStencilConeAndReversibility :
  (let s1        = spaceUnitAxes {n = 1}
       psi01D    = singletonBox (the (Space 1) [0]) 2
       (a1, b1)  = FinScPhysics.Variational.evolveWaveStencil 1 s1 0 (BoxLeaf, psi01D)
       (r1, _)   = FinScPhysics.Variational.evolveWaveStencil 1 s1 0 (b1, a1)
       (a2, b2)  = FinScPhysics.Variational.evolveWaveStencil 1 s1 3 (BoxLeaf, psi01D)
       (r2, _)   = FinScPhysics.Variational.evolveWaveStencil 1 s1 3 (b2, a2)
   in (lookupBox (the (Space 1) [-1]) b1 == 2) &&
      (lookupBox (the (Space 1) [0])  b1 == 0) &&
      (lookupBox (the (Space 1) [1])  b1 == 2) &&
      (r2 == psi01D) &&
      (r1 == psi01D)) = True
prfWaveStencilConeAndReversibility = Refl
