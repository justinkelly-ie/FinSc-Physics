module FinScPhysics.GaugeSpin

import FinScBox
import FinScSpace

%default total

--------------------------------------------------------------------------------
-- 1. ROTOR CONJUGATION & PARITY-CONJUGATE WEYL BLOCK
--------------------------------------------------------------------------------

||| Reverses the bivector sign of a `Rotor`: `conjRotor (x, v) = (x, -v)`.
public export
conjRotor : Rotor -> Rotor
conjRotor r = MkRotor r.rotorScalar (negM r.rotorBivector)

||| Parity-conjugate 2x2 Weyl block `adjugate(D)^T` satisfying the exact composition law
||| `rightChiralMaxel2 (composeRotor redMetric r2 r1) == composeMaxel (rightChiralMaxel2 r2) (rightChiralMaxel2 r1)`.
public export
rightChiralMaxel2 : Rotor -> Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
rightChiralMaxel2 r = transposeMaxel (rotorToDihedronMaxel2 (conjRotor r))

--------------------------------------------------------------------------------
-- 2. SPARSE CLIFFORD / DIRAC MAXEL ALGEBRA OVER (Fin 2, Fin 2)
--------------------------------------------------------------------------------

||| Real 2x2 basis blocks derived directly from `FinScSpace.Geometry.Affine` metrics.
public export
pauliI2, pauliX2, pauliZ2, skewEps2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
pauliI2  = toGeneralMaxel (blueMetric {n = 2})
pauliX2  = toGeneralMaxel greenMetric2
pauliZ2  = toGeneralMaxel (redMetric {n = 2})
skewEps2 = toGeneralMaxel (singletonMaxelEdge {a = Fin 2, b = Fin 2, form = AntisymForm} FZ (FS FZ) 1)

||| Left/Right chiral projectors `(I +/- Z)/2` on the outer block index `Fin 2`.
public export
projL2, projR2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
projL2 = singletonMaxelEdge FZ FZ 1
projR2 = singletonMaxelEdge (FS FZ) (FS FZ) 1

||| Sparse 4x4 real Clifford / Dirac generators over `(Fin 2, Fin 2)` via `kroneckerMaxel`:
||| `gamma0^2 = +I4`, `gamma1^2 = -I4`, `gamma2^2 = -I4`, `gamma5^2 = +I4`, and pairwise anticommuting.
public export
diracId4, diracGamma0, diracGamma1, diracGamma2, diracGamma5 : Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
diracId4    = kroneckerMaxel pauliI2  pauliI2
diracGamma0 = kroneckerMaxel pauliX2  pauliI2
diracGamma1 = kroneckerMaxel skewEps2 pauliX2
diracGamma2 = kroneckerMaxel skewEps2 pauliZ2
diracGamma5 = kroneckerMaxel pauliZ2  pauliI2

||| Anticommutator `{A, B} = A * B + B * A` on `GeneralForm` `Maxel`s.
public export
anticommuteMaxel :
  Ord k =>
  MultisetWeight c =>
  Maxel c k k GeneralForm ->
  Maxel c k k GeneralForm ->
  Maxel c k k GeneralForm
anticommuteMaxel a b = composeMaxel a b <+> composeMaxel b a

||| Block-diagonal 4x4 chiral bispinor double-cover action of a `Rotor`.
public export
chiralRotorMaxel : Rotor -> Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
chiralRotorMaxel r =
  kroneckerMaxel projL2 (rotorToDihedronMaxel2 r) <+>
  kroneckerMaxel projR2 (rightChiralMaxel2 r)

||| Euclidean probability quadrance `psi <.> psi` of a 4-component bispinor.
public export
bispinorQuadrance : Box BoxInt (Fin 2, Fin 2) -> BoxInt
bispinorQuadrance psi = psi <.> psi

||| Lorentz-covariant Dirac scalar bilinear `psi^T * gamma0 * psi`.
public export
diracScalarPairing : Box BoxInt (Fin 2, Fin 2) -> BoxInt
diracScalarPairing psi = psi <.> actMaxelR diracGamma0 psi

--------------------------------------------------------------------------------
-- 3. NON-ABELIAN LATTICE GAUGE ROTOR WILSON-LOOP HOLONOMY
--------------------------------------------------------------------------------

||| Local gauge transformation of a link `U_{uv} -> V_u * U_{uv} * conj(V_v)` under metric `g`.
public export
gaugeTransformLink :
  Maxel BoxInt (Fin 3) (Fin 3) SymForm ->
  (k -> Rotor) ->
  (k -> k -> Rotor) ->
  k -> k -> Rotor
gaugeTransformLink g gaugeAt linkAt u v =
  composeRotor g (gaugeAt u) (composeRotor g (linkAt u v) (conjRotor (gaugeAt v)))

||| Ordered `Rotor` product along a path `u -> vs -> vEnd`.
public export
pathHolonomyRotor :
  Maxel BoxInt (Fin 3) (Fin 3) SymForm ->
  (k -> k -> Rotor) ->
  k -> List k -> k -> Rotor
pathHolonomyRotor _ linkAt u []        vEnd = linkAt u vEnd
pathHolonomyRotor g linkAt u (v :: vs) vEnd =
  composeRotor g (linkAt u v) (pathHolonomyRotor g linkAt v vs vEnd)

||| Closed Wilson-loop `Rotor` holonomy `base -> vs -> base`.
public export
wilsonLoopRotor :
  Maxel BoxInt (Fin 3) (Fin 3) SymForm ->
  (k -> k -> Rotor) ->
  k -> List k -> Rotor
wilsonLoopRotor g linkAt base vs = pathHolonomyRotor g linkAt base vs base

||| Scale-free projective signed trace invariant `sgn(x) * x^2 / N_g(W)` of a Wilson-loop `Rotor`.
public export
wilsonSignedTraceProp : Maxel BoxInt (Fin 3) (Fin 3) SymForm -> Rotor -> Proportion
wilsonSignedTraceProp g w = MkProportion (w.rotorScalar * abs w.rotorScalar) (rotorNorm g w)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| `QTT 0` proof verifying representative (+,-,-,+) Clifford/Dirac squares and
||| anticommutation on sparse `Maxel`s (all 10 relations are verified in `FinSc-Physics-Wiki`).
public export
0 prfCliffordDiracAlgebra :
  (let g0    = FinScPhysics.GaugeSpin.diracGamma0
       g1    = FinScPhysics.GaugeSpin.diracGamma1
       g5    = FinScPhysics.GaugeSpin.diracGamma5
       i4    = FinScPhysics.GaugeSpin.diracId4
       negI4 = negM i4
   in (composeMaxel g0 g0 == i4) &&
      (composeMaxel g1 g1 == negI4) &&
      (composeMaxel g5 g5 == i4) &&
      (FinScPhysics.GaugeSpin.anticommuteMaxel g0 g1 == emptyMaxel)) = True
prfCliffordDiracAlgebra = Refl

||| `QTT 0` proof that `chiralRotorMaxel` scales `diracScalarPairing` by `rotorNorm redMetric r`.
public export
0 prfChiralSpinorLorentzInvariant :
  (let r1  = boostRotorAxis1 3 1
       m1  = FinScPhysics.GaugeSpin.chiralRotorMaxel r1
       psi = setBox (FZ, FZ) 2 $
             setBox (FZ, FS FZ) (-1) $
             setBox (FS FZ, FZ) 3 $
             singletonBox (the (Fin 2, Fin 2) (FS FZ, FS FZ)) 1
       psi' = actMaxelR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      rotorNorm redMetric r1 * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
prfChiralSpinorLorentzInvariant = Refl

||| `QTT 0` proof of Aharonov-Bohm pi-flux on `wilsonLoopRotor` and single-vertex
||| `Rotor` gauge conjugation preserving `wilsonSignedTraceProp`.
public export
0 prfNonAbelianWilsonLoopInvariance :
  (let rot90 : Rotor
       rot90 = spatialRotationRotor 0 1
       linkAt : Fin 2 -> Fin 2 -> Rotor
       linkAt _ _ = rot90
       wOrig  = FinScPhysics.GaugeSpin.wilsonLoopRotor blueMetric linkAt FZ [FS FZ]
       g0     = MkRotor 1 (vec3Box 2 3 (-1))
       wConj  = composeRotor blueMetric g0 (composeRotor blueMetric wOrig (FinScPhysics.GaugeSpin.conjRotor g0))
       trOrig = FinScPhysics.GaugeSpin.wilsonSignedTraceProp blueMetric wOrig
       trConj = FinScPhysics.GaugeSpin.wilsonSignedTraceProp blueMetric wConj
   in (trOrig == MkProportion (-1) 1) && (trOrig == trConj)) = True
prfNonAbelianWilsonLoopInvariance = Refl
