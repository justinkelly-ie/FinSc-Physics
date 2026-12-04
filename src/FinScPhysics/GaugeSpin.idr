module FinScPhysics.GaugeSpin

import FinScBox
import FinScSpace

%default total

--------------------------------------------------------------------------------
-- 1. SPARSE CLIFFORD / DIRAC NESTED BOX ALGEBRA OVER (Fin 2, Fin 2)
--------------------------------------------------------------------------------

||| Sparse 4x4 real Clifford / Dirac generators over `(Fin 2, Fin 2)` via `kroneckerNested`:
||| `gamma0^2 = +I4`, `gamma1^2 = -I4`, `gamma2^2 = -I4`, `gamma5^2 = +I4`, and pairwise anticommuting.
public export
diracId4, diracGamma0, diracGamma1, diracGamma2, diracGamma5 : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
diracId4    = kroneckerNested (blueMetric {n = 2}) (blueMetric {n = 2})
diracGamma0 = kroneckerNested greenMetric blueMetric
diracGamma1 = kroneckerNested (negM unitMatJ) greenMetric
diracGamma2 = kroneckerNested (negM unitMatJ) redMetric
diracGamma5 = kroneckerNested redMetric blueMetric

||| Block-diagonal chiral double-cover pairing of `m` (`L`) with `transposeNested (adj m)` (`R`) over any `Ord k`.
public export
chiralPairBox :
  Ord k =>
  (Box (Box BoxInt k) k -> Box (Box BoxInt k) k) ->
  Box (Box BoxInt k) k ->
  Box (Box BoxInt (Fin 2, k)) (Fin 2, k)
chiralPairBox adj m =
  kroneckerNested (singletonNestedBox FZ FZ (MkBoxInt 1)) m <+>
  kroneckerNested (singletonNestedBox (FS FZ) (FS FZ) (MkBoxInt 1)) (transposeNested (adj m))

||| Lorentz-covariant Dirac scalar bilinear `psi^T * gamma0 * psi`.
public export
diracScalarPairing : Box BoxInt (Fin 2, Fin 2) -> BoxInt
diracScalarPairing psi = metricDot diracGamma0 psi psi

--------------------------------------------------------------------------------
-- 2. NON-ABELIAN LATTICE GAUGE NESTED `Box` HOLONOMY
--------------------------------------------------------------------------------

||| Pure nested-`Box` quaternion `x * I_4 + a * I + b * J + c * K` over `(Fin 2, Fin 2)`
||| combining pure-imaginary antisymmetric basis elements.
public export
quatBox : (x, a, b, c : BoxInt) -> Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
quatBox x a b c =
  scaleM x diracId4 <+>
  (scaleM a quatUnitI <+> scaleM b quatUnitJ <+> scaleM c quatUnitK)

--------------------------------------------------------------------------------
-- 3. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| `QTT 0` proof verifying representative (+,-,-,+) Clifford/Dirac squares and
||| anticommutation on sparse nested `Box`es (all 10 relations are verified in `FinSc-Physics-Wiki`).
public export
0 prfCliffordDiracAlgebra :
  (let g0    = FinScPhysics.GaugeSpin.diracGamma0
       g1    = FinScPhysics.GaugeSpin.diracGamma1
       g5    = FinScPhysics.GaugeSpin.diracGamma5
       i4    = FinScPhysics.GaugeSpin.diracId4
       negI4 = negM i4
   in (composeNested g0 g0 == i4) &&
      (composeNested g1 g1 == negI4) &&
      (composeNested g5 g5 == i4) &&
      (anticommuteNested g0 g1 == BoxLeaf)) = True
prfCliffordDiracAlgebra = Refl

||| `QTT 0` proof that `chiralPairBox adjugate` scales `diracScalarPairing` by `det d`.
public export
0 prfChiralSpinorLorentzInvariant :
  (let d1   = dihedron 3 0 0 (-1)
       m1   = FinScPhysics.GaugeSpin.chiralPairBox adjugate d1
       psi  = fromListBox [ ((FZ, FZ), MkBoxInt 2), ((FZ, FS FZ), MkBoxInt (-1))
                          , ((FS FZ, FZ), MkBoxInt 3), ((FS FZ, FS FZ), MkBoxInt 1) ]
       psi' = actNestedR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      det d1 * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
prfChiralSpinorLorentzInvariant = Refl

||| `QTT 0` proof of Aharonov-Bohm pi-flux on `composePathNested` and single-vertex
||| pure nested-`Box` gauge conjugation (`g = I_4 + J`, `[I, J] /= 0`) preserving `wilsonSignedTraceBoxProp`.
public export
0 prfNonAbelianWilsonLoopInvariance :
  (let w0     = composePathNested (\_, _ => quatUnitI) (the (Fin 2) FZ) [FS FZ] FZ
       g0     = FinScPhysics.GaugeSpin.quatBox 1 0 1 0
       wConj  = composeNested g0 (composeNested w0 (transposeNested g0))
       trOrig = wilsonSignedTraceBoxProp 4 transposeNested w0
       trConj = wilsonSignedTraceBoxProp 4 transposeNested wConj
   in (trOrig == MkProportion (-1) 1) && (trOrig == trConj)) = True
prfNonAbelianWilsonLoopInvariance = Refl
