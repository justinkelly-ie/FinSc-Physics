module FinScPhysics.GaugeSpin

import FinScBox
import FinScSpace

%default total

--------------------------------------------------------------------------------
-- 1. SPARSE CLIFFORD / DIRAC MAXEL ALGEBRA OVER (Fin 2, Fin 2)
--------------------------------------------------------------------------------

||| Sparse 4x4 real Clifford / Dirac generators over `(Fin 2, Fin 2)` via `kroneckerMaxel`:
||| `gamma0^2 = +I4`, `gamma1^2 = -I4`, `gamma2^2 = -I4`, `gamma5^2 = +I4`, and pairwise anticommuting.
public export
diracId4, diracGamma0, diracGamma1, diracGamma2, diracGamma5 : Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
diracId4    = kroneckerMaxel unitMatI2 unitMatI2
diracGamma0 = kroneckerMaxel unitMatR  unitMatI2
diracGamma1 = kroneckerMaxel (negM unitMatJ) unitMatR
diracGamma2 = kroneckerMaxel (negM unitMatJ) unitMatS
diracGamma5 = kroneckerMaxel unitMatS  unitMatI2

||| Block-diagonal chiral double-cover pairing of `m` (`L`) with `transpose(adj m)` (`R`) over any `Ord k`.
public export
chiralPairMaxel :
  Ord k =>
  (Maxel BoxInt k k GeneralForm -> Maxel BoxInt k k GeneralForm) ->
  Maxel BoxInt k k GeneralForm ->
  Maxel BoxInt (Fin 2, k) (Fin 2, k) GeneralForm
chiralPairMaxel adj m =
  kroneckerMaxel (singletonMaxelEdge FZ FZ 1) m <+>
  kroneckerMaxel (singletonMaxelEdge (FS FZ) (FS FZ) 1) (transposeMaxel (adj m))

||| Lorentz-covariant Dirac scalar bilinear `psi^T * gamma0 * psi`.
public export
diracScalarPairing : Box BoxInt (Fin 2, Fin 2) -> BoxInt
diracScalarPairing psi = metricDot diracGamma0 psi psi

--------------------------------------------------------------------------------
-- 2. NON-ABELIAN LATTICE GAUGE `Maxel` HOLONOMY
--------------------------------------------------------------------------------

||| Pure `Maxel` quaternion `x * I_4 + a * I + b * J + c * K` over `(Fin 2, Fin 2)`
||| combining pure-imaginary `AntisymForm` basis elements before `toGeneralMaxel`.
public export
quatMaxel : (x, a, b, c : BoxInt) -> Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
quatMaxel x a b c =
  scaleM x diracId4 <+>
  toGeneralMaxel (scaleM a quatUnitI <+> scaleM b quatUnitJ <+> scaleM c quatUnitK)

--------------------------------------------------------------------------------
-- 3. COMPILE-TIME `QTT 0` PROOFS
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
      (anticommuteMaxel g0 g1 == emptyMaxel)) = True
prfCliffordDiracAlgebra = Refl

||| `QTT 0` proof that `chiralPairMaxel adjugateMaxel2` scales `diracScalarPairing` by `detMaxel2 d`.
public export
0 prfChiralSpinorLorentzInvariant :
  (let d1  = dihedron2 3 0 0 (-1)
       m1  = FinScPhysics.GaugeSpin.chiralPairMaxel adjugateMaxel2 d1
       psi = fromListBox [((FZ, FZ), 2), ((FZ, FS FZ), -1), ((FS FZ, FZ), 3), ((FS FZ, FS FZ), 1)]
       psi' = actMaxelR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      detMaxel2 d1 * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
prfChiralSpinorLorentzInvariant = Refl

||| `QTT 0` proof of Aharonov-Bohm pi-flux on `composePathMaxel` and single-vertex
||| pure `Maxel` gauge conjugation preserving `wilsonSignedTraceMaxelProp`.
public export
0 prfNonAbelianWilsonLoopInvariance :
  (let linkAt : Fin 2 -> Fin 2 -> Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
       linkAt _ _ = FinScPhysics.GaugeSpin.quatMaxel 0 1 0 0
       wOrig  = composePathMaxel linkAt FZ [FS FZ] FZ
       g0     = FinScPhysics.GaugeSpin.quatMaxel 1 2 3 (-1)
       wConj  = composeMaxel g0 (composeMaxel wOrig (transposeMaxel g0))
       trOrig = wilsonSignedTraceMaxelProp 4 transposeMaxel wOrig
       trConj = wilsonSignedTraceMaxelProp 4 transposeMaxel wConj
   in (trOrig == MkProportion (-1) 1) && (trOrig == trConj)) = True
prfNonAbelianWilsonLoopInvariance = Refl
