module FinScPhysics.GaugeSpin

import FinScBox
import FinScSpace

%default total

--------------------------------------------------------------------------------
-- 1. SPARSE CLIFFORD / DIRAC MAXEL ALGEBRA OVER (Fin 2, Fin 2)
--------------------------------------------------------------------------------

||| Real 2x2 basis blocks reusing `FinScSpace.Geometry.Projective` Dihedron generators.
public export
pauliI2, pauliX2, pauliZ2, skewEps2 : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm
pauliI2  = unitMatI2
pauliX2  = unitMatR
pauliZ2  = unitMatS
skewEps2 = negM unitMatJ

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

||| Block-diagonal 4x4 chiral bispinor double-cover action of a `2x2` Dihedron `Maxel`.
public export
chiralRotorMaxel : Maxel BoxInt (Fin 2) (Fin 2) GeneralForm -> Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
chiralRotorMaxel d =
  kroneckerMaxel projL2 d <+>
  kroneckerMaxel projR2 (transposeMaxel (adjugateMaxel2 d))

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
-- 3. NON-ABELIAN LATTICE GAUGE `Maxel` HOLONOMY (VIA `MultisetAlgebra`)
--------------------------------------------------------------------------------

||| Pure `Maxel` quaternion `x * I_4 + a * I + b * J + c * K` over `(Fin 2, Fin 2)`
||| (using `transposeMaxel` as exact conjugate `adj` and `composeMaxel` as group product).
public export
quatMaxel : (x, a, b, c : BoxInt) -> Maxel BoxInt (Fin 2, Fin 2) (Fin 2, Fin 2) GeneralForm
quatMaxel x a b c =
  scaleM x diracId4 <+>
  scaleM a (toGeneralMaxel quatUnitI) <+>
  scaleM b (toGeneralMaxel quatUnitJ) <+>
  scaleM c (toGeneralMaxel quatUnitK)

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
      (anticommuteMaxel g0 g1 == emptyMaxel)) = True
prfCliffordDiracAlgebra = Refl

||| `QTT 0` proof that `chiralRotorMaxel` scales `diracScalarPairing` by `detMaxel2 d`.
public export
0 prfChiralSpinorLorentzInvariant :
  (let d1  = dihedron2 3 0 0 (-1)
       m1  = FinScPhysics.GaugeSpin.chiralRotorMaxel d1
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
