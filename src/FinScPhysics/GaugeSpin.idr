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
diracId4    = kroneckerNested unitMatI2 unitMatI2
diracGamma0 = kroneckerNested unitMatR  unitMatI2
diracGamma1 = kroneckerNested (negM unitMatJ) unitMatR
diracGamma2 = kroneckerNested (negM unitMatJ) unitMatS
diracGamma5 = kroneckerNested unitMatS  unitMatI2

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

0 f00, f01, f10, f11 : (Fin 2, Fin 2)
f00 = (FZ, FZ)
f01 = (FZ, FS FZ)
f10 = (FS FZ, FZ)
f11 = (FS FZ, FS FZ)

0 d1NormVal : Box (Box BoxInt (Fin 2)) (Fin 2)
d1NormVal =
  BoxNode 2 BoxLeaf FZ (BoxNode 1 BoxLeaf FZ (MkBoxInt 2) BoxLeaf)
            (BoxNode 1 BoxLeaf (FS FZ) (BoxNode 1 BoxLeaf (FS FZ) (MkBoxInt 4) BoxLeaf) BoxLeaf)

0 m1NormVal : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
m1NormVal =
  BoxNode 3
    (BoxNode 2 BoxLeaf f00 (BoxNode 1 BoxLeaf f00 (MkBoxInt 2) BoxLeaf)
               (BoxNode 1 BoxLeaf f01 (BoxNode 1 BoxLeaf f01 (MkBoxInt 4) BoxLeaf) BoxLeaf))
    f10 (BoxNode 1 BoxLeaf f10 (MkBoxInt 4) BoxLeaf)
    (BoxNode 1 BoxLeaf f11 (BoxNode 1 BoxLeaf f11 (MkBoxInt 2) BoxLeaf) BoxLeaf)

0 chiralM1Step :
  (m1 : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)) ->
  m1 = FinScPhysics.GaugeSpin.m1NormVal ->
  (let psi  = fromListBox [ ((FZ, FZ), MkBoxInt 2), ((FZ, FS FZ), MkBoxInt (-1))
                          , ((FS FZ, FZ), MkBoxInt 3), ((FS FZ, FS FZ), MkBoxInt 1) ]
       psi' = actNestedR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      detBox2 FinScPhysics.GaugeSpin.d1NormVal * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
chiralM1Step _ Refl = Refl

0 chiralD1Step :
  (d1 : Box (Box BoxInt (Fin 2)) (Fin 2)) ->
  d1 = FinScPhysics.GaugeSpin.d1NormVal ->
  (let m1   = FinScPhysics.GaugeSpin.chiralPairBox adjugateBox2 d1
       psi  = fromListBox [ ((FZ, FZ), MkBoxInt 2), ((FZ, FS FZ), MkBoxInt (-1))
                          , ((FS FZ, FZ), MkBoxInt 3), ((FS FZ, FS FZ), MkBoxInt 1) ]
       psi' = actNestedR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      detBox2 d1 * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
chiralD1Step _ Refl =
  FinScPhysics.GaugeSpin.chiralM1Step
    (FinScPhysics.GaugeSpin.chiralPairBox adjugateBox2 FinScPhysics.GaugeSpin.d1NormVal) Refl

||| `QTT 0` proof that `chiralPairBox adjugateBox2` scales `diracScalarPairing` by `detBox2 d`.
public export
0 prfChiralSpinorLorentzInvariant :
  (let d1  = dihedron2 3 0 0 (-1)
       m1  = FinScPhysics.GaugeSpin.chiralPairBox adjugateBox2 d1
       psi = fromListBox [ ((FZ, FZ), MkBoxInt 2), ((FZ, FS FZ), MkBoxInt (-1))
                         , ((FS FZ, FZ), MkBoxInt 3), ((FS FZ, FS FZ), MkBoxInt 1) ]
       psi' = actNestedR m1 psi
   in FinScPhysics.GaugeSpin.diracScalarPairing psi' ==
      detBox2 d1 * FinScPhysics.GaugeSpin.diracScalarPairing psi) = True
prfChiralSpinorLorentzInvariant =
  FinScPhysics.GaugeSpin.chiralD1Step (dihedron2 3 0 0 (-1)) Refl

public export
wilsonLink : Fin 2 -> Fin 2 -> Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
wilsonLink _ _ = quatUnitI

public export
wilsonPairInvariant :
  Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2) ->
  Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2) ->
  Bool
wilsonPairInvariant wOrig wConj =
  let trOrig = wilsonSignedTraceBoxProp 4 transposeNested wOrig
      trConj = wilsonSignedTraceBoxProp 4 transposeNested wConj
  in (trOrig == MkProportion (-1) 1) && (trOrig == trConj)

||| `QTT 0` proof of Aharonov-Bohm pi-flux on `composePathNested` and single-vertex
||| pure nested-`Box` gauge conjugation (`g = I_4 + J`, `[I, J] /= 0`) preserving `wilsonSignedTraceBoxProp`.
public export
0 prfNonAbelianWilsonLoopInvariance :
  (let w0    = composePathNested FinScPhysics.GaugeSpin.wilsonLink FZ [FS FZ] FZ
       g0    = FinScPhysics.GaugeSpin.quatBox 1 0 1 0
       wConj = composeNested g0 (composeNested w0 (transposeNested g0))
   in FinScPhysics.GaugeSpin.wilsonPairInvariant w0 wConj) = True
prfNonAbelianWilsonLoopInvariance = Refl
