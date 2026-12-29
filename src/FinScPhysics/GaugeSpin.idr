module FinScPhysics.GaugeSpin

import FinScBox
import FinScSpaceTime

%default total

--------------------------------------------------------------------------------
-- 1. COORDINATE-FREE 2-KEY PLANAR BLOCKS, COUPLED QUATERNION & GRADE-FLIP ALGEBRA
--------------------------------------------------------------------------------

||| Coordinate-free 2-key planar block `[[x+s, rS-t], [rS+t, x-s]]` on `(k0, k1)`
||| over any `(Ord k, ZeroGroup r, Num r, Neg r)`.
||| (Historically: Wildberger 2x2 Dihedron algebra.)
public export
planarBlockOn : (Ord k, ZeroGroup r, Num r, Neg r) => (k, k) -> (x, t, rS, s : r) -> Box (Box r k) k
planarBlockOn (k0, k1) x t rS s =
  addAtNestedBox k0 k0 (x + s) $
  addAtNestedBox k1 k1 (x - s) $
  addAtNestedBox k0 k1 (rS - t) $
  singletonNestedBox k1 k0 (rS + t)

||| Coordinate-free 2-key adjugate `tr(M) * I_2 - M` (`M * adjugateOn (k0, k1) M == detOn * I_2`)
||| over any additive `ZeroGroup r` (including `BoxInt`, `PolyNumber`, and `Box BoxInt (Space n)`).
||| (Historically: Cayley-Hamilton 2x2 adjugate.)
public export
adjugateOn : (Ord k, ZeroGroup r) => (k, k) -> Box (Box r k) k -> Box (Box r k) k
adjugateOn (k0, k1) m =
  let tr = traceNested m
  in subBox (singletonNestedBox k0 k0 tr <+> singletonNestedBox k1 k1 tr) m

||| Antisymmetric 2x2 spinor unit `J = [[0, -1], [1, 0]]` over `Fin 2`.
public export
unitMatJ : Box (Box BoxInt (Fin 2)) (Fin 2)
unitMatJ = twoKeySkew FZ (FS FZ)

||| `Fin 2` `BoxInt` specialization of `planarBlockOn (FZ, FS FZ)` (`[[x+s, r-t], [r+t, x-s]]`).
||| (Historically: 2x2 Dihedron spinor/Lorentz double-cover block.)
public export
planarBlock : (x, t, r, s : BoxInt) -> Box (Box BoxInt (Fin 2)) (Fin 2)
planarBlock = planarBlockOn (FZ, FS FZ)

||| Exact `2x2` adjugate specializing `adjugateOn (FZ, FS FZ)`.
public export
adjugate : Box (Box BoxInt (Fin 2)) (Fin 2) -> Box (Box BoxInt (Fin 2)) (Fin 2)
adjugate = adjugateOn (FZ, FS FZ)

||| Coordinate-free coupled 4-key quaternion units `(i, j, k)` over any key pairing `pairK : k1 -> k1 -> k2`
||| (`i^2 = j^2 = k^2 = -I_4`, `i * j = k`).
public export
coupledQuatUnits :
  Ord k1 =>
  Ord k2 =>
  (k1 -> k1 -> k2) ->
  k1 ->
  k1 ->
  (Box (Box BoxInt k2) k2, Box (Box BoxInt k2) k2, Box (Box BoxInt k2) k2)
coupledQuatUnits pairK k0 k1 =
  let gI = coupledDipoleGen pairK k0 k1 (twoKeyDiag k0 k1)
      gJ = coupledFluxGen pairK (twoKeyDiag k0 k1) (twoKeySkew k0 k1)
  in (gI, gJ, halfCommutatorNested gI gJ)

||| Pure nested-`Box` quaternion `x * I_4 + a * i + b * j + c * k` over any `(pairK, k0, k1)`.
public export
coupledQuatBox :
  Ord k1 =>
  Ord k2 =>
  (k1 -> k1 -> k2) ->
  k1 ->
  k1 ->
  (x, a, b, c : BoxInt) ->
  Box (Box BoxInt k2) k2
coupledQuatBox pairK k0 k1 x a b c =
  let (gI, gJ, gK) = coupledQuatUnits pairK k0 k1
  in scaleM x (coupledTwoKeyId pairK k0 k1) <+>
     (scaleM a gI <+> scaleM b gJ <+> scaleM c gK)

||| Coupled quaternion units `{i, j, k}` specialized to `(Fin 2, Fin 2)`.
public export
quatUnitI, quatUnitJ, quatUnitK : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
quatUnitI = fst (coupledQuatUnits (,) FZ (FS FZ))
quatUnitJ = fst (snd (coupledQuatUnits (,) FZ (FS FZ)))
quatUnitK = snd (snd (coupledQuatUnits (,) FZ (FS FZ)))

||| Coordinate-free coupled 4-key order-sensitive grade-flip generators `(g0, g1, g2, g5)`
||| (`g0^2 = +I4`, `g1^2 = -I4`, `g2^2 = -I4`, `g5^2 = +I4`, pairwise anticommuting).
||| (Historically: sparse real 4x4 Clifford / Dirac gamma matrices gamma_0, gamma_1, gamma_2, gamma_5.)
public export
coupledGradeFlipGens :
  Ord k1 =>
  Ord k2 =>
  (k1 -> k1 -> k2) ->
  k1 ->
  k1 ->
  (Box (Box BoxInt k2) k2, Box (Box BoxInt k2) k2, Box (Box BoxInt k2) k2, Box (Box BoxInt k2) k2)
coupledGradeFlipGens pairK k0 k1 =
  let i2 = twoKeyId k0 k1
      d2 = twoKeyDiag k0 k1
      s2 = twoKeySwap k0 k1
      j2 = twoKeySkew k0 k1
  in ( pairNestedWith pairK pairK s2 i2
     , pairNestedWith pairK pairK (negM j2) s2
     , pairNestedWith pairK pairK (negM j2) d2
     , pairNestedWith pairK pairK d2 i2 )

||| Sparse 4x4 order-sensitive grade-flip generators over `(Fin 2, Fin 2)`.
||| (Historically: Clifford / Dirac identity and gamma_0, gamma_1, gamma_2, gamma_5 matrices.)
public export
spinorId4, gradeFlip0, gradeFlip1, gradeFlip2, gradeFlip5 : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
spinorId4  = coupledTwoKeyId (,) FZ (FS FZ)
gradeFlip0 = fst (coupledGradeFlipGens (,) FZ (FS FZ))
gradeFlip1 = fst (snd (coupledGradeFlipGens (,) FZ (FS FZ)))
gradeFlip2 = fst (snd (snd (coupledGradeFlipGens (,) FZ (FS FZ))))
gradeFlip5 = snd (snd (snd (coupledGradeFlipGens (,) FZ (FS FZ))))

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

||| Indefinite bilinear spinor scalar pairing `psi^T * gradeFlip0 * psi`.
||| (Historically: Lorentz-covariant Dirac adjoint scalar pairing.)
public export
indefiniteSpinPairing : Box BoxInt (Fin 2, Fin 2) -> BoxInt
indefiniteSpinPairing psi = metricDot gradeFlip0 psi psi

--------------------------------------------------------------------------------
-- 2. CLOSED-LOOP LOCAL FRAME RELABELING INVARIANCE (FIN 2 & EMERGENT P(b_1))
--------------------------------------------------------------------------------

||| Pure nested-`Box` quaternion `x * I_4 + a * i + b * j + c * k` over `(Fin 2, Fin 2)`.
public export
quatBox : (x, a, b, c : BoxInt) -> Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
quatBox = coupledQuatBox (,) FZ (FS FZ)

||| Native emergent-axis quaternion `x * I_4 + a * i + b * j + c * k` acting directly on `P(b_1)` (`Configuration`),
||| whose imaginary units canonicalize to `(vacGen0, vacGen1, vacGen2)`.
public export
emergentQuatBox : (x, a, b, c : BoxInt) -> Box (Box BoxInt Configuration) Configuration
emergentQuatBox = coupledQuatBox pairVacKey vacKey0 vacKey1

||| Scale-free projective closed-loop signed trace share `sgn(tr) * tr^2 / (dim * tr(W * adj(W)))`
||| invariant under local frame relabeling `W' = g_u * W * g_v^T`.
||| (Historically: normalized non-Abelian lattice Wilson-loop holonomy trace.)
public export
signedTraceShare :
  Ord a =>
  (dim : BoxInt) ->
  (adj : Box (Box BoxInt a) a -> Box (Box BoxInt a) a) ->
  Box (Box BoxInt a) a ->
  Proportion
signedTraceShare dim adj w =
  let tr  = traceNested w
      nrm = traceNested (composeNested w (adj w))
  in MkProportion (tr * abs tr) (dim * nrm)

||| Runtime verification of 3-site closed-loop local frame relabeling invariance and
||| `(vacGen0, vacGen1, vacGen2)` correspondence directly on emergent `P(b_1)` (`Configuration`).
public export
checkEmergentSpinHolonomy : Bool
checkEmergentSpinHolonomy =
  let (gI, gJ, gK) = coupledQuatUnits pairVacKey vacKey0 vacKey1
      linkE : Fin 3 -> Fin 3 -> Box (Box BoxInt Configuration) Configuration
      linkE FZ (FS FZ)           = emergentQuatBox 1 1 2 0
      linkE (FS FZ) (FS (FS FZ)) = emergentQuatBox 2 0 (-1) 1
      linkE _ _                  = emergentQuatBox 1 1 0 0
      gaugeE : Fin 3 -> Box (Box BoxInt Configuration) Configuration
      gaugeE FZ           = emergentQuatBox 2 1 (-1) 2
      gaugeE (FS FZ)      = emergentQuatBox (-1) 0 2 1
      gaugeE (FS (FS FZ)) = emergentQuatBox 1 2 1 (-1)
      linkE' = \u, v => composeNested (gaugeE u) (composeNested (linkE u v) (transposeNested (gaugeE v)))
      loop3  = the (Fin 4 -> Fin 3) (\case FZ => FZ; FS FZ => FS FZ; FS (FS FZ) => FS (FS FZ); FS (FS (FS _)) => FZ)
      wOrig  = composePathNested {m = 2} linkE  loop3
      wRelab = composePathNested {m = 2} linkE' loop3
  in (canonAxisOp gI == vacGen0) &&
     (canonAxisOp gJ == vacGen1) &&
     (canonAxisOp gK == vacGen2) &&
     (signedTraceShare 4 transposeNested wOrig == signedTraceShare 4 transposeNested wRelab)

--------------------------------------------------------------------------------
-- 3. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| `QTT 0` proof verifying representative (+,-,-,+) order-sensitive grade-flip squares and
||| anticommutation on sparse nested `Box`es. (Historically: Clifford / Dirac gamma algebra.)
public export
0 prfGradeFlipAnticommutation :
  (let g0    = FinScPhysics.GaugeSpin.gradeFlip0
       g1    = FinScPhysics.GaugeSpin.gradeFlip1
       g5    = FinScPhysics.GaugeSpin.gradeFlip5
       i4    = FinScPhysics.GaugeSpin.spinorId4
       negI4 = negM i4
   in (composeNested g0 g0 == i4) &&
      (composeNested g1 g1 == negI4) &&
      (composeNested g5 g5 == i4) &&
      (anticommuteNested g0 g1 == BoxLeaf)) = True
prfGradeFlipAnticommutation = Refl

||| `QTT 0` proof that `chiralPairBox adjugate` scales `indefiniteSpinPairing` by `det d`.
||| (Historically: Lorentz chiral spinor invariance.)
public export
0 prfChiralSpinorInvariant :
  (let d1   = planarBlock 3 0 0 (-1)
       m1   = FinScPhysics.GaugeSpin.chiralPairBox adjugate d1
       psi  = fromListBox [ ((FZ, FZ), MkBoxInt 2), ((FZ, FS FZ), MkBoxInt (-1))
                          , ((FS FZ, FZ), MkBoxInt 3), ((FS FZ, FS FZ), MkBoxInt 1) ]
       psi' = actNestedR m1 psi
   in FinScPhysics.GaugeSpin.indefiniteSpinPairing psi' ==
      det d1 * FinScPhysics.GaugeSpin.indefiniteSpinPairing psi) = True
prfChiralSpinorInvariant = Refl

||| `QTT 0` proof of closed-loop pi-flux on `composePathNested` and single-vertex
||| pure nested-`Box` local frame relabeling (`g = I_4 + J`, `[I, J] /= 0`) preserving `signedTraceShare`.
||| (Historically: Aharonov-Bohm pi-flux & non-Abelian lattice Wilson-loop gauge invariance.)
public export
0 prfClosedLoopRelabelingInvariance :
  (let w0     = composePathNested {m = 1} (\_, _ => quatUnitI) (the (Fin 3 -> Fin 2) (\case FZ => FZ; FS FZ => FS FZ; FS (FS _) => FZ))
       g0     = FinScPhysics.GaugeSpin.quatBox 1 0 1 0
       wConj  = composeNested g0 (composeNested w0 (transposeNested g0))
       trOrig = FinScPhysics.GaugeSpin.signedTraceShare 4 transposeNested w0
       trConj = FinScPhysics.GaugeSpin.signedTraceShare 4 transposeNested wConj
   in (trOrig == MkProportion (-1) 1) && (trOrig == trConj)) = True
prfClosedLoopRelabelingInvariance = Refl

||| `QTT 0` proof that coupled `Fin 2` planar blocks generate the quaternion algebra
||| `i^2 = j^2 = k^2 = -I_4`, `i * j = k` via `kroneckerNested`.
public export
0 prfQuaternionTensorAlgebra :
  (let gi   = FinScPhysics.GaugeSpin.quatUnitI
       gj   = FinScPhysics.GaugeSpin.quatUnitJ
       gk   = FinScPhysics.GaugeSpin.quatUnitK
       iMat = blueMetric {n = 2}
       negI = scaleM (MkBoxInt (-1)) (kroneckerNested iMat iMat)
   in isCanonicalNestedBox gi &&
      isAntisymNested gi &&
      (nestedNodeCount gi == 4) &&
      (composeNested gi gi == negI) &&
      (composeNested gj gj == negI) &&
      (composeNested gk gk == negI) &&
      (composeNested gi gj == gk)) = True
prfQuaternionTensorAlgebra = Refl

||| Universal `QTT 0` proof over `Z[x, t, r, s]` that `det(planarBlockOn (x, t, r, s)) == x^2 + t^2 - r^2 - s^2`
||| and `d * adjugate d == det d * I_2`, paired with non-commuting boost precession (`[d1, d2] /= 0`).
||| (Historically: Wigner-Thomas boost precession.)
public export
checkBoostOrderPrecession : Bool
checkBoostOrderPrecession =
  let xP   = polyVar {n = 4} FZ
      tP   = polyVar {n = 4} (FS FZ)
      rP   = polyVar {n = 4} (FS (FS FZ))
      sP   = polyVar {n = 4} (FS (FS (FS FZ)))
      dSym = planarBlockOn (the (Fin 2) FZ, FS FZ) xP tP rP sP
      adjS = adjugateOn (FZ, FS FZ) dSym
      detS = det dSym
      idS  = diagEmbedNested (fromSeqBox {n = 2} [detS, detS])
      d1   = planarBlock 3 0 0 (-1)
      d2   = planarBlock 2 0 1 0
      p12  = composeNested d1 d2
      p21  = composeNested d2 d1
      t12  = lookupNestedBox (FS FZ) FZ p12 - lookupNestedBox FZ (FS FZ) p12
      t21  = lookupNestedBox (FS FZ) FZ p21 - lookupNestedBox FZ (FS FZ) p21
  in (detS == (xP * xP + tP * tP - rP * rP - sP * sP)) &&
     (composeNested dSym adjS == idS) &&
     (t12 /= 0) &&
     (t12 == negate t21)

public export
0 prfBoostOrderPrecession : FinScPhysics.GaugeSpin.checkBoostOrderPrecession = True
prfBoostOrderPrecession = Refl
