module FinScPhysics.Conservation

import FinScBox
import FinScSpace
import FinScLens

%default total

--------------------------------------------------------------------------------
-- 1. RECIPROCAL NETWORK KIRCHHOFF CONSERVATION ([D_V, G] -> Antisymmetric Nested Box)
--------------------------------------------------------------------------------

||| Antisymmetric edge-current nested `Box` `I_{pq} = G_{pq} (V_p - V_q)` computed directly
||| from the commutator `[diag(V), G]` over any symmetric conductance `G : Box (Box c k) k`.
public export
edgeCurrentBox :
  Ord k =>
  MultisetWeight c =>
  Box (Box c k) k ->
  Box c k ->
  Box (Box c k) k
edgeCurrentBox g v = commutatorNested (diagEmbedNested v) g

||| Nodal net currents `I_p = sum_q I_{pq}` obtained by contracting the right index of `edgeCurrentBox`.
||| Since `edgeCurrentBox` is antisymmetric (`I_{qp} = -I_{pq}`), `totalMassBox (nodalCurrents g v) == 0` holds identically.
public export
nodalCurrents : Ord k => MultisetWeight c => Box (Box c k) k -> Box c k -> Box c k
nodalCurrents g v = contractRNested (edgeCurrentBox g v)

||| Total Joule dissipation `V^T I = sum_{p < q} G_{pq} (V_p - V_q)^2` across the network.
public export
networkDissipation : Ord k => MultisetWeight c => Box (Box c k) k -> Box c k -> c
networkDissipation g v = v <.> nodalCurrents g v

--------------------------------------------------------------------------------
-- 2. DOUBLY-STOCHASTIC ("MAGIC") COARSE-GRAINING OPERATORS
--------------------------------------------------------------------------------

||| Sterling predicate certifying a non-negative doubly-stochastic ("Magic") kernel `m`
||| with uniform row and column sums equal to `sigma > 0` across domain `dom`.
public export
isMagicBoxOn : {0 d : Type} -> MultisetWeight d => Ord k => Box d k -> BoxInt -> Box (Box BoxInt k) k -> Bool
isMagicBoxOn dom sigma m =
  sigma > 0 &&
  allNestedBox (\_, _, w => w >= 0) m &&
  let target = scaleM sigma (supportBox dom)
  in contractRNested m == target && contractLNested m == target

--------------------------------------------------------------------------------
-- 3. ENSEMBLE COHERENCE DEFICIT & EXP-FREE GIBBS PARTITION PROPORTIONS
--------------------------------------------------------------------------------

||| Accumulates the symmetric ensemble Gram nested `Box` `sum_{v in vs} (v >< v)` over any `Ord k`.
public export
ensembleGramBox : Foldable t => Ord k => t (Box BoxInt k) -> Box (Box BoxInt k) k
ensembleGramBox = foldl (\acc, v => acc <+> (v >< v)) zeroM

||| Sums `(Q_Blue, Q_Red, Q_Green)` across any `Foldable` ensemble of 2D vectors via `ensembleGramBox` and `<.>`.
public export
ensembleChromoTriad : Foldable t => t (Box BoxInt (Fin 2)) -> (BoxInt, BoxInt, BoxInt)
ensembleChromoTriad vs =
  let g = ensembleGramBox vs
  in (g <.> blueMetric {n = 2}, g <.> redMetric {n = 2}, g <.> greenMetric2)

||| Minkowski / Cauchy-Schwarz ensemble coherence deficit:
||| `(sum Q_Blue)^2 - ((sum Q_Red)^2 + (sum Q_Green)^2) = 4 * det(sum v >< v) >= 0`.
public export
ensembleCoherenceDeficit : Foldable t => t (Box BoxInt (Fin 2)) -> BoxInt
ensembleCoherenceDeficit = (4 *) . detBox2 . ensembleGramBox

||| Exact rational coherence share `((sum Q_Red)^2 + (sum Q_Green)^2) / (sum Q_Blue)^2` in `[0, 1]`.
public export
ensembleCoherenceShare : Foldable t => t (Box BoxInt (Fin 2)) -> Proportion
ensembleCoherenceShare vs =
  let g   = ensembleGramBox vs
      b2  = sq (g <.> blueMetric {n = 2})
      def = 4 * detBox2 g
  in safeAffineProp (b2 - def) b2

||| Highest degree `eMax` of a univariate `PureMultiset` energy polynomial (`polyLeadTerm`).
public export
maxPolyDegree : PureMultiset -> Nat
maxPolyDegree = maybe 0 fst . polyLeadTerm

||| Homogenized finite partition polynomial `Z(num, den) = sum_e w_e * num^e * den^(eMax - e)`.
public export
partitionHomog : PureMultiset -> Proportion -> BoxInt
partitionHomog spec q =
  evalHomogPolyHMSet (maxPolyDegree spec) spec q.propNum q.propDen

||| Homogenized partition ratio `evalHomogPolyHMSet(numPoly) / evalHomogPolyHMSet(spec)` at fugacity `q`.
public export
homogPolyShare : PureMultiset -> Proportion -> PureMultiset -> Proportion
homogPolyShare spec q numPoly =
  let eMax = maxPolyDegree spec
  in safeAffineProp (evalHomogPolyHMSet eMax numPoly q.propNum q.propDen)
                    (evalHomogPolyHMSet eMax spec q.propNum q.propDen)

||| Exact rational Gibbs occupation share `P(e) = (w_e * num^e * den^(eMax - e)) / Z(num, den)`.
public export
gibbsLevelShare : PureMultiset -> Proportion -> Nat -> Proportion
gibbsLevelShare spec q e =
  let k = scalarKeyHMSet (cast e)
  in homogPolyShare spec q (singletonHMSet k (lookupKeyHMSet k spec))

||| Exact rational mean energy `<E>(q)` over polynomial spectrum `spec : PureMultiset` at fugacity `q`
||| via algebraic differentiation `x * dZ/dx` (`derivePolyHMSet`).
public export
meanEnergyProp : PureMultiset -> Proportion -> Proportion
meanEnergyProp spec q = homogPolyShare spec q (polyX * derivePolyHMSet spec)

||| Passive `ExternalLens` evaluating `evalHomogPolyHMSet deg m num den` without mutating `m`.
public export
homogPolyLens : (deg : Nat) -> (num, den : BoxInt) -> ExternalLens PureMultiset BoxInt
homogPolyLens deg num den = zoomedPureLens emptyHMSet emptyHMSet (\m => evalHomogPolyHMSet deg m num den)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| `QTT 0` proof verifying Kirchhoff current conservation (`sum I == 0`), exact nodal
||| currents `(18, -1, -17)`, and positive Joule dissipation (`141`) on a symmetric network.
public export
0 prfKirchhoffAndDissipation :
  (let gNet : Box (Box BoxInt (Fin 3)) (Fin 3)
       gNet = fromListSymNested [(FZ, FS FZ, MkBoxInt 2), (FZ, FS (FS FZ), MkBoxInt 1), (FS FZ, FS (FS FZ), MkBoxInt 3)]
       vVec = vec3Box 10 5 2
       cur  = FinScPhysics.Conservation.nodalCurrents gNet vVec
   in (totalMassBox cur == 0) &&
      (cur == vec3Box 18 (-1) (-17)) &&
      (FinScPhysics.Conservation.networkDissipation gNet vVec == 141)) = True
prfKirchhoffAndDissipation = Refl

||| `QTT 0` proof verifying closure of `isMagicBoxOn` under `composeNested` (`4 * 3 = 12`)
||| and exact total-mass scaling `12 * totalMassBox v`.
public export
0 prfMagicBoxScaleComposition :
  (let dom : Box BoxInt (Fin 4)
       dom = tabulateFinBox (\_ => 1)
       m1 : Box (Box BoxInt (Fin 4)) (Fin 4)
       m1 = fromListNestedBox
              [ (FZ, FZ, 1), (FZ, FS FZ, 2), (FZ, FS (FS (FS FZ)), 1)
              , (FS FZ, FZ, 2), (FS FZ, FS (FS FZ), 1), (FS FZ, FS (FS (FS FZ)), 1)
              , (FS (FS FZ), FS FZ, 1), (FS (FS FZ), FS (FS FZ), 2), (FS (FS FZ), FS (FS (FS FZ)), 1)
              , (FS (FS (FS FZ)), FZ, 1), (FS (FS (FS FZ)), FS FZ, 1)
              , (FS (FS (FS FZ)), FS (FS FZ), 1), (FS (FS (FS FZ)), FS (FS (FS FZ)), 1)
              ]
       m2 : Box (Box BoxInt (Fin 4)) (Fin 4)
       m2 = fromListNestedBox
              [ (FZ, FZ, 2), (FZ, FS FZ, 1)
              , (FS FZ, FS FZ, 2), (FS FZ, FS (FS FZ), 1)
              , (FS (FS FZ), FS (FS FZ), 2), (FS (FS FZ), FS (FS (FS FZ)), 1)
              , (FS (FS (FS FZ)), FZ, 1), (FS (FS (FS FZ)), FS (FS (FS FZ)), 2)
              ]
       m12 = composeNested m2 m1
       vIn = tabulateFinBox (\i => the BoxInt (cast (finToNat i + 1)))
   in FinScPhysics.Conservation.isMagicBoxOn dom 4 m1 &&
      FinScPhysics.Conservation.isMagicBoxOn dom 3 m2 &&
      FinScPhysics.Conservation.isMagicBoxOn dom 12 m12 &&
      (totalMassBox (actNestedR m12 vIn) == 12 * totalMassBox vIn)) = True
prfMagicBoxScaleComposition = Refl

||| `QTT 0` proof verifying zero-temperature ground-state condensation (`q = 0 : 1`),
||| infinite-temperature degeneracy share (`q = 1 : 1`), and finite-fugacity sum `== (1 : 1)`.
public export
0 prfGibbsLimitsAndNormalization :
  (let spec = 2 + polyX + 3 * polyX * polyX
       q0   = MkProportion 0 1
       qInf = MkProportion 1 1
       qFin = MkProportion 1 2
       pSum = addProportion
                (FinScPhysics.Conservation.gibbsLevelShare spec qFin 0)
                (addProportion
                   (FinScPhysics.Conservation.gibbsLevelShare spec qFin 1)
                   (FinScPhysics.Conservation.gibbsLevelShare spec qFin 2))
   in (FinScPhysics.Conservation.gibbsLevelShare spec q0 0 == MkProportion 1 1) &&
      (FinScPhysics.Conservation.meanEnergyProp spec q0 == MkProportion 0 1) &&
      (FinScPhysics.Conservation.gibbsLevelShare spec qInf 2 == MkProportion 3 6) &&
      (pSum == MkProportion 1 1)) = True
prfGibbsLimitsAndNormalization = Refl
