module FinScPhysics.Conservation

import FinScBox
import FinScSpace
import FinScLens

%default total

--------------------------------------------------------------------------------
-- 1. RECIPROCAL NETWORK KIRCHHOFF CONSERVATION ([D_V, G] -> AntisymForm)
--------------------------------------------------------------------------------

||| Antisymmetric edge-current `Maxel` `I_{pq} = G_{pq} (V_p - V_q)` computed directly
||| from the commutator `[diag(V), G]` over any symmetric conductance `G : Maxel c k k SymForm`.
public export
edgeCurrentMaxel :
  Ord k =>
  MultisetWeight c =>
  Maxel c k k SymForm ->
  Box c k ->
  Maxel c k k AntisymForm
edgeCurrentMaxel g v =
  let gGen = toGeneralMaxel g
      dV   = toGeneralMaxel (diagEmbedMaxel v)
  in toAntisymMaxel (subM (composeMaxel dV gGen) (composeMaxel gGen dV))

||| Nodal net currents `I_p = sum_q I_{pq}` obtained by contracting the right index of `edgeCurrentMaxel`.
||| Since `AntisymForm` enforces `I_{qp} = -I_{pq}`, `totalMassBox (nodalCurrents g v) == 0` holds identically.
public export
nodalCurrents : Ord k => MultisetWeight c => Maxel c k k SymForm -> Box c k -> Box c k
nodalCurrents g v = contractRMaxel (edgeCurrentMaxel g v)

||| Total Joule dissipation `V^T I = sum_{p < q} G_{pq} (V_p - V_q)^2` across the network.
public export
networkDissipation : Ord k => MultisetWeight c => Maxel c k k SymForm -> Box c k -> c
networkDissipation g v = v <.> nodalCurrents g v

--------------------------------------------------------------------------------
-- 2. DOUBLY-STOCHASTIC ("MAGIC") COARSE-GRAINING MAXELS
--------------------------------------------------------------------------------

||| Checks that every column of `m` over `domB` sums to `sigma` (total-mass conservation).
public export
isColumnConservingOn : Ord a => Ord b => Box BoxInt b -> BoxInt -> Maxel BoxInt a b GeneralForm -> Bool
isColumnConservingOn domB sigma m = contractLMaxel m == scaleM sigma (supportBox domB)

||| Sterling predicate certifying a non-negative doubly-stochastic ("Magic") kernel `m`
||| with uniform row and column sums equal to `sigma > 0` across domain `dom`.
public export
isMagicMaxelOn : Ord k => Box BoxInt k -> BoxInt -> Maxel BoxInt k k GeneralForm -> Bool
isMagicMaxelOn dom sigma m =
  sigma > 0 &&
  allBox (\_, w => w >= 0) m.rawMaxelBox &&
  let target = scaleM sigma (supportBox dom)
  in contractRMaxel m == target && contractLMaxel m == target

--------------------------------------------------------------------------------
-- 3. ENSEMBLE COHERENCE DEFICIT & EXP-FREE GIBBS PARTITION PROPORTIONS
--------------------------------------------------------------------------------

||| Sums `(Q_Blue, Q_Red, Q_Green)` across any `Foldable` ensemble of 2D vectors `Box BoxInt (Fin 2)`.
public export
ensembleChromoTriad : Foldable t => t (Box BoxInt (Fin 2)) -> (BoxInt, BoxInt, BoxInt)
ensembleChromoTriad =
  foldl (\(bAcc, rAcc, gAcc), v =>
           ( bAcc + metricQuadrance (blueMetric {n = 2}) v
           , rAcc + metricQuadrance (redMetric {n = 2}) v
           , gAcc + metricQuadrance greenMetric2 v
           ))
        (0, 0, 0)

||| Minkowski / Cauchy-Schwarz ensemble coherence deficit:
||| `(sum Q_Blue)^2 - ((sum Q_Red)^2 + (sum Q_Green)^2) >= 0` (`0` iff all vectors share the same spread).
public export
ensembleCoherenceDeficit : Foldable t => t (Box BoxInt (Fin 2)) -> BoxInt
ensembleCoherenceDeficit vs =
  let (bTot, rTot, gTot) = ensembleChromoTriad vs
  in sq bTot - (sq rTot + sq gTot)

||| Exact rational coherence share `((sum Q_Red)^2 + (sum Q_Green)^2) / (sum Q_Blue)^2` in `[0, 1]`.
public export
ensembleCoherenceShare : Foldable t => t (Box BoxInt (Fin 2)) -> Proportion
ensembleCoherenceShare vs =
  let (bTot, rTot, gTot) = ensembleChromoTriad vs
  in safeAffineProp (sq rTot + sq gTot) (sq bTot)

||| Maximum active energy level `eMax` in a finite multiplicity spectrum `Box BoxInt Nat`.
public export
maxEnergyLevel : Box BoxInt Nat -> Nat
maxEnergyLevel = foldBox (\e, _, m => boundMax e m) 0

||| Homogenized Boltzmann term `w_e * num^e * den^(eMax - e)` avoiding `exp()` and `Double`.
public export
boltzmannTerm : Nat -> (num, den : BoxInt) -> Nat -> BoxInt -> BoxInt
boltzmannTerm eMax num den e w = w * powNatNum num e * powNatNum den (minus eMax e)

||| Homogenized finite partition polynomial `Z(num, den) = sum_e w_e * num^e * den^(eMax - e)`.
public export
partitionHomog : Box BoxInt Nat -> Proportion -> BoxInt
partitionHomog spec q =
  let eMax = maxEnergyLevel spec
  in foldBox (\e, w, acc => acc + boltzmannTerm eMax q.propNum q.propDen e w) 0 spec

||| Exact rational Gibbs occupation share `P(e) = (w_e * num^e * den^(eMax - e)) / Z(num, den)`.
public export
gibbsLevelShare : Box BoxInt Nat -> Proportion -> Nat -> Proportion
gibbsLevelShare spec q e =
  let eMax = maxEnergyLevel spec
      w    = lookupBox e spec
  in safeAffineProp (boltzmannTerm eMax q.propNum q.propDen e w) (partitionHomog spec q)

||| Exact rational mean energy `<E>(q)` over finite spectrum `spec` at fugacity `q = (num : den)`.
public export
meanEnergyProp : Box BoxInt Nat -> Proportion -> Proportion
meanEnergyProp spec q =
  let eMax = maxEnergyLevel spec
      numE = foldBox (\e, w, acc => acc + cast e * boltzmannTerm eMax q.propNum q.propDen e w) 0 spec
  in safeAffineProp numE (partitionHomog spec q)

||| Passive `ExternalLens` evaluating `evalHomogPolyHMSet deg m num den` without mutating `m`.
public export
homogPolyLens : (deg : Nat) -> (num, den : BoxInt) -> ExternalLens PureMultiset BoxInt
homogPolyLens deg num den = zoomedPureLens emptyHMSet emptyHMSet (\m => evalHomogPolyHMSet deg m num den)

--------------------------------------------------------------------------------
-- 4. COMPILE-TIME `QTT 0` PROOFS
--------------------------------------------------------------------------------

||| `QTT 0` proof verifying Kirchhoff current conservation (`sum I == 0`), exact nodal
||| currents `(18, -1, -17)`, and positive Joule dissipation (`141`) on a `SymForm` network.
public export
0 prfKirchhoffAndDissipation :
  (let gNet : Maxel BoxInt (Fin 3) (Fin 3) SymForm
       gNet = setMaxelEdge FZ (FS FZ) 2 $
              setMaxelEdge FZ (FS (FS FZ)) 1 $
              singletonMaxelEdge (FS FZ) (FS (FS FZ)) 3
       vVec = vec3Box 10 5 2
       cur  = FinScPhysics.Conservation.nodalCurrents gNet vVec
   in (totalMassBox cur == 0) &&
      (cur == vec3Box 18 (-1) (-17)) &&
      (FinScPhysics.Conservation.networkDissipation gNet vVec == 141)) = True
prfKirchhoffAndDissipation = Refl

||| `QTT 0` proof verifying closure of `isMagicMaxelOn` under `composeMaxel` (`4 * 3 = 12`)
||| and exact total-mass scaling `12 * totalMassBox v`.
public export
0 prfMagicMaxelScaleComposition :
  (let dom : Box BoxInt (Fin 4)
       dom = tabulateFinBox (\_ => 1)
       m1 : Maxel BoxInt (Fin 4) (Fin 4) GeneralForm
       m1 = setMaxelEdge FZ FZ 1 $ setMaxelEdge FZ (FS FZ) 2 $ setMaxelEdge FZ (FS (FS (FS FZ))) 1 $
            setMaxelEdge (FS FZ) FZ 2 $ setMaxelEdge (FS FZ) (FS (FS FZ)) 1 $ setMaxelEdge (FS FZ) (FS (FS (FS FZ))) 1 $
            setMaxelEdge (FS (FS FZ)) (FS FZ) 1 $ setMaxelEdge (FS (FS FZ)) (FS (FS FZ)) 2 $ setMaxelEdge (FS (FS FZ)) (FS (FS (FS FZ))) 1 $
            setMaxelEdge (FS (FS (FS FZ))) FZ 1 $ setMaxelEdge (FS (FS (FS FZ))) (FS FZ) 1 $
            setMaxelEdge (FS (FS (FS FZ))) (FS (FS FZ)) 1 $ singletonMaxelEdge (FS (FS (FS FZ))) (FS (FS (FS FZ))) 1
       m2 : Maxel BoxInt (Fin 4) (Fin 4) GeneralForm
       m2 = setMaxelEdge FZ FZ 2 $ setMaxelEdge FZ (FS FZ) 1 $
            setMaxelEdge (FS FZ) (FS FZ) 2 $ setMaxelEdge (FS FZ) (FS (FS FZ)) 1 $
            setMaxelEdge (FS (FS FZ)) (FS (FS FZ)) 2 $ setMaxelEdge (FS (FS FZ)) (FS (FS (FS FZ))) 1 $
            setMaxelEdge (FS (FS (FS FZ))) FZ 1 $ singletonMaxelEdge (FS (FS (FS FZ))) (FS (FS (FS FZ))) 2
       m12 = composeMaxel m2 m1
       vIn = tabulateFinBox (\i => cast (finToNat i + 1))
   in FinScPhysics.Conservation.isMagicMaxelOn dom 4 m1 &&
      FinScPhysics.Conservation.isMagicMaxelOn dom 3 m2 &&
      FinScPhysics.Conservation.isMagicMaxelOn dom 12 m12 &&
      (totalMassBox (actMaxelR m12 vIn) == 12 * totalMassBox vIn)) = True
prfMagicMaxelScaleComposition = Refl

||| `QTT 0` proof verifying zero-temperature ground-state condensation (`q = 0 : 1`),
||| infinite-temperature degeneracy share (`q = 1 : 1`), and finite-fugacity sum `== (1 : 1)`.
public export
0 prfGibbsLimitsAndNormalization :
  (let spec : Box BoxInt Nat
       spec = setBox (the Nat 0) 2 $ setBox (the Nat 1) 1 $ singletonBox (the Nat 2) 3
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
