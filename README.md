---
title: FinSc-Physics README
---

# FinSc-Physics

**Layer 4 algebraic physics library built directly on `FinSc-Box`, `FinSc-SpaceTime`, and `FinSc-Lens` — zero new bespoke data/record types, zero floating-point arithmetic, and zero Category Theory wrappers.**

```text
FinSc-Box       (Layer 1: Pure Nested Box, RecBox, PolyNumber, Space n, Dec/Subset)
    │             └── Verified by FinSc-Box-Wiki
    ▼
FinSc-SpaceTime (Layer 2: Time.{Horizon, Stream}, Geometry.{Affine, Projective, GohSpread} + Blind Dynamics — App1, NoThrow)
    │             └── Verified by FinSc-SpaceTime-Wiki
    ▼
FinSc-Lens      (Layer 3: Non-Perturbing Horizons, Proportion/Rotor Readouts & Universe Lab)
    │             └── Verified by FinSc-Lens-Wiki
    ▼
FinSc-Physics   (Layer 4: Algebraic Variational, Gauge-Spin & Conservation Laws)
                  └── Verified by FinSc-Physics-Wiki
```

## Modules

- `FinScPhysics.Variational` — Discrete stationarity residual (`stationarityResidual`, historically Euler–Lagrange), canonical momentum, kick–drift–kick `leapfrogSteps` (historically symplectic Verlet) over `ZeroGroup`/`(RecBox BoxInt)`, `O(log n)` `phaseTransferBox` / `evolvePhaseTransfer`, `GohBound` trajectory action freeze-out, and sparse $N$D `evolveWaveStencil` (historically Klein–Gordon).
- `FinScPhysics.GaugeSpin` — Coordinate-free 2-key `planarBlockOn`/`adjugateOn` (`planarBlock`, `adjugate` on `Fin 2`, historically Wildberger 2x2 Dihedron), `coupledQuatBox`/`emergentQuatBox` (`quatUnitI/J/K`), `coupledGradeFlipGens` (`gradeFlip0/1/2/5`, historically Clifford/Dirac gamma), chiral double-cover `chiralPairBox`, and closed-loop `signedTraceShare` (historically Wilson-loop holonomy) over both `Fin 2` and emergent `Configuration` (`P(b_1)`).
- `FinScPhysics.Conservation` — Reciprocal network nodal flow conservation (`[D_V, G]`, historically Kirchhoff), doubly-stochastic coarse-graining `composeNested` composition, ensemble chromogeometric coherence deficit, and `exp`-free `levelWeightShare` (historically Gibbs partition `Proportion`s).
- `FinScPhysics` — Public Layer 4 re-export facade (`FinScBox`, `FinScSpaceTime`, `FinScLens`, and all three `FinScPhysics.*` modules).

## Building & Verification

```bash
# Build and install Layer 4
idris2 --build finsc-physics.ipkg
idris2 --install finsc-physics.ipkg

# Run the Layer 4 literate verification suite
cd ../FinSc-Physics-Wiki
idris2 --build finsc-physics-wiki.ipkg
./build/exec/finsc-physics-wiki
```

## License

Released under the MIT License.
