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
FinSc-Lens      (Layer 3: Non-Perturbing Horizons, Proportion/Rotor Readouts & BlackBoxLab)
    │             └── Verified by FinSc-Lens-Wiki
    ▼
FinSc-Physics   (Layer 4: Algebraic Variational, Gauge-Spin & Conservation Laws)
                  └── Verified by FinSc-Physics-Wiki
```

## Modules

- `FinScPhysics.Variational` — Discrete Euler–Lagrange residual, canonical Noether momentum, kick–drift–kick symplectic Verlet over `ZeroGroup`/`(RecBox BoxInt)`, `O(log n)` symplectic nested-`Box` transfer evolution, `GohBound` trajectory action freeze-out, and sparse $N$D Klein–Gordon stencil recurrence.
- `FinScPhysics.GaugeSpin` — `2x2` Dihedron/spinor generators (`unitMatJ`, `dihedron`, `adjugate`) and `D (x) D` quaternion units (`quatUnitI/J/K`) as downstream `Fin 2` specializations of Layer 1–2 nested-`Box` algebra, sparse Clifford/Dirac `kroneckerNested` generators (`diracGamma0/1/2/5`), chiral double-cover `chiralPairBox`, and non-Abelian lattice gauge Wilson-loop holonomy.
- `FinScPhysics.Conservation` — Reciprocal network Kirchhoff conservation (`[D_V, G]`, antisymmetric nested `Box`) and Joule dissipation, doubly-stochastic ("Magic") coarse-graining `composeNested` composition, ensemble chromogeometric coherence deficit, and `exp`-free homogenized Gibbs partition `Proportion`s.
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
