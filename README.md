# ErgodicPlane — Lean 4 Formalization

A machine-verified Lean 4 / Mathlib formalization of:

> John M. Davis, Billy J. Jackson, and Dylan Poulsen,
> *Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale*,
> *Electronic Journal of Differential Equations*, Vol. 2026, No. 04, pp. 1–20.

This repository is the flagship Tier-2 formalized paper in the
[**Archive of Formalized Time Scales (AFTS)**](https://timescales-lean.github.io/TimeScales/)
(`AFTS-2026-001`), built on top of the canonical
[`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) library (`v0.4.0`).

## Modules

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `ErgodicPlane/HilgerPlane.lean` | §1 (Prop. 1.2) | Builds on `TimeScales.HilgerPlane` (`ℂ_h`, `ℂ^{Ω(h)}`, `hilgerCylinderEquiv`, `⊕_h`/`⊖_h`, Hilger decomposition, `h → 0⁺` limits); adds Hilger disk `ℋ_h`, `ξ_h` preimage characterizations, and `τ ↘ h` right-hand limits for `h ≥ 0` |
| `ErgodicPlane/Periodic.lean` | §1.6–§2 (Thm. 1.4, eq. 2.1) | `PeriodicTimeScale`, `Δ`-measure periodicity, `μ_max`, branch cut `B`, ergodic averages, exponential stability, `𝕋_{μ₁,…,μ_N}`, `ℙ_{a,b}` |
| `ErgodicPlane/ErgodicCylinder.lean` | §3 (Def. 3.1, Thms. 3.2–3.3) | Noshiro–Warschawski univalence, analyticity and univalence of `ξ̄_{B^c}`, open mapping corollary |
| `ErgodicPlane/BranchCut.lean` | §3 (Lem. 3.4, Thms. 3.5, 3.7, Props. 3.9–3.10, 3.14) | Branch-cut partition, one-sided limits, unique saddle points `α_n`, global extension `ξ̄` and univalence, `Γ₀`, Hilger disk bound, Nyquist bound `Ω = π/a` |
| `ErgodicPlane/BoxPlus.lean` | §4 (Prop. 4.2, Defs. 4.3, 4.7, Props. 4.4–4.6, 4.8) | Strip arithmetic `mod 2iΩ`, averaged `⊕_{μ(t)}` / `⊖_{μ(t)}` congruences, `⊞_T`/`⊟_T` identities (1)–(8), exponential conjugation & `⊖_{μ(t)}`-vs-`⊟_T` bridge, ergodic decomposition |

## Verification Notes

- **Zero `sorry`s, standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`), verified by
  `scripts/audit_axioms.lean`.
- **Proposition 4.2 refinement:** Formalization revealed a minor modular-arithmetic oversight in the
  motivational aside Proposition 4.2: the period average of `ξ_{μ(t)}(z ⊕_{μ(t)} w)` agrees with
  `ξ̄_{B^c}(z) + ξ̄_{B^c}(w)` modulo `2πi / L` in general rather than `2iΩ` (for example, on
  `𝕋_{1,4,4}` where `L = 9` and `2Ω = 2π/3`, `z = w = -0.3 + 0.1i` produces a discrepancy of
  `-4πi / 9`). All downstream definitions and theorems (Definition 4.3, Proposition 4.4, and the
  ergodic decomposition in Proposition 4.8) remain intact with the true Nyquist modulus `2iΩ`.
- **Propositions 4.5 & 4.6** are proved on `Γ₀ ∩ B^c` (i.e., `Γ₀ \ ℝ` and `0`), matching Proposition 4.4(8).

## Building & Auditing

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

## Licensing

- Lean source code: **Apache-2.0** (`LICENSE`).
- Blueprint exposition: **CC-BY-4.0** (`blueprint/LICENSE`).
