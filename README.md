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
| `ErgodicPlane/BranchCut.lean` | §3 (Lem. 3.4, Thms. 3.5, 3.7, Props. 3.9–3.10, 3.14) | Branch-cut partition, one-sided limits, unique saddle points `α_n` (and `α₀` when `p₀ > 0`), unified global extension `ξ̄` and univalence, `Γ₀`, Hilger disk bound, Nyquist bound `Ω = π/a` |
| `ErgodicPlane/BoxPlus.lean` | §4 (Prop. 4.2, Defs. 4.3, 4.7, Props. 4.4–4.6, 4.8) | Strip arithmetic `mod 2iΩ`, averaged `⊕_{μ(t)}` / `⊖_{μ(t)}` congruences, `⊞_T`/`⊟_T` identities (1)–(8), exponential conjugation & `⊖_{μ(t)}`-vs-`⊟_T` bridge, ergodic decomposition |
| `ErgodicPlane/Examples.lean` | §3–§4 (Exs. 3.12(2)–(3), 3.13, 4.1, 4.9; Prop. 4.2 & 4.5–4.6 witnesses) | Machine-verified computations and counterexamples on `𝕋_{1,2}`, `𝕋_{1,4,4}`, and `ℙ_{1/4,1}`: saddle-point images, non-surjectivity of `ξ̄`, lack of closure of `⊞_T`, exact ergodic decomposition at `-3/4`, sharpness of `mod 2πi/L` in Prop. 4.2, and `Γ₀ ∩ ℝ⁻` boundary witness for Props. 4.5–4.6 |

## Verification Notes

- **Zero `sorry`s, standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`), verified by
  `scripts/audit_axioms.lean` across all 39 audited theorems (~7,400 lines across 7 Lean modules).
- **Unified branch-cut sign convention (eqs. (3.4)–(3.5)):** On `B \ {-1/μ_n}`, `ergodicCylinderOnCut`
  uses the single sign rule `γ_B'(x) > 0 ↦ γ_B(x) - i ω_B(x)` and
  `γ_B'(x) ≤ 0 ↦ γ_B(x) + i ω_B(x)`, mapping every saddle point `α_n` (and `α₀` when `p₀ > 0`) to
  positive frequency `+i ω_B(α_n)` and unifying `I₀` with `I_n`. This resolves the bracket and `I₀`
  orientation mismatches in published eqs. (3.4)–(3.5) and matches Examples 3.12(2)–(3), 3.13, 4.9,
  and Figure 6 verbatim (`ergodicFreq_pos_of_saddle`, `T12_ergodicCylinder_saddle`,
  `T144_ergodicPureIm_exists`, `P14_1_real_ergodicPureIm_pair`).
- **Proposition 4.2 refinement:** Formalization revealed a modular-arithmetic oversight in the
  motivational aside Proposition 4.2: the period average of `ξ_{μ(t)}(z ⊕_{μ(t)} w)` agrees with
  `ξ̄_{B^c}(z) + ξ̄_{B^c}(w)` modulo `2πi / L` in general rather than `2iΩ`. This is certified in
  `prop42_counterexample_mod_two_nyquist` on `𝕋_{1,2}` (`L = 3`, `Ω = 2π/3`) at `z = w = -1 + i/2`,
  where the discrepancy is `-2πi / 3 = -iΩ ≢ 0 (mod 2iΩ)`. All downstream definitions and theorems
  (Definition 4.3, Proposition 4.4, and the ergodic decomposition in Proposition 4.8) remain intact
  with the true Nyquist modulus `2iΩ`.
- **Propositions 4.5 & 4.6 boundary hypothesis:** Verified on `Γ₀ ∩ B^c` (matching Proposition 4.4(8)).
  On `ℙ_{1/4,1}`, `P14_1_real_ergodicPureIm_pair` constructs `r₂ < -5 < r₁ < -1` on `Γ₀ ∩ ℝ⁻` with
  `⊙ı(4π/5) = r₁`, `⊙ı(-4π/5) = r₂ = ⊟_{ℙ_{1/4,1}} r₁`, and `conj(e_{r₁}(1/4, 0)) ≠ e_{r₂}(1/4, 0)`,
  certifying that excluding `Γ₀ ∩ ℝ⁻` is genuinely necessary.

## Building & Auditing

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

## Licensing

- Lean source code: **Apache-2.0** (`LICENSE`).
- Blueprint exposition: **CC-BY-4.0** (`blueprint/LICENSE`).
