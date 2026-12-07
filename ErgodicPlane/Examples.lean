/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import ErgodicPlane.BoxPlus

/-!
# Concrete Examples and Counterexamples

This file formalizes the key structural examples and counterexamples for
John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale* (EJDE 2026):

1. **Examples 3.13, 4.1, and 4.9 (`𝕋_{1,2}` at `α₁ = -3/4`)**:
   * `T12_ergodicCylinder_saddle`: `ξ̄(-3/4) = -ln 2 + i π / 3`.
   * `T12_ergodicCylinderInv_missing`: `ξ̄⁻¹(-ln 2 - i π / 3) = none` (non-bijectivity of `ξ̄`).
   * `T12_boxPlus_none`: `(-3/4) ⊞_{𝕋_{1,2}} (-3/2) = none` (partiality of `⊞_T`).
   * `T12_ergodicRe_saddle`, `T12_ergodicPureIm_pi_div_three`, `T12_ergodic_decomp_saddle`:
     exact closed-form rectangular decomposition
     `-3/4 = ((-3 + √2) / 4) ⊞_{𝕋_{1,2}} (-3/4 + i √7 / 4)`.

2. **Example 3.12(2) (`𝕋_{1,4,4}` at `α₁ = -3/4`)**:
   * `T144_ergodicPureIm_exists`: `⊙ı(2π / 9) = -3/4`.
   * `T144_ergodicPureIm_neg_none`: `⊙ı(-2π / 9) = none` (witnessing the existence hypothesis in
     Definition 3.8 and Proposition 4.8).

3. **Proposition 4.2 sharpness counterexample (`𝕋_{1,2}` at `z = w = -1 + i / 2`)**:
   * `prop42_counterexample_mod_two_nyquist`: the period average of `ξ_{μ(t)}(z ⊕_{μ(t)} z)`
     differs from `2 ξ̄_{B^c}(z)` by `-2πi / 3 = -i Ω`, which is not a multiple of `2i Ω = 4πi / 3`,
     certifying that `mod 2πi / L` is strictly sharper than `mod 2iΩ` on nonuniform scales.

4. **Example 3.12(3) (`ℙ_{1/4, 1}` at `ω = ±4π / 5`)**:
   * `P14_1_real_ergodicPureIm_pair`: `Γ₀ ∩ ℝ⁻` contains two distinct real points
     `r₂ < -5 < r₁ < -1` with `⊙ı(4π / 5) = r₁`, `⊙ı(-4π / 5) = r₂`, `⊟_{ℙ_{1/4,1}} r₁ = r₂`,
     and `conj(e_{r₁}(1/4, 0)) ≠ e_{r₂}(1/4, 0)`, witnessing why Propositions 4.5–4.6 require
     `⊙ı ω ∉ ℝ`.
-/

@[expose] public section

open Set Filter Topology Real Complex MeasureTheory TimeScale

namespace ErgodicPlane

namespace Examples

/-! ### General evaluation helpers for `discretePeriodic` -/

private theorem discretePeriodic_contDensity_zero (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) : (PeriodicTimeScale.discretePeriodic μs hpos hne).contDensity = 0 := by
  let P := PeriodicTimeScale.discretePeriodic μs hpos hne
  unfold PeriodicTimeScale.contDensity
  have hcount : (P.T : Set ℝ).Countable := countable_range _
  have hnull : volume (Ico (0 : ℝ) μs.sum ∩ (P.T : Set ℝ)) = 0 :=
    measure_mono_null inter_subset_right (hcount.measure_zero volume)
  rw [PeriodicTimeScale.discretePeriodic_L]
  change (volume (Ico (0 : ℝ) μs.sum ∩ (P.T : Set ℝ))).toReal / μs.sum = 0
  rw [hnull]
  simp

private theorem discretePeriodic_mem_regressivePlane_iff (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) {z : ℂ} :
    z ∈ regressivePlane (PeriodicTimeScale.discretePeriodic μs hpos hne).T ↔
      ∀ k : Fin μs.length, 1 + (μs[k.1] : ℂ) * z ≠ 0 := by
  let P := PeriodicTimeScale.discretePeriodic μs hpos hne
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  constructor
  · intro hz k
    have hmem : PeriodicTimeScale.partialSum μs k.1 ∈ P.T :=
      ⟨k.1, by simp [Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]⟩
    have hmu := PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2
    rw [← hmu]
    exact hz _ hmem
  · intro hk t ht
    obtain ⟨r, hrIco, hrT, hrmu⟩ := P.exists_mem_Ico_mu_eq ht
    obtain ⟨m, rfl⟩ := hrT
    have hdiv0 : m / μs.length = 0 := by
      by_contra hne0
      have h1 : 1 ≤ m / μs.length := Nat.pos_of_ne_zero hne0
      have hnn : 0 ≤ PeriodicTimeScale.partialSum μs (m % μs.length) := by
        rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
        · simp [h0, PeriodicTimeScale.partialSum_zero]
        · simpa [PeriodicTimeScale.partialSum_zero] using
            (PeriodicTimeScale.partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le
      have hgeL : μs.sum ≤
          ((m / μs.length : ℕ) : ℝ) * μs.sum +
            PeriodicTimeScale.partialSum μs (m % μs.length) := by
        have h1' : (1 : ℝ) ≤ (m / μs.length : ℕ) := by exact_mod_cast h1
        have hLpos : 0 < μs.sum := P.hL
        nlinarith
      exact not_lt.mpr hgeL hrIco.2
    have hmlt : m < μs.length := (Nat.div_eq_zero_iff_lt hlen).mp hdiv0
    have hreq : ((m / μs.length : ℕ) : ℝ) * μs.sum +
        PeriodicTimeScale.partialSum μs (m % μs.length) =
        PeriodicTimeScale.partialSum μs m := by
      simp [hdiv0, Nat.mod_eq_of_lt hmlt]
    dsimp only at hrmu
    rw [hreq, PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne m hmlt] at hrmu
    rw [← hrmu]
    exact hk ⟨m, hmlt⟩

private theorem discretePeriodic_ergodicGrowthRateOff_eq (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) (z : ℂ) :
    (PeriodicTimeScale.discretePeriodic μs hpos hne).ergodicGrowthRateOff z =
      μs.sum⁻¹ * ∑ k : Fin μs.length, Real.log ‖1 + (μs[k.1] : ℂ) * z‖ := by
  unfold PeriodicTimeScale.ergodicGrowthRateOff
  rw [PeriodicTimeScale.discretePeriodic_deltaIntegral, PeriodicTimeScale.discretePeriodic_L]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
  rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2, smul_eq_mul,
    hilgerGrowthRate_of_ne_zero hkpos.ne', mul_div_cancel₀ _ hkpos.ne']

private theorem discretePeriodic_ergodicFreqOff_eq (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) (z : ℂ) :
    (PeriodicTimeScale.discretePeriodic μs hpos hne).ergodicFreqOff z =
      μs.sum⁻¹ * ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z).arg := by
  unfold PeriodicTimeScale.ergodicFreqOff
  rw [PeriodicTimeScale.discretePeriodic_deltaIntegral, PeriodicTimeScale.discretePeriodic_L]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
  rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2, smul_eq_mul,
    hilgerFrequency_of_ne_zero hkpos.ne', mul_div_cancel₀ _ hkpos.ne']

private theorem discretePeriodic_gammaDeriv_eq (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) (x : ℝ) :
    (PeriodicTimeScale.discretePeriodic μs hpos hne).gammaDeriv x =
      μs.sum⁻¹ * ∑ k : Fin μs.length, μs[k.1] / (1 + μs[k.1] * x) := by
  unfold PeriodicTimeScale.gammaDeriv
  rw [PeriodicTimeScale.discretePeriodic_deltaIntegral, PeriodicTimeScale.discretePeriodic_L]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2, smul_eq_mul,
    div_eq_mul_inv]

private theorem discretePeriodic_nyquistFreq_eq (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) :
    (PeriodicTimeScale.discretePeriodic μs hpos hne).nyquistFreq =
      (((μs.length : ℝ) * Real.pi / μs.sum : ℝ) : WithTop ℝ) := by
  let P := PeriodicTimeScale.discretePeriodic μs hpos hne
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  have hpts_rsIco : P.rsIco =
      Set.range (fun k : Fin μs.length ↦ PeriodicTimeScale.partialSum μs k.1) := by
    ext t
    constructor
    · rintro ⟨⟨m, rfl⟩, htIco, _⟩
      have hdiv0 : m / μs.length = 0 := by
        by_contra hne0
        have h1 : 1 ≤ m / μs.length := Nat.pos_of_ne_zero hne0
        have hnn : 0 ≤ PeriodicTimeScale.partialSum μs (m % μs.length) := by
          rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
          · simp [h0, PeriodicTimeScale.partialSum_zero]
          · simpa [PeriodicTimeScale.partialSum_zero] using
              (PeriodicTimeScale.partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le
        have hgeL : μs.sum ≤
            ((m / μs.length : ℕ) : ℝ) * μs.sum +
              PeriodicTimeScale.partialSum μs (m % μs.length) := by
          have h1' : (1 : ℝ) ≤ (m / μs.length : ℕ) := by exact_mod_cast h1
          have hLpos : 0 < μs.sum := P.hL
          nlinarith
        exact not_lt.mpr hgeL htIco.2
      have hmlt : m < μs.length := (Nat.div_eq_zero_iff_lt hlen).mp hdiv0
      exact ⟨⟨m, hmlt⟩, by simp [hdiv0, Nat.mod_eq_of_lt hmlt]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k.1, by simp [Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]⟩, ⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos k.1 with h0 | hp
        · simp [h0, PeriodicTimeScale.partialSum_zero]
        · simpa [PeriodicTimeScale.partialSum_zero] using
            (PeriodicTimeScale.partialSum_strictMono hpos hp k.2.le).le
      · simpa [PeriodicTimeScale.partialSum, List.take_length, P] using
          PeriodicTimeScale.partialSum_strictMono hpos k.2 le_rfl
      · rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2]
        exact hpos _ (List.getElem_mem k.2)
  have hfin : P.rsIco.Finite := hpts_rsIco ▸ Set.finite_range _
  have hp0 : P.contDensity = 0 := discretePeriodic_contDensity_zero μs hpos hne
  have hcard : hfin.toFinset.card = μs.length := by
    have hinj : Function.Injective
        (fun k : Fin μs.length ↦ PeriodicTimeScale.partialSum μs k.1) := by
      intro i j hij
      ext
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact (PeriodicTimeScale.partialSum_strictMono hpos hlt j.2.le).ne hij
      · exact (PeriodicTimeScale.partialSum_strictMono hpos hgt i.2.le).ne hij.symm
    have hset : hfin.toFinset = Finset.univ.image
        (fun k : Fin μs.length ↦ PeriodicTimeScale.partialSum μs k.1) := by
      ext t
      simp [hpts_rsIco]
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  change P.nyquistFreq = _
  unfold PeriodicTimeScale.nyquistFreq
  split_ifs with h
  · have hcard' : h.2.toFinset.card = μs.length := by convert hcard
    rw [hcard', PeriodicTimeScale.discretePeriodic_L]
  · exact absurd ⟨hp0, hfin⟩ h

private theorem discretePeriodic_muMax_eq (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) {M : ℝ} (hM_mem : M ∈ μs) (hM_ge : ∀ m ∈ μs, m ≤ M) :
    (PeriodicTimeScale.discretePeriodic μs hpos hne).muMax = M := by
  let P := PeriodicTimeScale.discretePeriodic μs hpos hne
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hM_mem
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  have hmemk : PeriodicTimeScale.partialSum μs k ∈ P.T :=
    ⟨k, by simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]⟩
  have hle : M ≤ P.muMax := by
    rw [← hkeq, ← PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k hk]
    exact P.mu_le_muMax hmemk
  have hsc : P.HasScattered := by
    refine ⟨PeriodicTimeScale.partialSum μs k, hmemk, ?_⟩
    rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k hk]
    exact hpos _ (List.getElem_mem hk)
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
  obtain ⟨m, rfl⟩ := ht₀T
  have hdiv0 : m / μs.length = 0 := by
    by_contra hne0
    have h1 : 1 ≤ m / μs.length := Nat.pos_of_ne_zero hne0
    have hnn : 0 ≤ PeriodicTimeScale.partialSum μs (m % μs.length) := by
      rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
      · simp [h0, PeriodicTimeScale.partialSum_zero]
      · simpa [PeriodicTimeScale.partialSum_zero] using
          (PeriodicTimeScale.partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le
    have hgeL : μs.sum ≤
        ((m / μs.length : ℕ) : ℝ) * μs.sum +
          PeriodicTimeScale.partialSum μs (m % μs.length) := by
      have h1' : (1 : ℝ) ≤ (m / μs.length : ℕ) := by exact_mod_cast h1
      have hLpos : 0 < μs.sum := P.hL
      nlinarith
    exact not_lt.mpr hgeL ht₀Ico.2
  have hmlt : m < μs.length := (Nat.div_eq_zero_iff_lt hlen).mp hdiv0
  have hreq : ((m / μs.length : ℕ) : ℝ) * μs.sum +
      PeriodicTimeScale.partialSum μs (m % μs.length) =
      PeriodicTimeScale.partialSum μs m := by
    simp [hdiv0, Nat.mod_eq_of_lt hmlt]
  dsimp only at ht₀mu
  rw [hreq, PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne m hmlt] at ht₀mu
  have hge : P.muMax ≤ M := ht₀mu ▸ hM_ge _ (List.getElem_mem hmlt)
  exact le_antisymm hge hle

/-- Key algebraic identity on any discrete periodic time scale `𝕋_{μ₁,…,μ_N}`:
for EVERY `z ∈ ℂ_{μ(T)}` (both off and on the branch cut!),
`exp(L * ξ̄(z)) = ∏ k, (1 + μ_k * z)`. -/
theorem discretePeriodic_exp_L_mul_ergodicCylinder (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) {z : ℂ}
    (hz : z ∈ regressivePlane (PeriodicTimeScale.discretePeriodic μs hpos hne).T) :
    Complex.exp (((PeriodicTimeScale.discretePeriodic μs hpos hne).L : ℂ) *
        (PeriodicTimeScale.discretePeriodic μs hpos hne).ergodicCylinder z) =
      ∏ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z) := by
  let P := PeriodicTimeScale.discretePeriodic μs hpos hne
  have hreg := (discretePeriodic_mem_regressivePlane_iff μs hpos hne).mp hz
  have hLne : (μs.sum : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hL.ne'
  by_cases hBc : z ∈ P.branchCutCompl
  · rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hBc]
    have hcyl : (P.L : ℂ) * P.ergodicCylinderOff z =
        ∑ k : Fin μs.length, Complex.log (1 + (μs[k.1] : ℂ) * z) := by
      unfold PeriodicTimeScale.ergodicCylinderOff
      rw [PeriodicTimeScale.discretePeriodic_deltaIntegral, PeriodicTimeScale.discretePeriodic_L,
        mul_inv_cancel_left₀ hLne]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
      have hkC : (μs[k.1] : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
      rw [PeriodicTimeScale.discretePeriodic_mu_partialSum μs hpos hne k.1 k.2,
        cylinder_of_ne_zero hkpos.ne', Complex.real_smul, mul_div_cancel₀ _ hkC]
    rw [hcyl, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ Complex.exp_log (hreg k)
  · have hB : z ∈ P.branchCut := by simpa [PeriodicTimeScale.branchCutCompl] using hBc
    have hzim : z.im = 0 := by
      unfold PeriodicTimeScale.branchCut at hB; split_ifs at hB with hmax
      · exact hB.1
      · exact hB.elim
    have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
    rw [P.ergodicCylinder_eq_of_mem_branchCut hB]
    have hcases : P.ergodicCylinderOnCut z.re =
        (P.ergodicGrowthRateOff (z.re : ℂ) : ℂ) +
          Complex.I * (P.ergodicFreqOff (z.re : ℂ) : ℂ) ∨
        P.ergodicCylinderOnCut z.re =
        (P.ergodicGrowthRateOff (z.re : ℂ) : ℂ) -
          Complex.I * (P.ergodicFreqOff (z.re : ℂ) : ℂ) := by
      unfold PeriodicTimeScale.ergodicCylinderOnCut; split_ifs <;> simp
    have hterm_plus : ∀ k : Fin μs.length,
        Complex.exp ((Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ) +
          Complex.I * ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)) = 1 + (μs[k.1] : ℂ) * z := by
      intro k
      rw [hzR, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.mpr (hreg k)), mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I _
    have hterm_minus : ∀ k : Fin μs.length,
        Complex.exp ((Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ) -
          Complex.I * ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)) = 1 + (μs[k.1] : ℂ) * z := by
      intro k
      have hreal : 1 + (μs[k.1] : ℂ) * (z.re : ℂ) = ((1 + μs[k.1] * z.re : ℝ) : ℂ) := by
        push_cast; ring
      have hne_r : 1 + μs[k.1] * z.re ≠ 0 := by
        intro h0; exact hreg k (by rw [← hzR, hreal, h0]; simp)
      have hrhs : 1 + (μs[k.1] : ℂ) * z = ((1 + μs[k.1] * z.re : ℝ) : ℂ) := by
        rw [← hreal, hzR]
      rw [hreal, hrhs, Complex.exp_sub, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hne_r)),
        Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · rw [abs_of_neg hlt, Complex.arg_ofReal_of_neg hlt, mul_comm Complex.I,
          Complex.exp_pi_mul_I]
        simp; ring
      · rw [abs_of_pos hgt, Complex.arg_ofReal_of_nonneg hgt.le]
        simp
    rcases hcases with hplus | hminus
    · rw [hplus, discretePeriodic_ergodicGrowthRateOff_eq, discretePeriodic_ergodicFreqOff_eq,
        PeriodicTimeScale.discretePeriodic_L]
      have harg : (μs.sum : ℂ) *
          (((μs.sum⁻¹ * ∑ k : Fin μs.length, Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℝ) : ℂ) +
            Complex.I * ((μs.sum⁻¹ * ∑ k : Fin μs.length,
              (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℝ) : ℂ)) =
          ∑ k : Fin μs.length, ((Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ) +
            Complex.I * ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_sum]
        set A : ℂ := ∑ k : Fin μs.length, (Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ)
        set B : ℂ := ∑ k : Fin μs.length, ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)
        field_simp [hLne]
      rw [harg, Complex.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ hterm_plus k
    · rw [hminus, discretePeriodic_ergodicGrowthRateOff_eq, discretePeriodic_ergodicFreqOff_eq,
        PeriodicTimeScale.discretePeriodic_L]
      have harg : (μs.sum : ℂ) *
          (((μs.sum⁻¹ * ∑ k : Fin μs.length, Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℝ) : ℂ) -
            Complex.I * ((μs.sum⁻¹ * ∑ k : Fin μs.length,
              (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℝ) : ℂ)) =
          ∑ k : Fin μs.length, ((Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ) -
            Complex.I * ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_sum]
        set A : ℂ := ∑ k : Fin μs.length, (Real.log ‖1 + (μs[k.1] : ℂ) * (z.re : ℂ)‖ : ℂ)
        set B : ℂ := ∑ k : Fin μs.length, ((1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg : ℂ)
        field_simp [hLne]
      rw [harg, Complex.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ hterm_minus k

/-! ### 1. Examples 3.13, 4.1, and 4.9: `𝕋_{1,2}` at `α₁ = -3/4` -/

/-- The discrete periodic time scale `𝕋_{1,2}` with graininesses `{1, 2}` and period `L = 3`. -/
def T12 : PeriodicTimeScale :=
  PeriodicTimeScale.discretePeriodic [1, 2]
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> norm_num)
    (by simp)

theorem T12_L : T12.L = 3 := by
  simp [T12, PeriodicTimeScale.discretePeriodic_L]; norm_num

theorem T12_nyquistFreq : T12.nyquistFreq = ((2 * Real.pi / 3 : ℝ) : WithTop ℝ) := by
  unfold T12
  rw [discretePeriodic_nyquistFreq_eq]
  congr 1; norm_num

theorem T12_muMax : T12.muMax = 2 := by
  unfold T12
  exact discretePeriodic_muMax_eq [1, 2] _ _ (by simp) (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> norm_num)

theorem T12_mem_regressivePlane_iff {z : ℂ} :
    z ∈ regressivePlane T12.T ↔ 1 + z ≠ 0 ∧ 1 + 2 * z ≠ 0 := by
  unfold T12
  rw [discretePeriodic_mem_regressivePlane_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h ⟨0, by decide⟩
    · simpa using h ⟨1, by decide⟩
  · rintro ⟨h0, h1⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1

private theorem T12_ergodicGrowthRateOff_eq (z : ℂ) :
    T12.ergodicGrowthRateOff z =
      (3 : ℝ)⁻¹ * (Real.log ‖1 + z‖ + Real.log ‖1 + 2 * z‖) := by
  unfold T12
  rw [discretePeriodic_ergodicGrowthRateOff_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
    List.sum_nil, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat]
  norm_num

private theorem T12_ergodicFreqOff_eq (z : ℂ) :
    T12.ergodicFreqOff z =
      (3 : ℝ)⁻¹ * ((1 + z).arg + (1 + 2 * z).arg) := by
  unfold T12
  rw [discretePeriodic_ergodicFreqOff_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
    List.sum_nil, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat]
  norm_num

private theorem T12_gammaDeriv_eq (x : ℝ) :
    T12.gammaDeriv x = (3 : ℝ)⁻¹ * (1 / (1 + x) + 2 / (1 + 2 * x)) := by
  unfold T12
  rw [discretePeriodic_gammaDeriv_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
    List.sum_nil, add_zero, one_mul]
  norm_num

theorem T12_exp_three_mul_ergodicCylinder {z : ℂ} (hz : z ∈ regressivePlane T12.T) :
    Complex.exp (3 * T12.ergodicCylinder z) = (1 + z) * (1 + 2 * z) := by
  have h := discretePeriodic_exp_L_mul_ergodicCylinder [1, 2]
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> norm_num)
    (by simp) hz
  change Complex.exp ((T12.L : ℂ) * T12.ergodicCylinder z) = _ at h
  rw [T12_L] at h
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two,
    Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
    Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h
  exact h

theorem T12_gammaDeriv_saddle : T12.gammaDeriv (-3 / 4) = 0 := by
  rw [T12_gammaDeriv_eq]; norm_num

/-- **Example 3.13 (part 1)**: On `𝕋_{1,2}`, the unique saddle point `α₁ = -3/4` maps to
`ξ̄(-3/4) = -ln 2 + i π / 3` (positive frequency). -/
theorem T12_ergodicCylinder_saddle :
    T12.ergodicCylinder ((-3 / 4 : ℝ) : ℂ) = -(Real.log 2 : ℂ) + Complex.I * (Real.pi / 3 : ℂ) := by
  have hB : ((-3 / 4 : ℝ) : ℂ) ∈ T12.branchCut := by
    unfold PeriodicTimeScale.branchCut
    rw [T12_muMax]
    split_ifs with h
    · exact ⟨by simp, by norm_num⟩
    · norm_num at h
  rw [T12.ergodicCylinder_eq_of_mem_branchCut hB, Complex.ofReal_re,
    T12.ergodicCylinderOnCut_of_gammaDeriv_eq_zero T12_gammaDeriv_saddle]
  have hre : T12.ergodicGrowthRateOff ((-3 / 4 : ℝ) : ℂ) = -Real.log 2 := by
    rw [T12_ergodicGrowthRateOff_eq]
    have h1 : ‖(1 : ℂ) + ((-3 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
      have : (1 : ℂ) + ((-3 / 4 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h2 : ‖(1 : ℂ) + 2 * ((-3 / 4 : ℝ) : ℂ)‖ = 1 / 2 := by
      have : (1 : ℂ) + 2 * ((-3 / 4 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1, h2]
    have hl1 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hl1, hl2]; ring
  have him : T12.ergodicFreqOff ((-3 / 4 : ℝ) : ℂ) = Real.pi / 3 := by
    rw [T12_ergodicFreqOff_eq]
    have h1 : ((1 : ℂ) + ((-3 / 4 : ℝ) : ℂ)).arg = 0 := by
      have : (1 : ℂ) + ((-3 / 4 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_nonneg (by norm_num)]
    have h2 : ((1 : ℂ) + 2 * ((-3 / 4 : ℝ) : ℂ)).arg = Real.pi := by
      have : (1 : ℂ) + 2 * ((-3 / 4 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_neg (by norm_num)]
    rw [h1, h2]; ring
  rw [hre, him]
  push_cast
  ring

/-- **Example 3.13 (part 2)**: On `𝕋_{1,2}`, the point `z* = -ln 2 - i π / 3 ∈ ℂ^Ω` has no
preimage under `ξ̄`, proving `ξ̄ : ℂ_{μ(𝕋_{1,2})} → ℂ^Ω` is not surjective. -/
theorem T12_ergodicCylinderInv_missing :
    (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)) ∈ ergodicStrip T12.nyquistFreq ∧
    T12.ergodicCylinderInv (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)) = none := by
  constructor
  · rw [T12_nyquistFreq]
    change -(2 * Real.pi / 3) < (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)).im ∧
      (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)).im ≤ 2 * Real.pi / 3
    have him : (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)).im = -(Real.pi / 3) := by
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, zero_mul,
        one_mul, zero_add, neg_zero, zero_sub]
    rw [him]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · by_contra hne
    obtain ⟨z, hz_some⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hz_reg, hz_eq⟩ := T12.ergodicCylinderInv_eq_some_iff.mp hz_some
    have hexp := T12_exp_three_mul_ergodicCylinder hz_reg
    rw [hz_eq] at hexp
    have hrhs : Complex.exp (3 * (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ))) = -1 / 8 := by
      have harg : (3 : ℂ) * (-(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ)) =
          ((-(3 * Real.log 2) : ℝ) : ℂ) + (-(Real.pi * Complex.I)) := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_neg, Complex.exp_pi_mul_I,
        Real.exp_neg,
        show 3 * Real.log 2 = Real.log (2 ^ 3 : ℝ) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by norm_num)]
      norm_num
    rw [hrhs] at hexp
    have hsq : (4 * z + 3) ^ 2 = 0 := by
      have : (4 * z + 3) ^ 2 = 8 * ((1 + z) * (1 + 2 * z) + 1 / 8) := by ring
      rw [this, ← hexp]
      ring
    have hz_val : z = ((-3 / 4 : ℝ) : ℂ) := by
      have h4 : 4 * z + 3 = 0 := sq_eq_zero_iff.mp hsq
      push_cast
      linear_combination h4 / 4
    rw [hz_val, T12_ergodicCylinder_saddle] at hz_eq
    have him := congrArg Complex.im hz_eq
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add, zero_sub, neg_zero] at him
    linarith [Real.pi_pos]

/-- **Example 4.1**: Lack of closure of `⊞_{𝕋_{1,2}}` — both `-3/4` and `-3/2` lie in
`ℂ_{μ(𝕋_{1,2})}`, yet `(-3/4) ⊞_{𝕋_{1,2}} (-3/2)` does not exist (`= none`). -/
theorem T12_boxPlus_none :
    ((-3 / 4 : ℝ) : ℂ) ∈ regressivePlane T12.T ∧
    ((-3 / 2 : ℝ) : ℂ) ∈ regressivePlane T12.T ∧
    T12.boxPlus ((-3 / 4 : ℝ) : ℂ) ((-3 / 2 : ℝ) : ℂ) = none := by
  have hreg1 : ((-3 / 4 : ℝ) : ℂ) ∈ regressivePlane T12.T := by
    rw [T12_mem_regressivePlane_iff]
    constructor <;> intro h <;> have := congrArg Complex.re h <;> norm_num at this
  have hreg2 : ((-3 / 2 : ℝ) : ℂ) ∈ regressivePlane T12.T := by
    rw [T12_mem_regressivePlane_iff]
    constructor <;> intro h <;> have := congrArg Complex.re h <;> norm_num at this
  refine ⟨hreg1, hreg2, ?_⟩
  have hcyl2 : T12.ergodicCylinder ((-3 / 2 : ℝ) : ℂ) = Complex.I * (2 * Real.pi / 3 : ℂ) := by
    have hB2 : ((-3 / 2 : ℝ) : ℂ) ∈ T12.branchCut := by
      unfold PeriodicTimeScale.branchCut
      rw [T12_muMax]
      split_ifs with h
      · exact ⟨by simp, by norm_num⟩
      · norm_num at h
    have hgd2 : ¬(0 < T12.gammaDeriv (-3 / 2)) := by
      rw [T12_gammaDeriv_eq]; norm_num
    rw [T12.ergodicCylinder_eq_of_mem_branchCut hB2, Complex.ofReal_re]
    unfold PeriodicTimeScale.ergodicCylinderOnCut
    simp only [hgd2, ↓reduceIte]
    have hre : T12.ergodicGrowthRateOff ((-3 / 2 : ℝ) : ℂ) = 0 := by
      rw [T12_ergodicGrowthRateOff_eq]
      have h1 : ‖(1 : ℂ) + ((-3 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        have : (1 : ℂ) + ((-3 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      have h2 : ‖(1 : ℂ) + 2 * ((-3 / 2 : ℝ) : ℂ)‖ = 2 := by
        have : (1 : ℂ) + 2 * ((-3 / 2 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [h1, h2, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    have him : T12.ergodicFreqOff ((-3 / 2 : ℝ) : ℂ) = 2 * Real.pi / 3 := by
      rw [T12_ergodicFreqOff_eq]
      have h1 : ((1 : ℂ) + ((-3 / 2 : ℝ) : ℂ)).arg = Real.pi := by
        have : (1 : ℂ) + ((-3 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.arg_ofReal_of_neg (by norm_num)]
      have h2 : ((1 : ℂ) + 2 * ((-3 / 2 : ℝ) : ℂ)).arg = Real.pi := by
        have : (1 : ℂ) + 2 * ((-3 / 2 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.arg_ofReal_of_neg (by norm_num)]
      rw [h1, h2]; ring
    rw [hre, him]
    push_cast
    ring
  unfold PeriodicTimeScale.boxPlus stripAdd
  rw [T12_ergodicCylinder_saddle, hcyl2, T12_nyquistFreq]
  have hwrap : wrapStrip ((2 * Real.pi / 3 : ℝ) : WithTop ℝ)
      ((-(Real.log 2 : ℂ) + Complex.I * (Real.pi / 3 : ℂ)) + Complex.I * (2 * Real.pi / 3 : ℂ)) =
      -(Real.log 2 : ℂ) - Complex.I * (Real.pi / 3 : ℂ) := by
    have hΩ : 0 < 2 * Real.pi / 3 := by positivity [Real.pi_pos]
    have him_sum :
        ((-(Real.log 2 : ℂ) + Complex.I * (Real.pi / 3 : ℂ)) +
          Complex.I * (2 * Real.pi / 3 : ℂ)).im = Real.pi := by
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, zero_mul, mul_zero, one_mul, zero_add, neg_zero,
        sub_zero]
      ring
    have hw_eq : -(Real.pi / 3) = wrapReal (2 * Real.pi / 3) Real.pi :=
      wrapReal_unique hΩ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (m := 1)
        (by push_cast; ring)
    apply Complex.ext
    · simp only [wrapStrip, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, zero_mul,
        mul_zero, one_mul, sub_zero, add_zero]
      ring
    · simp only [wrapStrip, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, him_sum, ← hw_eq,
        Complex.sub_im, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, neg_zero,
        zero_sub]
  rw [hwrap]
  exact T12_ergodicCylinderInv_missing.2

/-- **Example 4.9 (exact real part)**: `Re_{𝕋_{1,2}}(-3/4) = (-3 + √2) / 4 ≈ -0.396447`. -/
theorem T12_ergodicRe_saddle :
    T12.ergodicRe ((-3 / 4 : ℝ) : ℂ) = (-3 + Real.sqrt 2) / 4 := by
  set r : ℝ := (-3 + Real.sqrt 2) / 4
  have hr_gt : -1 / 2 < r := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [r]; linarith
  have hrBc : (r : ℂ) ∈ T12.branchCutCompl := by
    intro hB
    unfold PeriodicTimeScale.branchCut at hB
    rw [T12_muMax] at hB
    split_ifs at hB with h
    · have hle : r ≤ -(2 : ℝ)⁻¹ := by simpa using hB.2
      linarith
    · norm_num at h
  have h1r_pos : 0 < 1 + r := by linarith
  have h2r_pos : 0 < 1 + 2 * r := by linarith
  have hprod : (1 + r) * (1 + 2 * r) = 1 / 8 := by
    dsimp only [r]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hcyl_r : T12.ergodicCylinder (r : ℂ) = -(Real.log 2 : ℂ) := by
    rw [T12.ergodicCylinder_eq_of_mem_branchCutCompl hrBc]
    apply Complex.ext
    · rw [T12.ergodicCylinderOff_re, T12_ergodicGrowthRateOff_eq]
      have h1 : ‖(1 : ℂ) + (r : ℂ)‖ = 1 + r := by
        have : (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1r_pos]
      have h2 : ‖(1 : ℂ) + 2 * (r : ℂ)‖ = 1 + 2 * r := by
        have : (1 : ℂ) + 2 * (r : ℂ) = ((1 + 2 * r : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2r_pos]
      simp only [Complex.neg_re, Complex.ofReal_re]
      rw [h1, h2, ← Real.log_mul h1r_pos.ne' h2r_pos.ne', hprod,
        show (1 / 8 : ℝ) = (2 ^ 3 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    · rw [T12.ergodicCylinderOff_im, T12.ergodicFreqOff_eq_zero_of_im_eq_zero hrBc (by simp)]
      simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]
  have hgr : T12.ergodicGrowthRate ((-3 / 4 : ℝ) : ℂ) = -Real.log 2 := by
    unfold PeriodicTimeScale.ergodicGrowthRate
    rw [T12_ergodicCylinder_saddle]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_im, zero_mul,
      one_mul]
    ring
  have hinj := T12.injOn_ergodicCylinder
    (T12.branchCutCompl_subset_regressivePlane
      (T12.ergodicRe_mem_branchCutCompl ((-3 / 4 : ℝ) : ℂ)))
    (T12.branchCutCompl_subset_regressivePlane hrBc)
    (by rw [T12.ergodicCylinder_ergodicRe, hgr, hcyl_r, Complex.ofReal_neg])
  exact Complex.ofReal_injective hinj

/-- **Example 4.9 (exact pure imaginary projection)**:
`⊙ı(π/3) = -3/4 + i √7 / 4 ≈ -0.75 + 0.661438 i`. -/
theorem T12_ergodicPureIm_pi_div_three :
    T12.ergodicPureIm (Real.pi / 3) =
      some ((-3 / 4 : ℝ) + Complex.I * (Real.sqrt 7 / 4 : ℝ)) := by
  set w : ℂ := (-3 / 4 : ℝ) + Complex.I * (Real.sqrt 7 / 4 : ℝ)
  have hsqrt7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hwim : w.im = Real.sqrt 7 / 4 := by simp [w]
  have hwBc : w ∈ T12.branchCutCompl := by
    intro hB
    unfold PeriodicTimeScale.branchCut at hB
    rw [T12_muMax] at hB
    split_ifs at hB with h
    · linarith [hB.1]
    · norm_num at h
  have hwreg : w ∈ regressivePlane T12.T := T12.branchCutCompl_subset_regressivePlane hwBc
  have h1w_sq : ‖(1 : ℂ) + w‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + w).re = 1 / 4 := by simp [w]; norm_num
    have him : ((1 : ℂ) + w).im = Real.sqrt 7 / 4 := by simp [w]
    rw [hre, him]
    have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h2w_sq : ‖(1 : ℂ) + 2 * w‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + 2 * w).re = -1 / 2 := by simp [w]; norm_num
    have him : ((1 : ℂ) + 2 * w).im = Real.sqrt 7 / 2 := by simp [w]; ring
    rw [hre, him]
    have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h1w_pos : 0 < ‖(1 : ℂ) + w‖ := by
    have : 0 < ‖(1 : ℂ) + w‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at this; norm_num at this)
  have h2w_pos : 0 < ‖(1 : ℂ) + 2 * w‖ := by
    have : 0 < ‖(1 : ℂ) + 2 * w‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at this; norm_num at this)
  have hprod_norm : ‖(1 : ℂ) + w‖ * ‖(1 : ℂ) + 2 * w‖ = 1 := by
    have hsq : (‖(1 : ℂ) + w‖ * ‖(1 : ℂ) + 2 * w‖) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, h1w_sq, h2w_sq]; norm_num
    nlinarith [mul_pos h1w_pos h2w_pos]
  have hγ : T12.ergodicGrowthRate w = 0 := by
    rw [T12.ergodicGrowthRate_eq_off, T12_ergodicGrowthRateOff_eq,
      ← Real.log_mul h1w_pos.ne' h2w_pos.ne', hprod_norm, Real.log_one, mul_zero]
  have hprod_eq : ((1 : ℂ) + w) * ((1 : ℂ) + 2 * w) = -1 := by
    apply Complex.ext
    · simp only [w, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re]
      have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    · simp only [w, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_im]
      ring
  have harg_sum : ((1 : ℂ) + w).arg + ((1 : ℂ) + 2 * w).arg = Real.pi := by
    have h1im : 0 < ((1 : ℂ) + w).im := by simp [w]
    have h2im : 0 < ((1 : ℂ) + 2 * w).im := by simp [w]
    have harg_bounds : ∀ u : ℂ, 0 < u.im → 0 < u.arg ∧ u.arg < Real.pi := fun u hu ↦
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le)
          (fun h ↦ hu.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
       lt_of_le_of_ne (Complex.arg_le_pi u)
          (fun h ↦ hu.ne' (Complex.arg_eq_pi_iff.mp h).2)⟩
    have h1a := harg_bounds _ h1im
    have h2a := harg_bounds _ h2im
    have hexp : Complex.exp ((((1 : ℂ) + w).arg + ((1 : ℂ) + 2 * w).arg : ℝ) * Complex.I) =
        Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
      have h1 := Complex.norm_mul_exp_arg_mul_I ((1 : ℂ) + w)
      have h2 := Complex.norm_mul_exp_arg_mul_I ((1 : ℂ) + 2 * w)
      have hmul := congrArg₂ (· * ·) h1 h2
      rw [hprod_eq] at hmul
      calc Complex.exp ((((1 : ℂ) + w).arg + ((1 : ℂ) + 2 * w).arg : ℝ) * Complex.I)
          = (1 : ℂ) * (Complex.exp (((1 : ℂ) + w).arg * Complex.I) *
              Complex.exp (((1 : ℂ) + 2 * w).arg * Complex.I)) := by
            rw [one_mul, ← Complex.exp_add]; push_cast; ring_nf
        _ = ((‖(1 : ℂ) + w‖ * ‖(1 : ℂ) + 2 * w‖ : ℝ) : ℂ) *
              (Complex.exp (((1 : ℂ) + w).arg * Complex.I) *
                Complex.exp (((1 : ℂ) + 2 * w).arg * Complex.I)) := by
            rw [hprod_norm]; simp
        _ = (‖(1 : ℂ) + w‖ * Complex.exp (((1 : ℂ) + w).arg * Complex.I)) *
              (‖(1 : ℂ) + 2 * w‖ * Complex.exp (((1 : ℂ) + 2 * w).arg * Complex.I)) := by
            push_cast; ring
        _ = -1 := hmul
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_im := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, mul_one, add_zero, sub_zero] at hk_im
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, h1a.1, h2a.1]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, h1a.2, h2a.2]
      have hi1 : (-1 : ℤ) < k := by exact_mod_cast h1
      have hi2 : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hk0] at hk_im
    simp only [Int.cast_zero, zero_mul, add_zero] at hk_im
    exact hk_im
  have hω : T12.ergodicFreq w = Real.pi / 3 := by
    unfold PeriodicTimeScale.ergodicFreq
    rw [T12.ergodicCylinder_eq_of_mem_branchCutCompl hwBc, T12.ergodicCylinderOff_im,
      T12_ergodicFreqOff_eq, harg_sum]
    ring
  exact T12.ergodicPureIm_eq_some_iff.mpr ⟨⟨hwreg, hγ⟩, hω⟩

/-- **Example 4.9 (exact rectangular ergodic decomposition of `α₁ = -3/4`)**:
`-3/4 = ((-3 + √2) / 4) ⊞_{𝕋_{1,2}} (-3/4 + i √7 / 4)`. -/
theorem T12_ergodic_decomp_saddle :
    T12.boxPlus ((((-3 + Real.sqrt 2) / 4 : ℝ) : ℂ))
      ((-3 / 4 : ℝ) + Complex.I * (Real.sqrt 7 / 4 : ℝ)) = some ((-3 / 4 : ℝ) : ℂ) := by
  have hreg : ((-3 / 4 : ℝ) : ℂ) ∈ regressivePlane T12.T := T12_boxPlus_none.1
  have him : T12.ergodicIm ((-3 / 4 : ℝ) : ℂ) = Real.pi / 3 := by
    unfold PeriodicTimeScale.ergodicIm PeriodicTimeScale.ergodicFreq
    rw [T12_ergodicCylinder_saddle]
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add, neg_zero]
  have hdecomp := T12.ergodic_decomp hreg (by rw [him]; exact T12_ergodicPureIm_pi_div_three)
  rwa [T12_ergodicRe_saddle] at hdecomp

/-! ### 2. Example 3.12(2): `𝕋_{1,4,4}` at `α₁ = -3/4` -/

/-- The discrete periodic time scale `𝕋_{1,4,4}` with graininesses `{1, 4, 4}`
and period `L = 9`. -/
def T144 : PeriodicTimeScale :=
  PeriodicTimeScale.discretePeriodic [1, 4, 4]
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num)
    (by simp)

theorem T144_L : T144.L = 9 := by
  simp [T144, PeriodicTimeScale.discretePeriodic_L]; norm_num

theorem T144_nyquistFreq : T144.nyquistFreq = ((Real.pi / 3 : ℝ) : WithTop ℝ) := by
  unfold T144
  rw [discretePeriodic_nyquistFreq_eq]
  congr 1; simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]; ring

theorem T144_muMax : T144.muMax = 4 := by
  unfold T144
  exact discretePeriodic_muMax_eq [1, 4, 4] _ _ (by simp) (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> norm_num)

theorem T144_mem_regressivePlane_iff {z : ℂ} :
    z ∈ regressivePlane T144.T ↔ 1 + z ≠ 0 ∧ 1 + 4 * z ≠ 0 := by
  unfold T144
  rw [discretePeriodic_mem_regressivePlane_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h ⟨0, by decide⟩
    · simpa using h ⟨1, by decide⟩
  · rintro ⟨h0, h1⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1
    | 2, _ => simpa using h1

private theorem T144_ergodicGrowthRateOff_eq (z : ℂ) :
    T144.ergodicGrowthRateOff z =
      (9 : ℝ)⁻¹ * (Real.log ‖1 + z‖ + 2 * Real.log ‖1 + 4 * z‖) := by
  unfold T144
  rw [discretePeriodic_ergodicGrowthRateOff_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
    List.sum_cons, List.sum_nil, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat]
  ring

private theorem T144_ergodicFreqOff_eq (z : ℂ) :
    T144.ergodicFreqOff z =
      (9 : ℝ)⁻¹ * ((1 + z).arg + 2 * (1 + 4 * z).arg) := by
  unfold T144
  rw [discretePeriodic_ergodicFreqOff_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
    List.sum_cons, List.sum_nil, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat]
  ring

private theorem T144_gammaDeriv_eq (x : ℝ) :
    T144.gammaDeriv x = (9 : ℝ)⁻¹ * (1 / (1 + x) + 8 / (1 + 4 * x)) := by
  unfold T144
  rw [discretePeriodic_gammaDeriv_eq]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
    List.sum_cons, List.sum_nil, add_zero, one_mul]
  ring

theorem T144_exp_nine_mul_ergodicCylinder {z : ℂ} (hz : z ∈ regressivePlane T144.T) :
    Complex.exp (9 * T144.ergodicCylinder z) = (1 + z) * (1 + 4 * z) ^ 2 := by
  have h := discretePeriodic_exp_L_mul_ergodicCylinder [1, 4, 4]
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num)
    (by simp) hz
  change Complex.exp ((T144.L : ℂ) * T144.ergodicCylinder z) = _ at h
  rw [T144_L] at h
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
    Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at h
  simpa [sq, mul_assoc] using h

theorem T144_gammaDeriv_saddle : T144.gammaDeriv (-3 / 4) = 0 := by
  rw [T144_gammaDeriv_eq]; norm_num

theorem T144_ergodicCylinder_saddle :
    T144.ergodicCylinder ((-3 / 4 : ℝ) : ℂ) = Complex.I * (2 * Real.pi / 9 : ℂ) := by
  have hB : ((-3 / 4 : ℝ) : ℂ) ∈ T144.branchCut := by
    unfold PeriodicTimeScale.branchCut
    rw [T144_muMax]
    split_ifs with h
    · exact ⟨by simp, by norm_num⟩
    · norm_num at h
  rw [T144.ergodicCylinder_eq_of_mem_branchCut hB, Complex.ofReal_re,
    T144.ergodicCylinderOnCut_of_gammaDeriv_eq_zero T144_gammaDeriv_saddle]
  have hre : T144.ergodicGrowthRateOff ((-3 / 4 : ℝ) : ℂ) = 0 := by
    rw [T144_ergodicGrowthRateOff_eq]
    have h1 : ‖(1 : ℂ) + ((-3 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
      have : (1 : ℂ) + ((-3 / 4 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h4 : ‖(1 : ℂ) + 4 * ((-3 / 4 : ℝ) : ℂ)‖ = 2 := by
      have : (1 : ℂ) + 4 * ((-3 / 4 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1, h4, show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; ring
  have him : T144.ergodicFreqOff ((-3 / 4 : ℝ) : ℂ) = 2 * Real.pi / 9 := by
    rw [T144_ergodicFreqOff_eq]
    have h1 : ((1 : ℂ) + ((-3 / 4 : ℝ) : ℂ)).arg = 0 := by
      have : (1 : ℂ) + ((-3 / 4 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_nonneg (by norm_num)]
    have h4 : ((1 : ℂ) + 4 * ((-3 / 4 : ℝ) : ℂ)).arg = Real.pi := by
      have : (1 : ℂ) + 4 * ((-3 / 4 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_neg (by norm_num)]
    rw [h1, h4]; ring
  rw [hre, him]
  push_cast
  ring

/-- **Example 3.12(2) (part 1)**: On `𝕋_{1,4,4}`, the saddle point `-3/4` lies on `Γ₀` and
`⊙ı(2π / 9) = -3/4`. -/
theorem T144_ergodicPureIm_exists :
    T144.ergodicPureIm (2 * Real.pi / 9) = some ((-3 / 4 : ℝ) : ℂ) := by
  have hreg : ((-3 / 4 : ℝ) : ℂ) ∈ regressivePlane T144.T := by
    rw [T144_mem_regressivePlane_iff]
    constructor <;> intro h <;> have := congrArg Complex.re h <;> norm_num at this
  refine T144.ergodicPureIm_eq_some_iff.mpr ⟨⟨hreg, ?_⟩, ?_⟩
  · unfold PeriodicTimeScale.ergodicGrowthRate; rw [T144_ergodicCylinder_saddle]; simp
  · unfold PeriodicTimeScale.ergodicFreq; rw [T144_ergodicCylinder_saddle]; simp

/-- **Example 3.12(2) (part 2)**: On `𝕋_{1,4,4}`, `⊙ı(-2π / 9)` does not exist (`= none`),
witnessing why Definition 3.8 and Proposition 4.8 require existence of `⊙ı ω`. -/
theorem T144_ergodicPureIm_neg_none :
    T144.ergodicPureIm (-(2 * Real.pi / 9)) = none := by
  by_contra hne
  obtain ⟨z, hz_some⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hz_reg, hz_eq⟩ := T144.ergodicCylinderInv_eq_some_iff.mp hz_some
  have hexp := T144_exp_nine_mul_ergodicCylinder hz_reg
  rw [hz_eq] at hexp
  have hrhs : Complex.exp (9 * (Complex.I * ((-(2 * Real.pi / 9) : ℝ) : ℂ))) = 1 := by
    have harg : (9 : ℂ) * (Complex.I * ((-(2 * Real.pi / 9) : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hrhs] at hexp
  have hfac : z * (4 * z + 3) ^ 2 = 0 := by
    have : z * (4 * z + 3) ^ 2 = (1 + z) * (1 + 4 * z) ^ 2 - 1 := by ring
    rw [this, ← hexp]
    ring
  rcases mul_eq_zero.mp hfac with rfl | hsq
  · rw [T144.ergodicCylinder_zero] at hz_eq
    have him := congrArg Complex.im hz_eq
    simp only [Complex.zero_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    linarith [Real.pi_pos]
  · have hz_val : z = ((-3 / 4 : ℝ) : ℂ) := by
      have h4 : 4 * z + 3 = 0 := sq_eq_zero_iff.mp hsq
      push_cast; linear_combination h4 / 4
    rw [hz_val, T144_ergodicCylinder_saddle] at hz_eq
    have him := congrArg Complex.im hz_eq
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, one_mul, zero_add, sub_zero] at him
    linarith [Real.pi_pos]

/-! ### 3. Proposition 4.2 Sharpness Counterexample (`𝕋_{1,2}` at `z = w = -1 + i / 2`) -/

/-- **Proposition 4.2 Counterexample**: On `𝕋_{1,2}` (`L = 3`, `Ω = 2π / 3`, `2Ω = 4π / 3`), for
`z = -1 + i / 2 ∈ B^c`, the period average of `ξ_{μ(t)}(z ⊕_{μ(t)} z)` differs from
`2 ξ̄_{B^c}(z)` by `-2πi / 3 = -i Ω`, which is NOT an integer multiple of `2i Ω = 4πi / 3`.
This certifies that the `mod 2πi / L` congruence in `ergodicCylinder_hilgerAdd_mod` is strictly
sharper than the published `mod 2iΩ` statement. -/
theorem prop42_counterexample_mod_two_nyquist :
    let z : ℂ := -1 + Complex.I / 2
    z ∈ T12.branchCutCompl ∧
    (T12.L : ℂ)⁻¹ * T12.T.deltaIntegral
        (fun τ ↦ cylinder (T12.T.μ τ) (hilgerAdd (T12.T.μ τ) z z)) 0 T12.L =
      2 * T12.ergodicCylinderOff z - (2 * Real.pi / 3 : ℂ) * Complex.I ∧
    ¬∃ k : ℤ, (T12.L : ℂ)⁻¹ * T12.T.deltaIntegral
        (fun τ ↦ cylinder (T12.T.μ τ) (hilgerAdd (T12.T.μ τ) z z)) 0 T12.L =
      T12.ergodicCylinderOff z + T12.ergodicCylinderOff z +
        (k : ℂ) * (2 * Complex.I * (2 * Real.pi / 3 : ℂ)) := by
  intro z
  have hzBc : z ∈ T12.branchCutCompl := by
    intro hB
    unfold PeriodicTimeScale.branchCut at hB
    rw [T12_muMax] at hB
    split_ifs at hB with h
    · have : z.im = 1 / 2 := by simp [z]
      linarith [hB.1]
    · norm_num at h
  -- Exact values of `1 + μ z` and `1 + μ (z ⊕_μ z) = (1 + μ z)^2` at `μ = 1` and `μ = 2`.
  have h1z : (1 : ℂ) + z = Complex.I / 2 := by dsimp [z]; ring
  have h2z : (1 : ℂ) + 2 * z = -1 + Complex.I := by dsimp [z]; ring
  have h1zz : (1 : ℂ) + hilgerAdd 1 z z = -1 / 4 := by
    have : (1 : ℂ) + hilgerAdd 1 z z = ((1 : ℂ) + z) ^ 2 := by
      unfold hilgerAdd; push_cast; ring
    rw [this, h1z, div_pow, Complex.I_sq]; norm_num
  have h2zz : (1 : ℂ) + 2 * hilgerAdd 2 z z = -2 * Complex.I := by
    have : (1 : ℂ) + 2 * hilgerAdd 2 z z = ((1 : ℂ) + 2 * z) ^ 2 := by
      unfold hilgerAdd; push_cast; ring
    rw [this, h2z]
    linear_combination Complex.I_sq * (1 : ℂ)
  -- Compute exact `log` differences at `μ = 1` (no wrap) and `μ = 2` (wrap by `-2πi`).
  have harg_1z : (Complex.I / 2).arg = Real.pi / 2 := by
    rw [show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
  have harg_1zz : (-1 / 4 : ℂ).arg = Real.pi := by
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_neg (by norm_num)]
  have harg_2z : (-1 + Complex.I).arg = 3 * Real.pi / 4 := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpol : (-1 : ℂ) + Complex.I =
        (Real.sqrt 2 : ℂ) *
          (Complex.cos ((3 * Real.pi / 4 : ℝ) : ℂ) +
            Complex.sin ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]
        ring
      have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_four]
      rw [hcos, hsin]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      apply Complex.ext
      · simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.I_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.add_im]
        nlinarith
      · simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.I_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.add_re]
        nlinarith
    rw [hpol]
    exact Complex.arg_mul_cos_add_sin_mul_I hsqrt2
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_2zz : (-2 * Complex.I).arg = -(Real.pi / 2) := by
    rw [show -2 * Complex.I = ((2 : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]
  have hlog_1 : Complex.log (-1 / 4 : ℂ) = 2 * Complex.log (Complex.I / 2) := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero]
      have hn1 : ‖(-1 / 4 : ℂ)‖ = (1 / 2 : ℝ) ^ 2 := by
        rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hn2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
      rw [hn1, hn2, Real.log_pow]; push_cast; ring
    · simp only [Complex.log_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        add_zero, harg_1z, harg_1zz]
      ring
  have hlog_2 : Complex.log (-2 * Complex.I) =
      2 * Complex.log (-1 + Complex.I) - 2 * Real.pi * Complex.I := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, sub_zero, add_zero]
      have hn1 : ‖(-2 : ℂ) * Complex.I‖ = (Real.sqrt 2) ^ 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt (by norm_num)]
        norm_num
      have hn2 : ‖(-1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp; norm_num
      rw [hn1, hn2, Real.log_pow]; push_cast; ring
    · simp only [Complex.log_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, add_zero, sub_zero, harg_2z, harg_2zz]
      ring
  have hdiff :
      (T12.L : ℂ)⁻¹ * T12.T.deltaIntegral
          (fun τ ↦ cylinder (T12.T.μ τ) (hilgerAdd (T12.T.μ τ) z z)) 0 T12.L =
        2 * T12.ergodicCylinderOff z - (2 * Real.pi / 3 : ℂ) * Complex.I := by
    unfold PeriodicTimeScale.ergodicCylinderOff T12
    rw [PeriodicTimeScale.discretePeriodic_deltaIntegral,
      PeriodicTimeScale.discretePeriodic_deltaIntegral, PeriodicTimeScale.discretePeriodic_L]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons,
      List.sum_nil, add_zero]
    rw [PeriodicTimeScale.discretePeriodic_mu_partialSum [1, 2] _ _ 0 (by decide),
      PeriodicTimeScale.discretePeriodic_mu_partialSum [1, 2] _ _ 1 (by decide)]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
      cylinder_of_ne_zero (by norm_num : (1 : ℝ) ≠ 0),
      cylinder_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
      Complex.real_smul, Complex.ofReal_one, one_mul, div_one, Complex.ofReal_ofNat]
    have hcancel2 : ∀ w : ℂ, (2 : ℂ) * (w / 2) = w := fun w ↦ by ring
    rw [hcancel2, hcancel2, h1z, h2z, h1zz, h2zz, hlog_1, hlog_2]
    push_cast
    ring
  refine ⟨hzBc, hdiff, ?_⟩
  rintro ⟨k, hk⟩
  rw [hdiff] at hk
  have him' : -(2 * Real.pi / 3) = (k : ℝ) * (4 * Real.pi / 3) := by
    have hsub : -(2 * Real.pi / 3 : ℂ) * Complex.I =
        (k : ℂ) * (2 * Complex.I * (2 * Real.pi / 3 : ℂ)) := by
      linear_combination hk
    have hi := congrArg Complex.im hsub
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add] at hi
    linarith
  have hk_eq : (2 * k : ℤ) = -1 := by
    have hreal : ((2 * k : ℤ) : ℝ) = (-1 : ℝ) := by
      push_cast
      have : -1 = 2 * (k : ℝ) := by
        apply mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity [Real.pi_pos])
        linarith
      linarith
    exact_mod_cast hreal
  omega

/-! ### 4. Example 3.12(3): `ℙ_{1/4, 1}` and Real-Axis Roots on `Γ₀` -/

/-- The pulse time scale `ℙ_{1/4, 1}` with interval length `a = 1/4`, gap `b = 1`, `L = 5/4`. -/
noncomputable def P14_1 : PeriodicTimeScale :=
  PeriodicTimeScale.unionIntervals (1 / 4) 1 (by norm_num) (by norm_num)

theorem P14_1_L : P14_1.L = 5 / 4 := by
  change (1 / 4 : ℝ) + 1 = 5 / 4; norm_num

private theorem P14_1_Ico_inter_T :
    Ico (0 : ℝ) P14_1.L ∩ (P14_1.T : Set ℝ) = Icc (0 : ℝ) (1 / 4) := by
  ext t
  constructor
  · rintro ⟨⟨ht0, htL⟩, htT⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp htT
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simpa using hk
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      have : (5 / 4 : ℝ) ≤ (k : ℝ) * (1 / 4 + 1) := by nlinarith
      rw [P14_1_L] at htL
      linarith [hk.1]
  · intro ht
    refine ⟨⟨ht.1, by rw [P14_1_L]; linarith [ht.2]⟩, mem_iUnion.mpr ⟨0, by simpa using ht⟩⟩

private theorem P14_1_mu_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    P14_1.T.μ t = if t = 1 / 4 then 1 else 0 := by
  split_ifs with heq
  · subst heq
    have hnext : (5 / 4 : ℝ) ∈ P14_1.T :=
      mem_iUnion.mpr ⟨1, by norm_num⟩
    have hσ : P14_1.T.σ (1 / 4) = 5 / 4 := by
      rw [P14_1.T.sigma_eq_sInf ⟨5 / 4, hnext, by norm_num⟩]
      apply le_antisymm
      · exact csInf_le ⟨1 / 4, fun _ hs ↦ hs.2.le⟩ ⟨hnext, by norm_num⟩
      · refine le_csInf ⟨5 / 4, hnext, by norm_num⟩ ?_
        rintro s ⟨hsT, hts⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hsT
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp at hj; linarith [hj.2]
        · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
          have : (5 / 4 : ℝ) ≤ (j : ℝ) * (1 / 4 + 1) := by nlinarith
          exact this.trans hj.1
    unfold TimeScale.μ
    rw [hσ]; norm_num
  · have hlt : t < 1 / 4 := lt_of_le_of_ne ht.2 heq
    have hrd : P14_1.T.IsRightDense t := by
      rw [P14_1.T.isRightDense_iff (mem_iUnion.mpr ⟨0, by simpa using ht⟩)]
      intro ε hε
      let δ := min (ε / 2) ((1 / 4 - t) / 2)
      have hpos_m : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
      refine ⟨t + δ, mem_iUnion.mpr ⟨0, ?_⟩, by linarith, ?_⟩
      · simp only [Nat.cast_zero, zero_mul, zero_add, mem_Icc]
        exact ⟨by linarith [ht.1], by linarith [min_le_right (ε / 2) ((1 / 4 - t) / 2)]⟩
      · linarith [min_le_left (ε / 2) ((1 / 4 - t) / 2)]
    exact hrd.mu_eq_zero

private theorem P14_1_rsIco_eq : P14_1.rsIco = {1 / 4} := by
  ext t
  constructor
  · rintro ⟨htT, htIco, hμ⟩
    have htIcc : t ∈ Icc (0 : ℝ) (1 / 4) := P14_1_Ico_inter_T ▸ ⟨htIco, htT⟩
    rw [P14_1_mu_on_Icc htIcc] at hμ
    rw [Set.mem_singleton_iff]
    by_contra hne
    simp only [hne, ↓reduceIte] at hμ
    exact lt_irrefl 0 hμ
  · rintro rfl
    refine ⟨mem_iUnion.mpr ⟨0, by norm_num⟩, ⟨by norm_num, by rw [P14_1_L]; norm_num⟩, ?_⟩
    rw [P14_1_mu_on_Icc (by norm_num)]
    simp

private theorem P14_1_muMax : P14_1.muMax = 1 := by
  have hmem : (1 / 4 : ℝ) ∈ P14_1.T := mem_iUnion.mpr ⟨0, by norm_num⟩
  have h1 : P14_1.T.μ (1 / 4) = 1 := by rw [P14_1_mu_on_Icc (by norm_num)]; simp
  have hle : 1 ≤ P14_1.muMax := h1 ▸ P14_1.mu_le_muMax hmem
  have hsc : P14_1.HasScattered := ⟨1 / 4, hmem, by rw [h1]; norm_num⟩
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P14_1.exists_mu_eq_muMax hsc
  have ht₀Icc : t₀ ∈ Icc (0 : ℝ) (1 / 4) := P14_1_Ico_inter_T ▸ ⟨ht₀Ico, ht₀T⟩
  rw [P14_1_mu_on_Icc ht₀Icc] at ht₀mu
  have hge : P14_1.muMax ≤ 1 := by split_ifs at ht₀mu <;> linarith
  exact le_antisymm hge hle

private theorem P14_1_contDensity : P14_1.contDensity = 1 / 5 := by
  unfold PeriodicTimeScale.contDensity
  rw [P14_1_Ico_inter_T, Real.volume_Icc, P14_1_L]
  norm_num

private theorem P14_1_mem_regressivePlane_iff {z : ℂ} :
    z ∈ regressivePlane P14_1.T ↔ 1 + z ≠ 0 := by
  constructor
  · intro hz
    have hmem : (1 / 4 : ℝ) ∈ P14_1.T := mem_iUnion.mpr ⟨0, by norm_num⟩
    have h1 : P14_1.T.μ (1 / 4) = 1 := by rw [P14_1_mu_on_Icc (by norm_num)]; simp
    have h := hz (1 / 4) hmem
    rw [h1] at h
    simpa using h
  · intro h1z t ht
    obtain ⟨r, hrIco, hrT, hrmu⟩ := P14_1.exists_mem_Ico_mu_eq ht
    have hrIcc : r ∈ Icc (0 : ℝ) (1 / 4) := P14_1_Ico_inter_T ▸ ⟨hrIco, hrT⟩
    rw [P14_1_mu_on_Icc hrIcc] at hrmu
    rw [← hrmu]
    split_ifs
    · simpa using h1z
    · simp

private theorem P14_1_tsum_rsIco {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : P14_1.rsIco → E) :
    ∑' t : P14_1.rsIco, g t = g ⟨1 / 4, by rw [P14_1_rsIco_eq]; rfl⟩ := by
  let : Unique P14_1.rsIco :=
    { default := ⟨1 / 4, by rw [P14_1_rsIco_eq]; rfl⟩
      uniq := fun ⟨t, ht⟩ ↦ by ext; rw [P14_1_rsIco_eq] at ht; exact ht }
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rfl

private theorem P14_1_ergodicGrowthRateOff_eq (z : ℂ) :
    P14_1.ergodicGrowthRateOff z = (4 / 5 : ℝ) * ((1 / 4 : ℝ) * z.re + Real.log ‖1 + z‖) := by
  rw [P14_1.ergodicGrowthRateOff_eq_tsum, P14_1_contDensity, P14_1_L, P14_1_tsum_rsIco]
  have hμ : P14_1.T.μ (1 / 4) = 1 := by rw [P14_1_mu_on_Icc (by norm_num)]; simp
  change (1 / 5 : ℝ) * z.re + (5 / 4 : ℝ)⁻¹ * Real.log ‖1 + (P14_1.T.μ (1 / 4) : ℂ) * z‖ = _
  rw [hμ]
  simp only [Complex.ofReal_one, one_mul]
  ring

private theorem P14_1_ergodicFreqOff_eq (z : ℂ) :
    P14_1.ergodicFreqOff z = (4 / 5 : ℝ) * ((1 / 4 : ℝ) * z.im + (1 + z).arg) := by
  rw [P14_1.ergodicFreqOff_eq_tsum, P14_1_contDensity, P14_1_L, P14_1_tsum_rsIco]
  have hμ : P14_1.T.μ (1 / 4) = 1 := by rw [P14_1_mu_on_Icc (by norm_num)]; simp
  change (1 / 5 : ℝ) * z.im + (5 / 4 : ℝ)⁻¹ * (1 + (P14_1.T.μ (1 / 4) : ℂ) * z).arg = _
  rw [hμ]
  simp only [Complex.ofReal_one, one_mul]
  ring

private theorem P14_1_gammaDeriv_eq {x : ℝ} (hx : 1 + x ≠ 0) :
    P14_1.gammaDeriv x = (4 / 5 : ℝ) * (1 / 4 + 1 / (1 + x)) := by
  have hreg : (x : ℂ) ∈ regressivePlane P14_1.T := by
    rw [P14_1_mem_regressivePlane_iff]
    intro h0; exact hx (by simpa using congrArg Complex.re h0)
  rw [P14_1.gammaDeriv_eq_tsum hreg, P14_1_contDensity, P14_1_L, P14_1_tsum_rsIco]
  have hμ : P14_1.T.μ (1 / 4) = 1 := by rw [P14_1_mu_on_Icc (by norm_num)]; simp
  change (1 / 5 : ℝ) + (5 / 4 : ℝ)⁻¹ * (P14_1.T.μ (1 / 4) / (1 + P14_1.T.μ (1 / 4) * x)) = _
  rw [hμ]
  ring

private theorem P14_1_deltaExp_quarter (r : ℝ) :
    P14_1.T.deltaExp (fun _ ↦ (r : ℂ)) (1 / 4) 0 = Complex.exp ((r / 4 : ℝ) : ℂ) := by
  unfold deltaExp
  congr 1
  rw [P14_1.T.deltaIntegral_of_le _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  -- On `[0, 1/4)`, every point lies in `P14_1.T` with `μ = 0`, so `deltaMeasure = volume`.
  have hmeas : P14_1.T.deltaMeasure.restrict (Ico (0 : ℝ) (1 / 4)) =
      volume.restrict (Ico (0 : ℝ) (1 / 4)) := by
    have hsub : Ico (0 : ℝ) (1 / 4) ⊆ Ico (0 : ℝ) P14_1.L :=
      Ico_subset_Ico_right (by rw [P14_1_L]; norm_num)
    have hrest := Measure.restrict_restrict_of_subset hsub (μ := P14_1.T.deltaMeasure)
    rw [← hrest, P14_1.deltaMeasure_restrict_Ico_eq]
    have hdisj : (Measure.sum
        (fun t : P14_1.rsIco ↦ ENNReal.ofReal (P14_1.T.μ t) • Measure.dirac (t : ℝ))).restrict
        (Ico (0 : ℝ) (1 / 4)) = 0 := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_Ico),
        FunLike.coe_zero, Pi.zero_apply, P14_1_tsum_rsIco]
      change (ENNReal.ofReal (P14_1.T.μ (1 / 4)) • Measure.dirac (1 / 4 : ℝ))
          (s ∩ Ico (0 : ℝ) (1 / 4)) = 0
      simp [Measure.dirac_apply' _ (hs.inter measurableSet_Ico)]
    rw [Measure.restrict_add, hdisj, add_zero, Measure.restrict_restrict_of_subset
      (by
        intro t ht
        refine ⟨hsub ht, mem_iUnion.mpr ⟨0, ?_⟩⟩
        simp only [mem_Icc]
        push_cast
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  have hcongr : ∫ τ in Ico (0 : ℝ) (1 / 4), cylinder (P14_1.T.μ τ) (r : ℂ) ∂P14_1.T.deltaMeasure =
      ∫ _τ in Ico (0 : ℝ) (1 / 4), (r : ℂ) ∂volume := by
    rw [hmeas]
    refine setIntegral_congr_fun measurableSet_Ico fun τ hτ ↦ ?_
    have hμ0 : P14_1.T.μ τ = 0 := by
      rw [P14_1_mu_on_Icc ⟨hτ.1, hτ.2.le⟩]
      simp only [hτ.2.ne, ↓reduceIte]
    simp [hμ0]
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), Complex.real_smul]
  push_cast
  ring

/-- **Example 3.12(3) & Propositions 4.5–4.6 Boundary Witness**:
On `ℙ_{1/4, 1}`, the stability boundary `Γ₀` intersects `ℝ⁻` at two distinct real points
`r₂ ∈ (-17, -5)` and `r₁ ∈ (-5, -2)` with `⊙ı(4π/5) = r₁`, `⊙ı(-4π/5) = r₂`, and
`⊟_{ℙ_{1/4,1}} r₁ = r₂`. In particular, `conj(e_{r₁}(1/4, 0)) ≠ e_{r₂}(1/4, 0)`, witnessing that
Propositions 4.5 and 4.6 genuinely fail on `Γ₀ ∩ ℝ⁻` without the hypothesis `⊙ı ω ∉ ℝ`. -/
theorem P14_1_real_ergodicPureIm_pair :
    ∃ r₁ r₂ : ℝ, r₂ < -5 ∧ -5 < r₁ ∧ r₁ < -1 ∧
      P14_1.ergodicPureIm (4 * Real.pi / 5) = some (r₁ : ℂ) ∧
      P14_1.ergodicPureIm (-(4 * Real.pi / 5)) = some (r₂ : ℂ) ∧
      P14_1.boxNeg (r₁ : ℂ) = some (r₂ : ℂ) ∧
      starRingEnd ℂ (P14_1.T.deltaExp (fun _ ↦ (r₁ : ℂ)) (1 / 4) 0) ≠
        P14_1.T.deltaExp (fun _ ↦ (r₂ : ℂ)) (1 / 4) 0 := by
  let f : ℝ → ℝ := fun x ↦ P14_1.ergodicGrowthRateOff (x : ℂ)
  have hf_eq : ∀ x : ℝ, x < -1 → f x = (4 / 5 : ℝ) * ((1 / 4 : ℝ) * x + Real.log (-(1 + x))) := by
    intro x hx
    dsimp only [f]
    rw [P14_1_ergodicGrowthRateOff_eq]
    have hnorm : ‖(1 : ℂ) + (x : ℂ)‖ = -(1 + x) := by
      have : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    simp only [Complex.ofReal_re, hnorm]
  have hf_cont : ∀ a b : ℝ, b < -1 → ContinuousOn f (Icc a b) := by
    intro a b hb
    refine P14_1.continuousOn_ergodicGrowthRateOff.comp Complex.continuous_ofReal.continuousOn ?_
    intro x hx
    rw [P14_1_mem_regressivePlane_iff]
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [hx.2]
  -- Evaluate signs of `f` at `-17`, `-5`, and `-2` using only `Real.add_one_lt_exp`.
  have hf_neg5 : 0 < f (-5) := by
    rw [hf_eq (-5) (by norm_num)]
    have hlog4 : (5 / 4 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h16 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
        have hneg : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
          have := Real.add_one_lt_exp (show (-(1 / 6 : ℝ)) ≠ 0 by norm_num)
          linarith
        rw [Real.exp_neg] at hneg
        have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
        have hmul := mul_lt_mul_of_pos_right hneg hpos
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      have h4 : Real.exp (5 / 4 : ℝ) ^ 4 < (4 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h30 : Real.exp ((4 : ℕ) * (5 / 4 : ℝ)) = Real.exp (1 / 6 : ℝ) ^ 30 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [h30]
        calc Real.exp (1 / 6 : ℝ) ^ 30 < (6 / 5 : ℝ) ^ 30 := by gcongr
          _ < 4 ^ 4 := by norm_num
      by_contra hle
      push Not at hle
      have hpow : (4 : ℝ) ^ 4 ≤ Real.exp (5 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hle 4
      linarith
    have : -(1 + (-5 : ℝ)) = 4 := by norm_num
    rw [this]; linarith
  have hf_neg2 : f (-2) < 0 := by
    rw [hf_eq (-2) (by norm_num)]
    have : -(1 + (-2 : ℝ)) = 1 := by norm_num
    rw [this, Real.log_one]; norm_num
  have hf_neg17 : f (-17) < 0 := by
    rw [hf_eq (-17) (by norm_num)]
    have hlog16 : Real.log 16 < 17 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      have h4 : (16 : ℝ) ^ 4 < Real.exp (17 / 4 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h17 : Real.exp ((4 : ℕ) * (17 / 4 : ℝ)) = Real.exp 1 ^ 17 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [h17]
        calc (16 : ℝ) ^ 4 < (2 : ℝ) ^ 17 := by norm_num
          _ < Real.exp 1 ^ 17 := by gcongr
      by_contra hle
      push Not at hle
      have hpow : Real.exp (17 / 4 : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 4
      linarith
    have : -(1 + (-17 : ℝ)) = 16 := by norm_num
    rw [this]; linarith
  -- Apply IVT on `[-5, -2]` and `[-17, -5]`.
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (-5 : ℝ) ≤ -2) (hf_cont (-5) (-2) (by norm_num))
      ⟨hf_neg2.le, hf_neg5.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ :=
    intermediate_value_Icc (by norm_num : (-17 : ℝ) ≤ -5) (hf_cont (-17) (-5) (by norm_num))
      ⟨hf_neg17.le, hf_neg5.le⟩
  have hr₁_gt : -5 < r₁ := lt_of_le_of_ne hr₁_mem.1 (fun h ↦ by rw [← h] at hr₁_zero; linarith)
  have hr₁_lt : r₁ < -1 := lt_of_le_of_lt hr₁_mem.2 (by norm_num)
  have hr₂_lt : r₂ < -5 := lt_of_le_of_ne hr₂_mem.2 (fun h ↦ by rw [h] at hr₂_zero; linarith)
  change P14_1.ergodicGrowthRateOff (r₁ : ℂ) = 0 at hr₁_zero
  change P14_1.ergodicGrowthRateOff (r₂ : ℂ) = 0 at hr₂_zero
  -- Helper: compute `P14_1.ergodicCylinder (x : ℂ)` for `x < -1`.
  have hB_of_lt : ∀ x : ℝ, x < -1 → (x : ℂ) ∈ P14_1.branchCut := by
    intro x hx
    unfold PeriodicTimeScale.branchCut
    rw [P14_1_muMax]
    split_ifs with h
    · exact ⟨by simp, by norm_num; linarith⟩
    · norm_num at h
  have hreg_of_lt : ∀ x : ℝ, x < -1 → (x : ℂ) ∈ regressivePlane P14_1.T := by
    intro x hx
    rw [P14_1_mem_regressivePlane_iff]
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hfreq_of_lt : ∀ x : ℝ, x < -1 → P14_1.ergodicFreqOff (x : ℂ) = 4 * Real.pi / 5 := by
    intro x hx
    rw [P14_1_ergodicFreqOff_eq]
    have h1 : ((1 : ℂ) + (x : ℂ)).arg = Real.pi := by
      have : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_neg (by linarith)]
    simp [h1]; ring
  have hcyl_r₁ : P14_1.ergodicCylinder (r₁ : ℂ) = Complex.I * (4 * Real.pi / 5 : ℂ) := by
    have hgd : ¬(0 < P14_1.gammaDeriv r₁) := by
      rw [P14_1_gammaDeriv_eq (by linarith)]
      have hneg : 1 + r₁ < 0 := by linarith
      have h1 : 1 / (1 + r₁) < -(1 / 4 : ℝ) := by
        rw [div_lt_iff_of_neg hneg]; linarith
      linarith
    rw [P14_1.ergodicCylinder_eq_of_mem_branchCut (hB_of_lt r₁ hr₁_lt), Complex.ofReal_re]
    unfold PeriodicTimeScale.ergodicCylinderOnCut
    simp only [hgd, ↓reduceIte, hr₁_zero, hfreq_of_lt r₁ hr₁_lt]
    push_cast; ring
  have hcyl_r₂ : P14_1.ergodicCylinder (r₂ : ℂ) = -(Complex.I * (4 * Real.pi / 5 : ℂ)) := by
    have hgd : 0 < P14_1.gammaDeriv r₂ := by
      rw [P14_1_gammaDeriv_eq (by linarith)]
      have hneg : 1 + r₂ < 0 := by linarith
      have h1 : -(1 / 4 : ℝ) < 1 / (1 + r₂) := by
        rw [lt_div_iff_of_neg hneg]; linarith
      linarith
    rw [P14_1.ergodicCylinder_eq_of_mem_branchCut (hB_of_lt r₂ (by linarith)), Complex.ofReal_re]
    unfold PeriodicTimeScale.ergodicCylinderOnCut
    simp only [hgd, ↓reduceIte, hr₂_zero, hfreq_of_lt r₂ (by linarith)]
    push_cast; ring
  have hpure₁ : P14_1.ergodicPureIm (4 * Real.pi / 5) = some (r₁ : ℂ) := by
    refine P14_1.ergodicPureIm_eq_some_iff.mpr ⟨⟨hreg_of_lt r₁ hr₁_lt, ?_⟩, ?_⟩
    · unfold PeriodicTimeScale.ergodicGrowthRate; rw [hcyl_r₁]; simp
    · unfold PeriodicTimeScale.ergodicFreq; rw [hcyl_r₁]; simp
  have hpure₂ : P14_1.ergodicPureIm (-(4 * Real.pi / 5)) = some (r₂ : ℂ) := by
    refine P14_1.ergodicPureIm_eq_some_iff.mpr ⟨⟨hreg_of_lt r₂ (by linarith), ?_⟩, ?_⟩
    · unfold PeriodicTimeScale.ergodicGrowthRate; rw [hcyl_r₂]; simp
    · unfold PeriodicTimeScale.ergodicFreq; rw [hcyl_r₂]; simp
  have hnyq : P14_1.nyquistFreq = ⊤ := by
    unfold PeriodicTimeScale.nyquistFreq
    have hp0 : P14_1.contDensity ≠ 0 := by rw [P14_1_contDensity]; norm_num
    simp [hp0]
  have hboxneg : P14_1.boxNeg (r₁ : ℂ) = some (r₂ : ℂ) := by
    rw [P14_1.boxNeg_eq_inv_stripNeg, hnyq, P14_1.ergodicCylinderInv_eq_some_iff]
    refine ⟨hreg_of_lt r₂ (by linarith), ?_⟩
    simp [stripNeg, wrapStrip, hcyl_r₁, hcyl_r₂]
  have hexp_ne : starRingEnd ℂ (P14_1.T.deltaExp (fun _ ↦ (r₁ : ℂ)) (1 / 4) 0) ≠
      P14_1.T.deltaExp (fun _ ↦ (r₂ : ℂ)) (1 / 4) 0 := by
    rw [P14_1_deltaExp_quarter r₁, P14_1_deltaExp_quarter r₂, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, Complex.conj_ofReal]
    intro heq
    have hre := Complex.ofReal_injective heq
    have hq := Real.exp_injective hre
    linarith
  exact ⟨r₁, r₂, hr₂_lt, hr₁_gt, hr₁_lt, hpure₁, hpure₂, hboxneg, hexp_ne⟩

end Examples

end ErgodicPlane
