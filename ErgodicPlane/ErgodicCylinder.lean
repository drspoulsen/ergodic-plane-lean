/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import ErgodicPlane.Periodic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping

/-!
# The Ergodic Cylinder Transformation on `B^c`: Analyticity and Univalence

This file formalizes Definition 3.1, Theorem 3.2 (Noshiro–Warschawski), and Theorem 3.3
(analyticity and univalence of `ξ̄_{B^c}` on `B^c`) from John M. Davis, Billy J. Jackson,
and Dylan Poulsen, *Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale*
(EJDE 2026).

## Main definitions

* `ErgodicPlane.PeriodicTimeScale.ergodicCylinderOff` (`ξ̄_{B^c}`): the ergodic cylinder
  transformation on `B^c`, `(1 / L) ∫_0^L ξ_{μ(τ)}(z) Δτ` (Definition 3.1).

## Main results

* `ErgodicPlane.noshiro_warschawski` (**Theorem 3.2**): if `f` is holomorphic on an open convex
  domain `D ⊆ ℂ` and `∃ α : ℝ, ∀ z ∈ D, 0 < Re(exp(i α) * f'(z))`, then `f` is injective on `D`.
* `ErgodicPlane.PeriodicTimeScale.hasDerivAt_ergodicCylinderOff`:
  `ξ̄'_{B^c}(z) = (1 / L) ∫_0^L (1 + μ(τ) z)⁻¹ Δτ` on `B^c`.
* `ErgodicPlane.PeriodicTimeScale.analyticOnNhd_ergodicCylinderOff` (**Theorem 3.3, part 1**):
  `ξ̄_{B^c}` is complex-analytic on the open set `B^c`.
* `ErgodicPlane.PeriodicTimeScale.injOn_ergodicCylinderOff` (**Theorem 3.3, part 2**):
  `ξ̄_{B^c}` is univalent (injective) on `B^c`.
* `ErgodicPlane.PeriodicTimeScale.nhds_le_map_nhds_ergodicCylinderOff`: local open mapping
  property of `ξ̄_{B^c}` on `B^c` (used for the global univalence extension in Theorem 3.5).
-/

@[expose] public section

open Set Filter Topology Real Complex MeasureTheory TimeScale

namespace ErgodicPlane

/-! ### Measure-theoretic atom helper on `deltaMeasure` -/

/-- For any `t₀ ∈ T`, the `Δ`-measure of `{t₀}` is `ENNReal.ofReal (T.μ t₀)`. -/
theorem deltaMeasure_singleton (T : TimeScale) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    T.deltaMeasure {t₀} = ENNReal.ofReal (T.μ t₀) := by
  rw [TimeScale.deltaMeasure, FunLike.coe_add, Pi.add_apply,
    Measure.restrict_apply (measurableSet_singleton t₀),
    Measure.sum_apply _ (measurableSet_singleton t₀)]
  have hvol : volume ({t₀} ∩ (T : Set ℝ)) = 0 :=
    measure_mono_null inter_subset_left Real.volume_singleton
  rw [hvol, zero_add]
  by_cases hrs : T.IsRightScattered t₀
  · let u : T.rightScatteredSet := ⟨t₀, hrs⟩
    rw [tsum_eq_single u]
    · simp [u, Measure.dirac_apply' _ (measurableSet_singleton t₀)]
    · intro t htu
      have hne : (t : ℝ) ≠ t₀ := fun h ↦ htu (Subtype.ext h)
      simp [Measure.dirac_apply' _ (measurableSet_singleton t₀), hne]
  · have hzero : ∀ t : T.rightScatteredSet,
        (ENNReal.ofReal (T.μ t) • Measure.dirac (t : ℝ)) {t₀} = 0 := by
      intro t
      have hne : (t : ℝ) ≠ t₀ := fun h ↦ hrs (h ▸ t.2)
      simp [Measure.dirac_apply' _ (measurableSet_singleton t₀), hne]
    rw [tsum_congr hzero, tsum_zero]
    have hμ0 : T.μ t₀ = 0 := by
      refine le_antisymm ?_ (T.mu_nonneg t₀)
      by_contra hpos
      exact hrs ⟨ht₀, (T.mu_pos_iff t₀).mp (not_le.mp hpos)⟩
    rw [hμ0, ENNReal.ofReal_zero]

/-- If `f : ℝ → ℝ` is rd-continuous and nonnegative on `[0, L) ∩ T`, then for any
`t₀ ∈ [0, L) ∩ T`, `μ(t₀) * f(t₀) ≤ ∫_0^L f(τ) Δτ`. -/
theorem PeriodicTimeScale.le_deltaIntegral_of_nonneg (P : PeriodicTimeScale) {f : ℝ → ℝ}
    (hf : P.T.IsRdContinuous f) (hnn : ∀ t ∈ P.T, t ∈ Ico (0 : ℝ) P.L → 0 ≤ f t)
    {t₀ : ℝ} (ht₀T : t₀ ∈ P.T) (ht₀Ico : t₀ ∈ Ico (0 : ℝ) P.L) :
    P.T.μ t₀ * f t₀ ≤ P.T.deltaIntegral f 0 P.L := by
  rw [P.T.deltaIntegral_of_le f P.hL.le]
  have hmono : ∫ t in ({t₀} : Set ℝ), f t ∂P.T.deltaMeasure ≤
      ∫ t in Ico 0 P.L, f t ∂P.T.deltaMeasure := by
    refine setIntegral_mono_set (hf.integrableOn_Ico P.zero_mem P.L_mem) ?_
      (Eventually.of_forall (singleton_subset_iff.mpr ht₀Ico))
    filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t htT htIco
    exact hnn t htT htIco
  rw [MeasureTheory.integral_singleton, Measure.real_def,
    deltaMeasure_singleton P.T ht₀T, ENNReal.toReal_ofReal (P.T.mu_nonneg t₀), smul_eq_mul] at hmono
  exact hmono

/-- If `f : ℝ → ℝ` is rd-continuous and `c ≤ f(t)` on `[0, L) ∩ T`, then `c * L ≤ ∫_0^L f Δτ`. -/
theorem PeriodicTimeScale.mul_L_le_deltaIntegral (P : PeriodicTimeScale) {f : ℝ → ℝ}
    (hf : P.T.IsRdContinuous f) {c : ℝ} (hle : ∀ t ∈ P.T, t ∈ Ico (0 : ℝ) P.L → c ≤ f t) :
    c * P.L ≤ P.T.deltaIntegral f 0 P.L := by
  have hc_int : P.T.deltaIntegral (fun _ ↦ c) 0 P.L = c * P.L := by
    rw [P.T.deltaIntegral_const P.zero_mem P.L_mem, sub_zero, smul_eq_mul, mul_comm]
  rw [← hc_int, P.T.deltaIntegral_of_le _ P.hL.le, P.T.deltaIntegral_of_le _ P.hL.le]
  refine setIntegral_mono_ae_restrict ((isRdContinuous_const P.T c).integrableOn_Ico P.zero_mem
    P.L_mem) (hf.integrableOn_Ico P.zero_mem P.L_mem) ?_
  filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ico] with t htT htIco
  exact hle t htT htIco

/-! ### Theorem 3.2: Noshiro–Warschawski Univalence Theorem -/

/-- **Theorem 3.2 (Noshiro–Warschawski)**: Let `D ⊆ ℂ` be an open convex set and let
`f : ℂ → ℂ` be holomorphic on `D`. If there exists `α : ℝ` such that
`Re(exp(i * α) * f'(z)) > 0` for all `z ∈ D`, then `f` is univalent (injective) on `D`. -/
theorem noshiro_warschawski {D : Set ℂ} (hDopen : IsOpen D) (hDconv : Convex ℝ D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D)
    (hpos : ∃ α : ℝ, ∀ z ∈ D, 0 < (Complex.exp (Complex.I * (α : ℂ)) * deriv f z).re) :
    Set.InjOn f D := by
  obtain ⟨α, hα⟩ := hpos
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne
  set d : ℂ := z₂ - z₁
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := by
    intro t ht
    have hcomb : γ t = (1 - t) • z₁ + t • z₂ := by
      simp only [γ, d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hcomb]
    exact hDconv hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let g : ℝ → ℝ := fun t ↦ (Complex.exp (Complex.I * (α : ℂ)) * (f (γ t) / d)).re
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (Complex.exp (Complex.I * (α : ℂ)) * deriv f (γ t)).re t := by
    intro t ht
    have hγ_d : HasDerivAt γ d t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d) (1 * d) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d
      simpa [γ] using h1.const_add z₁
    have hf_d : HasDerivAt f (deriv f (γ t)) (γ t) :=
      ((hf (γ t) (hγ_mem t ht)).differentiableAt (hDopen.mem_nhds (hγ_mem t ht))).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (γ s)) (d * deriv f (γ t)) t := by
      have h := hf_d.scomp t hγ_d
      rw [smul_eq_mul] at h
      exact h
    have hdiv : HasDerivAt (fun s : ℝ ↦ f (γ s) / d) (deriv f (γ t)) t := by
      have h1 := hcomp.div_const d
      rwa [mul_comm d, mul_div_cancel_right₀ _ hd] at h1
    have hmul : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)) * (f (γ s) / d))
        (Complex.exp (Complex.I * (α : ℂ)) * deriv f (γ t)) t :=
      hdiv.const_mul _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_strict : StrictMonoOn g (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [(hg_deriv t ht').deriv]
    exact hα (γ t) (hγ_mem t ht')
  have hlt : g 0 < g 1 := hg_strict (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have heq : g 0 = g 1 := by
    simp only [g, γ, d, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
      add_sub_cancel, hfeq]
  exact hlt.ne heq

/-! ### Definition 3.1: Ergodic cylinder transformation on `B^c` -/

namespace PeriodicTimeScale

variable (P : PeriodicTimeScale)

/-- **Definition 3.1**: The ergodic cylinder transformation on `B^c`,
`ξ̄_{B^c}(z) = (1 / L) ∫_0^L ξ_{μ(τ)}(z) Δτ`. -/
noncomputable def ergodicCylinderOff (z : ℂ) : ℂ :=
  (P.L : ℂ)⁻¹ * P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) z) 0 P.L

/-- Real part of `ξ̄_{B^c}(z)` equals `γ_{B^c}(z)`. -/
theorem ergodicCylinderOff_re (z : ℂ) :
    (P.ergodicCylinderOff z).re = P.ergodicGrowthRateOff z := by
  have hcyl : P.T.IsRdContinuous (fun τ ↦ cylinder (P.T.μ τ) z) :=
    P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)
  unfold ergodicCylinderOff ergodicGrowthRateOff hilgerGrowthRate
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, re_deltaIntegral hcyl P.zero_mem P.L_mem]

/-- Imaginary part of `ξ̄_{B^c}(z)` equals `ω_{B^c}(z)`. -/
theorem ergodicCylinderOff_im (z : ℂ) :
    (P.ergodicCylinderOff z).im = P.ergodicFreqOff z := by
  have hcyl : P.T.IsRdContinuous (fun τ ↦ cylinder (P.T.μ τ) z) :=
    P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)
  unfold ergodicCylinderOff ergodicFreqOff hilgerFrequency
  rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, im_deltaIntegral hcyl P.zero_mem P.L_mem]

/-- **Equation (3.1)**: `ξ̄_{B^c}(z) = γ_{B^c}(z) + i * ω_{B^c}(z)`. -/
theorem ergodicCylinderOff_eq (z : ℂ) :
    P.ergodicCylinderOff z =
      (P.ergodicGrowthRateOff z : ℂ) + Complex.I * (P.ergodicFreqOff z : ℂ) := by
  apply Complex.ext
  · simp [P.ergodicCylinderOff_re z]
  · simp [P.ergodicCylinderOff_im z]

@[simp]
theorem ergodicCylinderOff_zero : P.ergodicCylinderOff 0 = 0 := by
  unfold ergodicCylinderOff
  have h0 : (fun τ ↦ cylinder (P.T.μ τ) 0) = fun _ ↦ (0 : ℂ) := by
    ext τ; simp [cylinder]
  rw [h0, P.T.deltaIntegral_const P.zero_mem P.L_mem, smul_zero, mul_zero]

/-- When `P` has no right-scattered points (`μ ≡ 0`), `ξ̄_{B^c}(z) = z`. -/
theorem ergodicCylinderOff_of_not_hasScattered (h : ¬P.HasScattered) (z : ℂ) :
    P.ergodicCylinderOff z = z := by
  unfold ergodicCylinderOff
  rw [P.T.deltaIntegral_of_le _ P.hL.le]
  have hcongr : ∫ τ in Ico 0 P.L, cylinder (P.T.μ τ) z ∂P.T.deltaMeasure =
      ∫ τ in Ico 0 P.L, z ∂P.T.deltaMeasure := by
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [P.T.ae_mem_deltaMeasure] with τ hτ _
    rw [P.mu_eq_zero_of_not_hasScattered h hτ, cylinder_zero]
  rw [hcongr, ← P.T.deltaIntegral_of_le (fun _ ↦ z) P.hL.le,
    P.T.deltaIntegral_const P.zero_mem P.L_mem, sub_zero, Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr P.hL.ne')]

/-- Conjugate symmetry of `ξ_h` when `1 + h * z ∈ Complex.slitPlane`. -/
theorem cylinder_conj {h : ℝ} {z : ℂ} (hs : 1 + (h : ℂ) * z ∈ Complex.slitPlane) :
    cylinder h (starRingEnd ℂ z) = starRingEnd ℂ (cylinder h z) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [cylinder_of_ne_zero hh, cylinder_of_ne_zero hh, map_div₀, Complex.conj_ofReal]
    have hconj : 1 + (h : ℂ) * starRingEnd ℂ z = starRingEnd ℂ (1 + (h : ℂ) * z) := by
      simp
    have hne : (1 + (h : ℂ) * z).arg ≠ Real.pi := by
      intro harg
      rw [Complex.mem_slitPlane_iff] at hs
      have hneg := Complex.arg_eq_pi_iff.mp harg
      rcases hs with hre | him
      · linarith [hneg.1]
      · exact him hneg.2
    rw [hconj, Complex.log_conj _ hne]

/-- Conjugate symmetry of `ξ̄_{B^c}` on `B^c`: `ξ̄_{B^c}(z̄) = conj(ξ̄_{B^c}(z))`. -/
theorem ergodicCylinderOff_conj {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    P.ergodicCylinderOff (starRingEnd ℂ z) = starRingEnd ℂ (P.ergodicCylinderOff z) := by
  have hcyl : P.T.IsRdContinuous (fun τ ↦ cylinder (P.T.μ τ) z) :=
    P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)
  unfold ergodicCylinderOff
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  rw [P.T.deltaIntegral_of_le _ P.hL.le, P.T.deltaIntegral_of_le _ P.hL.le]
  have hcongr : ∫ τ in Ico 0 P.L, cylinder (P.T.μ τ) (starRingEnd ℂ z) ∂P.T.deltaMeasure =
      ∫ τ in Ico 0 P.L, starRingEnd ℂ (cylinder (P.T.μ τ) z) ∂P.T.deltaMeasure := by
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [P.T.ae_mem_deltaMeasure] with τ hτ _
    exact cylinder_conj (P.one_add_mu_mul_mem_slitPlane hz hτ)
  rw [hcongr]
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (hcyl.integrableOn_Ico P.zero_mem P.L_mem)

theorem ergodicGrowthRateOff_conj {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    P.ergodicGrowthRateOff (starRingEnd ℂ z) = P.ergodicGrowthRateOff z := by
  rw [← P.ergodicCylinderOff_re, P.ergodicCylinderOff_conj hz, Complex.conj_re,
    P.ergodicCylinderOff_re]

theorem ergodicFreqOff_conj {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    P.ergodicFreqOff (starRingEnd ℂ z) = -P.ergodicFreqOff z := by
  rw [← P.ergodicCylinderOff_im, P.ergodicCylinderOff_conj hz, Complex.conj_im,
    P.ergodicCylinderOff_im]

/-! ### Theorem 3.3, Part 1: Differentiation under the `Δ`-integral and Analyticity -/

/-- Derivative of `z ↦ ξ_h(z)` is `(1 + h * z)⁻¹` whenever `h ≥ 0` and `1 + h * z ∈ slitPlane`. -/
theorem hasDerivAt_cylinder_of_mem_slitPlane {h : ℝ} {z : ℂ}
    (hs : 1 + (h : ℂ) * z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ cylinder h w) (1 + (h : ℂ) * z)⁻¹ z := by
  by_cases hh : h = 0
  · subst hh
    have hfun : (fun w : ℂ ↦ cylinder 0 w) = id := funext fun _ ↦ cylinder_zero _
    rw [hfun, Complex.ofReal_zero, zero_mul, add_zero, inv_one]
    exact hasDerivAt_id z
  · have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (h : ℂ) * w) (h : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (h : ℂ)).const_add (1 : ℂ)
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + (h : ℂ) * w))
        ((h : ℂ) / (1 + (h : ℂ) * z)) z :=
      hlin.clog hs
    have hdiv := hlog.div_const (h : ℂ)
    have hval : (h : ℂ) / (1 + (h : ℂ) * z) / (h : ℂ) = (1 + (h : ℂ) * z)⁻¹ := by
      rw [div_div, mul_comm (1 + (h : ℂ) * z), ← div_div, div_self hhC, one_div]
    rw [hval] at hdiv
    simpa only [cylinder_of_ne_zero hh] using hdiv

/-- Local uniform lower bound on `‖1 + μ(t) * z‖` around any `z₀ ∈ B^c`. -/
theorem exists_ball_norm_one_add_mu_ge {z₀ : ℂ} (hz₀ : z₀ ∈ P.branchCutCompl) :
    ∃ δ > 0, ∃ c > 0, ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ P.T,
      1 + (P.T.μ t : ℂ) * z ∈ Complex.slitPlane ∧ c ≤ ‖1 + (P.T.μ t : ℂ) * z‖ := by
  by_cases him : z₀.im ≠ 0
  · let δ : ℝ := |z₀.im| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr him)
    let M : ℝ := ‖z₀‖ + δ + 1
    have hM : 0 < M := by positivity
    let c : ℝ := min (1 / 2) (δ / (2 * M))
    have hc : 0 < c := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ, c, hc, fun z hz t _ ↦ ?_⟩
    have hdist : ‖z - z₀‖ < δ := dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz
    have hzim_abs : δ < |z.im| := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have h2 : |z₀.im| - |z.im| ≤ |z.im - z₀.im| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub z₀.im z.im
      dsimp only [δ] at hdist ⊢
      linarith
    have hzim_ne : z.im ≠ 0 := abs_pos.mp (hδ.trans hzim_abs)
    have hznorm : ‖z‖ < M := by
      have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      dsimp only [M]
      linarith
    rcases eq_or_lt_of_le (P.T.mu_nonneg t) with hμ0 | hμpos
    · rw [← hμ0]
      refine ⟨by simp [Complex.mem_slitPlane_iff], ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero, norm_one]
      exact (min_le_left _ _).trans (by norm_num)
    · refine ⟨?_, ?_⟩
      · rw [Complex.mem_slitPlane_iff]
        right
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_add]
        exact mul_ne_zero hμpos.ne' hzim_ne
      · by_cases hsmall : P.T.μ t * ‖z‖ ≤ 1 / 2
        · have htri : 1 - P.T.μ t * ‖z‖ ≤ ‖1 + (P.T.μ t : ℂ) * z‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-((P.T.μ t : ℂ) * z))
            rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hμpos] at h1
            exact h1
          exact (min_le_left _ _).trans (by linarith)
        · push Not at hsmall
          have hμ_gt : (2 * M)⁻¹ < P.T.μ t := by
            have h1 : 1 / 2 < P.T.μ t * M := hsmall.trans (mul_lt_mul_of_pos_left hznorm hμpos)
            rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
            linarith
          have him_bound : δ / (2 * M) ≤ |(1 + (P.T.μ t : ℂ) * z).im| := by
            have heq : |(1 + (P.T.μ t : ℂ) * z).im| = P.T.μ t * |z.im| := by
              simp [abs_mul, abs_of_pos hμpos]
            rw [heq, div_eq_mul_inv, mul_comm δ]
            exact (mul_lt_mul'' hμ_gt hzim_abs (by positivity) hδ.le).le
          exact (min_le_right _ _).trans (him_bound.trans (Complex.abs_im_le_norm _))
  · push Not at him
    by_cases hsc : P.HasScattered
    · have hmax_pos : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
      have hz_gt : -(P.muMax)⁻¹ < z₀.re := by
        by_contra hle
        exact hz₀ (by simp [branchCut, hmax_pos, him, not_lt.mp hle])
      have hpos_val : 0 < 1 + P.muMax * z₀.re := by
        have h1 := mul_lt_mul_of_pos_left hz_gt hmax_pos
        rw [mul_neg, mul_inv_cancel₀ hmax_pos.ne'] at h1
        linarith
      let δ : ℝ := (1 + P.muMax * z₀.re) / (2 * P.muMax)
      have hδ : 0 < δ := by positivity
      let c : ℝ := min 1 ((1 + P.muMax * z₀.re) / 2)
      have hc : 0 < c := lt_min one_pos (half_pos hpos_val)
      refine ⟨δ, hδ, c, hc, fun z hz t htT ↦ ?_⟩
      have hdist : ‖z - z₀‖ < δ := dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz
      have hre_sub : z₀.re - δ < z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdist)).1]
      have hre_ge : c ≤ (1 + (P.T.μ t : ℂ) * z).re := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        by_cases hsign : 0 ≤ z.re
        · exact (min_le_left _ _).trans (by nlinarith [P.T.mu_nonneg t])
        · push Not at hsign
          have h1 : P.muMax * z.re ≤ P.T.μ t * z.re :=
            mul_le_mul_of_nonpos_right (P.mu_le_muMax htT) hsign.le
          have h2 : P.muMax * (z₀.re - δ) ≤ P.muMax * z.re :=
            mul_le_mul_of_nonneg_left hre_sub.le hmax_pos.le
          have h3 : 1 + P.muMax * (z₀.re - δ) = (1 + P.muMax * z₀.re) / 2 := by
            dsimp only [δ]
            field_simp [hmax_pos.ne']
            ring
          exact (min_le_right _ _).trans (by linarith)
      have hre_pos : 0 < (1 + (P.T.μ t : ℂ) * z).re := lt_of_lt_of_le hc hre_ge
      refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos), ?_⟩
      exact hre_ge.trans (Complex.re_le_norm _)
    · refine ⟨1, one_pos, 1, one_pos, fun z _ t htT ↦ ?_⟩
      rw [P.mu_eq_zero_of_not_hasScattered hsc htT]
      simp [Complex.mem_slitPlane_iff]

/-- Helper: `τ ↦ (1 + μ(τ) * z)⁻¹` is rd-continuous on `P.T` for every `z ∈ B^c`. -/
theorem isRdContinuous_inv_one_add_mu_mul {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    P.T.IsRdContinuous (fun τ ↦ (1 + (P.T.μ τ : ℂ) * z)⁻¹) := by
  let clamp : ℝ → ℝ := fun h ↦ max 0 (min P.muMax h)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hne : ∀ h : ℝ, 1 + (clamp h : ℂ) * z ≠ 0 := by
    intro h
    have h0 : 0 ≤ clamp h := le_max_left _ _
    have hle : clamp h ≤ P.muMax := max_le P.muMax_nonneg (min_le_left _ _)
    by_cases him : z.im ≠ 0
    · rcases eq_or_lt_of_le h0 with h0' | hpos
      · simp [← h0']
      · intro hzero
        have := congrArg Complex.im hzero
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at this
        exact mul_ne_zero hpos.ne' him this
    · push Not at him
      rcases eq_or_lt_of_le h0 with h0' | hpos
      · simp [← h0']
      · have hmax_pos : 0 < P.muMax := lt_of_lt_of_le hpos hle
        have hz_gt : -(P.muMax)⁻¹ < z.re := by
          by_contra hle'
          exact hz (by simp [branchCut, hmax_pos, him, not_lt.mp hle'])
        have hre_pos : 0 < (1 + (clamp h : ℂ) * z).re := by
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have h1 : -(clamp h)⁻¹ < z.re :=
            lt_of_le_of_lt (neg_le_neg ((inv_le_inv₀ hmax_pos hpos).mpr hle)) hz_gt
          have h2 := mul_lt_mul_of_pos_left h1 hpos
          rw [mul_neg, mul_inv_cancel₀ hpos.ne'] at h2
          linarith
        intro hzero
        rw [hzero, Complex.zero_re] at hre_pos
        exact lt_irrefl 0 hre_pos
  have hg_cont : Continuous (fun h : ℝ ↦ (1 + (clamp h : ℂ) * z)⁻¹) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp hclamp_cont).mul continuous_const)).inv₀
      hne
  have hrd := P.T.isRdContinuous_mu.comp_continuous hg_cont
  have hagree : ∀ τ ∈ P.T, (1 + (clamp (P.T.μ τ) : ℂ) * z)⁻¹ = (1 + (P.T.μ τ : ℂ) * z)⁻¹ := by
    intro τ hτ
    have hcl : clamp (P.T.μ τ) = P.T.μ τ := by
      dsimp only [clamp]
      rw [min_eq_right (P.mu_le_muMax hτ), max_eq_right (P.T.mu_nonneg τ)]
    rw [hcl]
  refine ⟨fun t ht hσ ↦ ?_, fun t hld ↦ ?_⟩
  · have hc := hrd.1 t ht hσ
    exact hc.congr (fun s hs ↦ (hagree s hs).symm) (hagree t ht).symm
  · obtain ⟨L, hL⟩ := hrd.2 t hld
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Filter.univ_mem), self_mem_nhdsWithin] with s _ hs
    exact hagree s hs.1

/-- **Theorem 3.3 (Derivative formula)**: For every `z ∈ B^c`, `ξ̄_{B^c}` is complex-differentiable
at `z` with derivative `(1 / L) ∫_0^L (1 + μ(τ) * z)⁻¹ Δτ`. -/
theorem hasDerivAt_ergodicCylinderOff {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    HasDerivAt P.ergodicCylinderOff
      ((P.L : ℂ)⁻¹ * P.T.deltaIntegral (fun τ ↦ (1 + (P.T.μ τ : ℂ) * z)⁻¹) 0 P.L) z := by
  obtain ⟨δ, hδ, c, hc, hball⟩ := P.exists_ball_norm_one_add_mu_ge hz
  let μ : Measure ℝ := P.T.deltaMeasure.restrict (Ico 0 P.L)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, P.T.deltaMeasure_Ico P.zero_mem P.L_mem, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w τ ↦ cylinder (P.T.μ τ) w)
    (F' := fun w τ ↦ (1 + (P.T.μ τ : ℂ) * w)⁻¹)
    (s := Metric.ball z δ) (x₀ := z) (bound := fun _ ↦ c⁻¹)
    (Metric.ball_mem_nhds z hδ)
    (Eventually.of_forall fun w ↦
      ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T w)).integrableOn_Ico
        P.zero_mem P.L_mem).aestronglyMeasurable)
    ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).integrableOn_Ico
      P.zero_mem P.L_mem)
    ((P.isRdContinuous_inv_one_add_mu_mul hz).integrableOn_Ico
      P.zero_mem P.L_mem).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ w hw
      rw [norm_inv]
      exact inv_anti₀ hc (hball w hw τ hτ).2)
    (integrable_const c⁻¹)
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ w hw
      exact hasDerivAt_cylinder_of_mem_slitPlane (hball w hw τ hτ).1)
  have hderiv_int : HasDerivAt (fun w ↦ P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) w) 0 P.L)
      (P.T.deltaIntegral (fun τ ↦ (1 + (P.T.μ τ : ℂ) * z)⁻¹) 0 P.L) z := by
    have hfun : (fun w ↦ P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) w) 0 P.L) =
        fun w ↦ ∫ τ, cylinder (P.T.μ τ) w ∂μ :=
      funext fun w ↦ P.T.deltaIntegral_of_le _ P.hL.le
    have hval : P.T.deltaIntegral (fun τ ↦ (1 + (P.T.μ τ : ℂ) * z)⁻¹) 0 P.L =
        ∫ τ, (1 + (P.T.μ τ : ℂ) * z)⁻¹ ∂μ :=
      P.T.deltaIntegral_of_le _ P.hL.le
    rw [hfun, hval]
    exact hkey.2
  exact hderiv_int.const_mul (P.L : ℂ)⁻¹

theorem differentiableOn_ergodicCylinderOff :
    DifferentiableOn ℂ P.ergodicCylinderOff P.branchCutCompl :=
  fun _ hz ↦ (P.hasDerivAt_ergodicCylinderOff hz).differentiableAt.differentiableWithinAt

/-- **Theorem 3.3 (Analyticity)**: `ξ̄_{B^c}` is complex-analytic on `B^c`. -/
theorem analyticOnNhd_ergodicCylinderOff :
    AnalyticOnNhd ℂ P.ergodicCylinderOff P.branchCutCompl :=
  P.differentiableOn_ergodicCylinderOff.analyticOnNhd P.isOpen_branchCutCompl

/-! ### Theorem 3.3, Part 2: Sign of `ω_{B^c}`, Sign of `Im(ξ̄'_{B^c})`, and Univalence -/

/-- `ω_{B^c}(z) > 0` whenever `Im(z) > 0`. -/
theorem ergodicFreqOff_pos_of_im_pos {z : ℂ} (him : 0 < z.im) : 0 < P.ergodicFreqOff z := by
  have hz : z ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with h
    · exact him.ne' hB.1
    · exact hB
  unfold ergodicFreqOff
  refine mul_pos (inv_pos.mpr P.hL) ?_
  have hfreq_rd : P.T.IsRdContinuous (fun τ ↦ hilgerFrequency (P.T.μ τ) z) :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous Complex.continuous_im
  have hfreq_pos : ∀ τ ∈ P.T, 0 < hilgerFrequency (P.T.μ τ) z := by
    intro τ _
    rcases eq_or_lt_of_le (P.T.mu_nonneg τ) with hμ0 | hμpos
    · rw [← hμ0, hilgerFrequency_zero]
      exact him
    · rw [hilgerFrequency_of_ne_zero hμpos.ne']
      refine div_pos ?_ hμpos
      have him_pos : 0 < (1 + (P.T.μ τ : ℂ) * z).im := by simp [mul_pos hμpos him]
      exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) fun h0 ↦
        him_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  by_cases hsc : P.HasScattered
  · obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
    have hmax_pos : 0 < P.T.μ t₀ := ht₀mu.symm ▸ P.muMax_pos_iff.mpr hsc
    exact lt_of_lt_of_le (mul_pos hmax_pos (hfreq_pos t₀ ht₀T))
      (P.le_deltaIntegral_of_nonneg hfreq_rd (fun τ hτ _ ↦ (hfreq_pos τ hτ).le) ht₀T ht₀Ico)
  · have hconst : P.T.deltaIntegral (fun τ ↦ hilgerFrequency (P.T.μ τ) z) 0 P.L = z.im * P.L := by
      have hcongr : P.T.deltaIntegral (fun τ ↦ hilgerFrequency (P.T.μ τ) z) 0 P.L =
          P.T.deltaIntegral (fun _ ↦ z.im) 0 P.L := by
        rw [P.T.deltaIntegral_of_le _ P.hL.le, P.T.deltaIntegral_of_le _ P.hL.le]
        refine setIntegral_congr_ae measurableSet_Ico ?_
        filter_upwards [P.T.ae_mem_deltaMeasure] with τ hτ _
        rw [P.mu_eq_zero_of_not_hasScattered hsc hτ, hilgerFrequency_zero]
      rw [hcongr, P.T.deltaIntegral_const P.zero_mem P.L_mem, sub_zero, smul_eq_mul, mul_comm]
    rw [hconst]
    exact mul_pos him P.hL

/-- `ω_{B^c}(z) < 0` whenever `Im(z) < 0`. -/
theorem ergodicFreqOff_neg_of_im_neg {z : ℂ} (him : z.im < 0) : P.ergodicFreqOff z < 0 := by
  have hz : z ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with h
    · exact him.ne hB.1
    · exact hB
  have hconj_pos : 0 < (starRingEnd ℂ z).im := by simp [him]
  have hpos := P.ergodicFreqOff_pos_of_im_pos hconj_pos
  rw [P.ergodicFreqOff_conj hz] at hpos
  linarith

/-- `ω_{B^c}(z) = 0` for real `z ∈ B^c`. -/
theorem ergodicFreqOff_eq_zero_of_im_eq_zero {z : ℂ} (hz : z ∈ P.branchCutCompl) (him : z.im = 0) :
    P.ergodicFreqOff z = 0 := by
  have hconj : starRingEnd ℂ z = z := Complex.ext (by simp) (by simp [him])
  have h := P.ergodicFreqOff_conj hz
  rw [hconj] at h
  linarith

/-- On a periodic time scale with right-scattered points, `Im(ξ̄'_{B^c}(z)) < 0` on the open
upper half-plane `{z | Im(z) > 0}`. -/
theorem im_deriv_ergodicCylinderOff_neg (hsc : P.HasScattered) {z : ℂ} (him : 0 < z.im) :
    (deriv P.ergodicCylinderOff z).im < 0 := by
  have hz : z ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with h
    · exact him.ne' hB.1
    · exact hB
  rw [(P.hasDerivAt_ergodicCylinderOff hz).deriv, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    im_deltaIntegral (P.isRdContinuous_inv_one_add_mu_mul hz) P.zero_mem P.L_mem]
  have hinv_im : ∀ τ : ℝ, ((1 + (P.T.μ τ : ℂ) * z)⁻¹).im =
      -(P.T.μ τ * z.im / Complex.normSq (1 + (P.T.μ τ : ℂ) * z)) := by
    intro τ
    rw [Complex.inv_im]
    simp [neg_div]
  have hpos_int : 0 < P.T.deltaIntegral
      (fun τ ↦ P.T.μ τ * z.im / Complex.normSq (1 + (P.T.μ τ : ℂ) * z)) 0 P.L := by
    have hrd : P.T.IsRdContinuous
        (fun τ ↦ P.T.μ τ * z.im / Complex.normSq (1 + (P.T.μ τ : ℂ) * z)) := by
      have h1 := (P.isRdContinuous_inv_one_add_mu_mul hz).comp_continuous
        (Complex.continuous_im.neg)
      convert h1 using 1
      ext τ
      simp [Pi.neg_apply, hinv_im τ]
    obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
    have hμ₀ : 0 < P.T.μ t₀ := ht₀mu.symm ▸ P.muMax_pos_iff.mpr hsc
    have hns_pos : 0 < Complex.normSq (1 + (P.T.μ t₀ : ℂ) * z) :=
      Complex.normSq_pos.mpr (P.branchCutCompl_subset_regressivePlane hz t₀ ht₀T)
    refine lt_of_lt_of_le (mul_pos hμ₀ (div_pos (mul_pos hμ₀ him) hns_pos)) ?_
    refine P.le_deltaIntegral_of_nonneg hrd ?_ ht₀T ht₀Ico
    intro τ hτ _
    exact div_nonneg (mul_nonneg (P.T.mu_nonneg τ) him.le) (Complex.normSq_nonneg _)
  have hneg : P.T.deltaIntegral (fun τ ↦ ((1 + (P.T.μ τ : ℂ) * z)⁻¹).im) 0 P.L =
      -P.T.deltaIntegral
        (fun τ ↦ P.T.μ τ * z.im / Complex.normSq (1 + (P.T.μ τ : ℂ) * z)) 0 P.L := by
    simp_rw [hinv_im]
    rw [P.T.deltaIntegral_of_le _ P.hL.le, P.T.deltaIntegral_of_le _ P.hL.le, integral_neg]
  rw [hneg]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr P.hL) (neg_lt_zero.mpr hpos_int)

/-- On a periodic time scale with right-scattered points, `Im(ξ̄'_{B^c}(z)) > 0` on the open
lower half-plane `{z | Im(z) < 0}`. -/
theorem im_deriv_ergodicCylinderOff_pos (hsc : P.HasScattered) {z : ℂ} (him : z.im < 0) :
    0 < (deriv P.ergodicCylinderOff z).im := by
  have hz : z ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with h
    · exact him.ne hB.1
    · exact hB
  rw [(P.hasDerivAt_ergodicCylinderOff hz).deriv, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    im_deltaIntegral (P.isRdContinuous_inv_one_add_mu_mul hz) P.zero_mem P.L_mem]
  have hinv_im : ∀ τ : ℝ, ((1 + (P.T.μ τ : ℂ) * z)⁻¹).im =
      P.T.μ τ * (-z.im) / Complex.normSq (1 + (P.T.μ τ : ℂ) * z) := by
    intro τ
    rw [Complex.inv_im]
    simp [mul_neg, neg_div]
  have hrd : P.T.IsRdContinuous (fun τ ↦ ((1 + (P.T.μ τ : ℂ) * z)⁻¹).im) :=
    (P.isRdContinuous_inv_one_add_mu_mul hz).comp_continuous Complex.continuous_im
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
  have hμ₀ : 0 < P.T.μ t₀ := ht₀mu.symm ▸ P.muMax_pos_iff.mpr hsc
  have hns_pos : 0 < Complex.normSq (1 + (P.T.μ t₀ : ℂ) * z) :=
    Complex.normSq_pos.mpr (P.branchCutCompl_subset_regressivePlane hz t₀ ht₀T)
  refine mul_pos (inv_pos.mpr P.hL) ?_
  refine lt_of_lt_of_le ?_ (P.le_deltaIntegral_of_nonneg hrd ?_ ht₀T ht₀Ico)
  · rw [hinv_im]
    exact mul_pos hμ₀ (div_pos (mul_pos hμ₀ (neg_pos.mpr him)) hns_pos)
  · intro τ _ _
    rw [hinv_im]
    exact div_nonneg (mul_nonneg (P.T.mu_nonneg τ) (neg_pos.mpr him).le) (Complex.normSq_nonneg _)

/-- On the real ray `ℝ ∩ B^c`, `x ↦ γ_{B^c}(x)` is strictly increasing. -/
theorem strictMonoOn_ergodicGrowthRateOff_real :
    StrictMonoOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ))
      {x : ℝ | (x : ℂ) ∈ P.branchCutCompl} := by
  let S : Set ℝ := {x : ℝ | (x : ℂ) ∈ P.branchCutCompl}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change (((a * x + b * y : ℝ) : ℂ) ∈ P.branchCutCompl)
    intro hB
    unfold branchCut at hB
    split_ifs at hB with hmax
    · have hxgt : -(P.muMax)⁻¹ < x := by
        by_contra hle
        exact hx (by simp [branchCut, hmax, not_lt.mp hle])
      have hygt : -(P.muMax)⁻¹ < y := by
        by_contra hle
        exact hy (by simp [branchCut, hmax, not_lt.mp hle])
      have hre : a * x + b * y ≤ -(P.muMax)⁻¹ := by simpa using hB.2
      have hcomb : -(P.muMax)⁻¹ < a * x + b * y := by
        calc -(P.muMax)⁻¹ = a * (-(P.muMax)⁻¹) + b * (-(P.muMax)⁻¹) := by
              rw [← add_mul, hab, one_mul]
          _ < a * x + b * y := by
              rcases eq_or_lt_of_le ha with rfl | ha'
              · have hb1 : b = 1 := by linarith
                subst hb1; linarith
              · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxgt ha')
                  (mul_le_mul_of_nonneg_left hygt.le hb)
      linarith
    · exact hB
  have hderiv : ∀ x ∈ S, HasDerivAt (fun t : ℝ ↦ P.ergodicGrowthRateOff (t : ℂ))
      (P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) 0 P.L) x := by
    intro x hx
    have h1 := (P.hasDerivAt_ergodicCylinderOff hx).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ ↦ (P.ergodicCylinderOff (t : ℂ)).re)
        ((P.L : ℂ)⁻¹ *
          P.T.deltaIntegral (fun τ ↦ (1 + (P.T.μ τ : ℂ) * (x : ℂ))⁻¹) 0 P.L).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    have hfun : (fun t : ℝ ↦ (P.ergodicCylinderOff (t : ℂ)).re) =
        fun t : ℝ ↦ P.ergodicGrowthRateOff (t : ℂ) := by
      ext t; exact P.ergodicCylinderOff_re (t : ℂ)
    rw [hfun] at h2
    have hval :
        ((P.L : ℂ)⁻¹ *
          P.T.deltaIntegral (fun τ ↦ (1 + (P.T.μ τ : ℂ) * (x : ℂ))⁻¹) 0 P.L).re =
        P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) 0 P.L := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul,
        re_deltaIntegral (P.isRdContinuous_inv_one_add_mu_mul hx) P.zero_mem P.L_mem]
      congr 1
      have hpt : (fun τ ↦ ((1 + (P.T.μ τ : ℂ) * (x : ℂ))⁻¹).re) =
          fun τ ↦ (1 + P.T.μ τ * x)⁻¹ := by
        ext τ
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hpt]
    rwa [hval] at h2
  refine strictMonoOn_of_deriv_pos hS_conv
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hxS : x ∈ S := interior_subset hx
  rw [(hderiv x hxS).deriv]
  refine mul_pos (inv_pos.mpr P.hL) ?_
  -- Lower bound `(1 + μ(τ) * x)⁻¹ ≥ (1 + μ_max * max 0 x)⁻¹ > 0` for all `τ ∈ P.T`.
  let c : ℝ := (1 + P.muMax * max 0 x)⁻¹
  have hc : 0 < c := by
    refine inv_pos.mpr ?_
    have : 0 ≤ P.muMax * max 0 x := mul_nonneg P.muMax_nonneg (le_max_left 0 x)
    linarith
  have hrd : P.T.IsRdContinuous (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) := by
    have h1 := (P.isRdContinuous_inv_one_add_mu_mul hxS).comp_continuous Complex.continuous_re
    convert h1 using 1
    ext τ
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hle : ∀ τ ∈ P.T, τ ∈ Ico (0 : ℝ) P.L → c ≤ (1 + P.T.μ τ * x)⁻¹ := by
    intro τ hτ _
    have hpos : 0 < 1 + P.T.μ τ * x := by
      have hs := P.one_add_mu_mul_mem_slitPlane hxS hτ
      rw [Complex.mem_slitPlane_iff] at hs
      rcases hs with hre | him
      · simpa using hre
      · exfalso; exact him (by simp)
    refine inv_anti₀ hpos ?_
    have h1 : P.T.μ τ * x ≤ P.muMax * max 0 x := by
      calc P.T.μ τ * x ≤ P.T.μ τ * max 0 x :=
            mul_le_mul_of_nonneg_left (le_max_right 0 x) (P.T.mu_nonneg τ)
        _ ≤ P.muMax * max 0 x :=
            mul_le_mul_of_nonneg_right (P.mu_le_muMax hτ) (le_max_left 0 x)
    linarith
  exact lt_of_lt_of_le (mul_pos hc P.hL) (P.mul_L_le_deltaIntegral hrd hle)

/-- **Theorem 3.3 (Univalence)**: `ξ̄_{B^c}` is injective (univalent) on `B^c`. -/
theorem injOn_ergodicCylinderOff : Set.InjOn P.ergodicCylinderOff P.branchCutCompl := by
  by_cases hsc : P.HasScattered
  · -- Injectivity on open upper half-plane via Noshiro–Warschawski (`α = π/2`).
    let Hpos : Set ℂ := {z : ℂ | 0 < z.im}
    have hHpos_open : IsOpen Hpos := isOpen_lt continuous_const Complex.continuous_im
    have hHpos_conv : Convex ℝ Hpos := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).im
      have hx' : 0 < x.im := hx
      have hy' : 0 < y.im := hy
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
    have hHpos_sub : Hpos ⊆ P.branchCutCompl := by
      intro z hz hB
      unfold branchCut at hB
      split_ifs at hB with h
      · exact hz.ne' hB.1
      · exact hB
    have hinj_pos : Set.InjOn P.ergodicCylinderOff Hpos := by
      refine noshiro_warschawski hHpos_open hHpos_conv
        (P.differentiableOn_ergodicCylinderOff.mono hHpos_sub) ⟨Real.pi / 2, fun z hz ↦ ?_⟩
      have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp
      rw [hexp]
      simpa [Complex.I_mul] using neg_pos.mpr (P.im_deriv_ergodicCylinderOff_neg hsc hz)
    -- Injectivity on open lower half-plane via Noshiro–Warschawski (`α = -π/2`).
    let Hneg : Set ℂ := {z : ℂ | z.im < 0}
    have hHneg_open : IsOpen Hneg := isOpen_lt Complex.continuous_im continuous_const
    have hHneg_conv : Convex ℝ Hneg := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).im < 0
      have hx' : x.im < 0 := hx
      have hy' : y.im < 0 := hy
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hx')
          (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)
    have hHneg_sub : Hneg ⊆ P.branchCutCompl := by
      intro z hz hB
      unfold branchCut at hB
      split_ifs at hB with h
      · exact hz.ne hB.1
      · exact hB
    have hinj_neg : Set.InjOn P.ergodicCylinderOff Hneg := by
      refine noshiro_warschawski hHneg_open hHneg_conv
        (P.differentiableOn_ergodicCylinderOff.mono hHneg_sub) ⟨-(Real.pi / 2), fun z hz ↦ ?_⟩
      have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp
      rw [hexp, neg_mul, Complex.neg_re]
      simpa [Complex.I_mul] using P.im_deriv_ergodicCylinderOff_pos hsc hz
    -- Glue upper half-plane, lower half-plane, and real ray via sign of `ω_{B^c}`.
    intro z₁ hz₁ z₂ hz₂ hfeq
    have him_eq : P.ergodicFreqOff z₁ = P.ergodicFreqOff z₂ := by
      rw [← P.ergodicCylinderOff_im, ← P.ergodicCylinderOff_im, hfeq]
    rcases lt_trichotomy z₁.im 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy z₂.im 0 with h2 | h2 | h2
    · exact hinj_neg h1 h2 hfeq
    · exfalso
      have hlt := P.ergodicFreqOff_neg_of_im_neg h1
      rw [him_eq, P.ergodicFreqOff_eq_zero_of_im_eq_zero hz₂ h2] at hlt
      exact lt_irrefl 0 hlt
    · exfalso
      have hlt := P.ergodicFreqOff_neg_of_im_neg h1
      have hgt := P.ergodicFreqOff_pos_of_im_pos h2
      linarith
    · exfalso
      have hlt := P.ergodicFreqOff_neg_of_im_neg h2
      rw [← him_eq, P.ergodicFreqOff_eq_zero_of_im_eq_zero hz₁ h1] at hlt
      exact lt_irrefl 0 hlt
    · have hz₁R : (z₁.re : ℂ) = z₁ := Complex.ext (by simp) (by simp [h1])
      have hz₂R : (z₂.re : ℂ) = z₂ := Complex.ext (by simp) (by simp [h2])
      have hre_eq : P.ergodicGrowthRateOff (z₁.re : ℂ) = P.ergodicGrowthRateOff (z₂.re : ℂ) := by
        rw [hz₁R, hz₂R, ← P.ergodicCylinderOff_re, ← P.ergodicCylinderOff_re, hfeq]
      have hx_eq : z₁.re = z₂.re :=
        P.strictMonoOn_ergodicGrowthRateOff_real.injOn (hz₁R.symm ▸ hz₁) (hz₂R.symm ▸ hz₂) hre_eq
      exact Complex.ext hx_eq (h1.trans h2.symm)
    · exfalso
      have hgt := P.ergodicFreqOff_pos_of_im_pos h2
      rw [← him_eq, P.ergodicFreqOff_eq_zero_of_im_eq_zero hz₁ h1] at hgt
      exact lt_irrefl 0 hgt
    · exfalso
      have hgt := P.ergodicFreqOff_pos_of_im_pos h1
      have hlt := P.ergodicFreqOff_neg_of_im_neg h2
      linarith
    · exfalso
      have hgt := P.ergodicFreqOff_pos_of_im_pos h1
      rw [him_eq, P.ergodicFreqOff_eq_zero_of_im_eq_zero hz₂ h2] at hgt
      exact lt_irrefl 0 hgt
    · exact hinj_pos h1 h2 hfeq
  · intro z₁ _ z₂ _ hfeq
    rwa [P.ergodicCylinderOff_of_not_hasScattered hsc,
      P.ergodicCylinderOff_of_not_hasScattered hsc] at hfeq

/-- Open mapping corollary on `B^c`: for every `z ∈ B^c`, `ξ̄_{B^c}` maps neighborhoods of `z`
to neighborhoods of `ξ̄_{B^c}(z)`. -/
theorem nhds_le_map_nhds_ergodicCylinderOff {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    𝓝 (P.ergodicCylinderOff z) ≤ Filter.map P.ergodicCylinderOff (𝓝 z) := by
  refine (P.analyticOnNhd_ergodicCylinderOff z hz).eventually_constant_or_nhds_le_map_nhds
    |>.resolve_left ?_
  intro hconst
  have hmem : {w : ℂ | P.ergodicCylinderOff w = P.ergodicCylinderOff z} ∩ P.branchCutCompl ∈ 𝓝 z :=
    Filter.inter_mem hconst (P.isOpen_branchCutCompl.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let w : ℂ := z + ((r / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [w, abs_of_pos hr, half_lt_self hr]
  have hw := hball hw_ball
  have hweq : w = z := P.injOn_ergodicCylinderOff hw.2 hz hw.1
  have hzero : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [w] using congrArg (· - z) hweq
  exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp hzero)

end PeriodicTimeScale

end ErgodicPlane
