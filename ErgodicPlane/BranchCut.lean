/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import ErgodicPlane.ErgodicCylinder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Branch-Cut Extension, Global Univalence, Stability Boundary, and Nyquist Bounds

This file formalizes Lemma 3.4, Theorem 3.5, Definition 3.6, Theorem 3.7, Definition 3.8, and
Propositions 3.9, 3.10, and 3.14 from John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale* (EJDE 2026).

## Main definitions

* `ErgodicPlane.PeriodicTimeScale.rsIco`: the right-scattered points in `[0, L) ∩ T`.
* `ErgodicPlane.PeriodicTimeScale.contDensity` (`p₀`): the continuous-part density
  `vol([0, L) ∩ T) / L`.
* `ErgodicPlane.PeriodicTimeScale.distinctGraininesses` (`M`): the set of distinct positive
  graininess values of `T`, with strictly decreasing enumeration `graininessAt`.
* `ErgodicPlane.PeriodicTimeScale.ergodicCylinderOnCut` (`ξ̄_B`): the branch-cut extension on
  `B \ {-1/μ_n}` (eqs. (3.4)–(3.5)).
* `ErgodicPlane.PeriodicTimeScale.ergodicCylinder` (`ξ̄`): the global ergodic cylinder
  transformation on `ℂ_{μ(T)}`, with real part `ergodicGrowthRate` (`γ`) and imaginary part
  `ergodicFreq` (`ω`).
* `ErgodicPlane.PeriodicTimeScale.gammaZero` (`Γ₀`), `gammaNeg` (`Γ₋`), `gammaPos` (`Γ₊`), and
  `stabilityRegion` (`S(T)`).
* `ErgodicPlane.PeriodicTimeScale.ergodicCylinderInv` (`ξ̄⁻¹`) and `ergodicPureIm` (`⊙ı ω`).

## Main results

* `ErgodicPlane.PeriodicTimeScale.deltaIntegral_comp_mu_eq`: decomposition of `∫_0^L g(μ(τ)) Δτ`
  into continuous part plus countable sum over right-scattered points in `[0, L)`.
* `ErgodicPlane.PeriodicTimeScale.puncturedCutReal_eq_leftmost_union_iUnion` (**Lemma 3.4**).
* `ErgodicPlane.PeriodicTimeScale.existsUnique_saddlePoint_branchInterval` and
  `ErgodicPlane.PeriodicTimeScale.existsUnique_saddlePoint_leftmost`: existence and uniqueness of
  the saddle points `α_n ∈ I_n` (and `α_0 ∈ I_0` when `p₀ > 0`).
* `ErgodicPlane.PeriodicTimeScale.injOn_ergodicCylinder` (**Theorem 3.5**): global univalence of
  `ξ̄` on `ℂ_{μ(T)}`.
* `ErgodicPlane.PeriodicTimeScale.interior_stabilityRegion`,
  `ErgodicPlane.PeriodicTimeScale.frontier_stabilityRegion_inter`,
  `ErgodicPlane.PeriodicTimeScale.image_gammaZero`,
  `ErgodicPlane.PeriodicTimeScale.image_gammaNeg`,
  `ErgodicPlane.PeriodicTimeScale.image_gammaPos`,
  `ErgodicPlane.PeriodicTimeScale.image_gammaC`,
  `ErgodicPlane.PeriodicTimeScale.ergodicCylinder_real_surj` (**Theorem 3.7**).
* `ErgodicPlane.PeriodicTimeScale.discretePeriodic_gammaZero_bounded` (**Proposition 3.9**).
* `ErgodicPlane.PeriodicTimeScale.ergodicPureIm_neg` (**Proposition 3.10**).
* `ErgodicPlane.PeriodicTimeScale.discretePeriodic_ergodicFreq_bounds` (**Proposition 3.14**).
-/

@[expose] public section

open Set Filter Topology Real Complex MeasureTheory TimeScale

namespace ErgodicPlane

namespace PeriodicTimeScale

variable (P : PeriodicTimeScale)

/-! ### Measure decomposition on `[0, L)` -/

/-- The right-scattered points of `P.T` in `[0, L)`. -/
def rsIco : Set ℝ :=
  {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ 0 < P.T.μ t}

theorem countable_rsIco : P.rsIco.Countable := by
  refine P.T.countable_rightScatteredSet.mono ?_
  rintro t ⟨htT, _, hμ⟩
  exact ⟨htT, (P.T.mu_pos_iff t).mp hμ⟩

/-- The continuous-part density `p₀ = vol([0, L) ∩ T) / L` in `[0, 1]`. -/
noncomputable def contDensity : ℝ :=
  (volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal / P.L

theorem contDensity_nonneg : 0 ≤ P.contDensity :=
  div_nonneg ENNReal.toReal_nonneg P.hL.le

/-- Decomposition of `μ_Δ|_{[0, L)}` into Lebesgue volume on `[0, L) ∩ T` plus the countable sum of
weighted Dirac masses at right-scattered points in `[0, L)`. -/
theorem deltaMeasure_restrict_Ico_eq :
    P.T.deltaMeasure.restrict (Ico (0 : ℝ) P.L) =
      volume.restrict (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)) +
        Measure.sum (fun t : P.rsIco ↦ ENNReal.ofReal (P.T.μ t) • Measure.dirac (t : ℝ)) := by
  ext s hs
  rw [Measure.restrict_apply hs, TimeScale.deltaMeasure, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_add, Pi.add_apply, Measure.restrict_apply (hs.inter measurableSet_Ico),
    Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_Ico),
    Measure.sum_apply _ hs]
  congr 1
  · rw [inter_assoc]
  · refine tsum_eq_tsum_of_ne_zero_bij
      (fun x ↦ ⟨x.1.1, ⟨x.1.2.1, (P.T.mu_pos_iff x.1.1).mp x.1.2.2.2⟩⟩) ?_ ?_ ?_
    · intro x y h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    · intro u hu
      have hu_mem : (u : ℝ) ∈ s ∩ Ico (0 : ℝ) P.L := by
        by_contra hnot
        simp only [Function.mem_support, ne_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hs.inter measurableSet_Ico), hnot, Set.indicator_of_notMem,
          not_false_eq_true, mul_zero] at hu
        exact hu trivial
      let t : P.rsIco := ⟨u.1, u.2.mem, hu_mem.2, u.2.mu_pos⟩
      refine ⟨⟨t, ?_⟩, Subtype.ext rfl⟩
      simp only [Function.mem_support, ne_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs]
      dsimp only [t]
      simp only [hu_mem.1, Set.indicator_of_mem, Pi.one_apply, mul_one]
      simpa only [Function.mem_support, ne_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.inter measurableSet_Ico), hu_mem, Set.indicator_of_mem,
        Pi.one_apply, mul_one] using hu
    · intro x
      have hxIco : (x.1 : ℝ) ∈ Ico (0 : ℝ) P.L := x.1.2.2.1
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.inter measurableSet_Ico), Measure.dirac_apply' _ hs]
      by_cases hxs : (x.1 : ℝ) ∈ s
      · simp [hxs, hxIco]
      · simp [hxs]

/-- Decomposition of `∫_0^L g(μ(τ)) Δτ` into the continuous-part term `vol([0, L) ∩ T) • g(0)`
plus the countable sum `∑' t ∈ rsIco, μ(t) • g(μ(t))`. -/
theorem deltaIntegral_comp_mu_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E}
    (hint : IntegrableOn (fun τ ↦ g (P.T.μ τ)) (Ico (0 : ℝ) P.L) P.T.deltaMeasure) :
    P.T.deltaIntegral (fun τ ↦ g (P.T.μ τ)) 0 P.L =
      (volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • g 0 +
        ∑' t : P.rsIco, P.T.μ t • g (P.T.μ t) := by
  rw [P.T.deltaIntegral_of_le _ P.hL.le]
  change Integrable (fun τ ↦ g (P.T.μ τ)) (P.T.deltaMeasure.restrict (Ico 0 P.L)) at hint
  change ∫ τ, g (P.T.μ τ) ∂P.T.deltaMeasure.restrict (Ico 0 P.L) = _
  rw [P.deltaMeasure_restrict_Ico_eq] at hint ⊢
  rw [integrable_add_measure] at hint
  rw [integral_add_measure hint.1 hint.2]
  congr 1
  · have hmeas_set : MeasurableSet (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)) :=
      measurableSet_Ico.inter P.T.isClosed.measurableSet
    have hrs_null : volume.restrict (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))
        P.T.rightScatteredSet = 0 := by
      rw [Measure.restrict_apply P.T.countable_rightScatteredSet.measurableSet]
      exact measure_mono_null inter_subset_left
        (P.T.countable_rightScatteredSet.measure_zero volume)
    have hae : ∀ᵐ τ ∂volume.restrict (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)), g (P.T.μ τ) = g 0 := by
      have hnot_rs : ∀ᵐ τ ∂volume.restrict (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)),
          τ ∉ P.T.rightScatteredSet := ae_iff.mpr (by simpa using hrs_null)
      filter_upwards [ae_restrict_mem hmeas_set, hnot_rs] with τ hτ hnot
      have hμ0 : P.T.μ τ = 0 := by
        refine le_antisymm ?_ (P.T.mu_nonneg τ)
        by_contra hpos
        exact hnot ⟨hτ.2, (P.T.mu_pos_iff τ).mp (not_le.mp hpos)⟩
      rw [hμ0]
    rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ]
  · have : Countable P.rsIco := P.countable_rsIco.to_subtype
    rw [MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    congr 1
    ext t
    rw [ENNReal.toReal_ofReal (P.T.mu_nonneg t)]

/-- Summability of `t ↦ μ(t) • g(μ(t))` over `P.rsIco` whenever `τ ↦ g(μ(τ))` is `Δ`-integrable
on `[0, L)`. -/
theorem summable_mu_smul_of_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E}
    (hint : IntegrableOn (fun τ ↦ g (P.T.μ τ)) (Ico (0 : ℝ) P.L) P.T.deltaMeasure) :
    Summable (fun t : P.rsIco ↦ P.T.μ t • g (P.T.μ t)) := by
  change Integrable (fun τ ↦ g (P.T.μ τ)) (P.T.deltaMeasure.restrict (Ico 0 P.L)) at hint
  rw [P.deltaMeasure_restrict_Ico_eq, integrable_add_measure] at hint
  have hsum := (MeasureTheory.hasSum_integral_measure hint.2).summable
  refine hsum.congr fun t ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P.T.mu_nonneg t)]

/-- `t ↦ μ(t)` is summable over `P.rsIco`, and `p₀ + (1 / L) ∑' μ(t) = 1`. -/
theorem summable_mu_rsIco : Summable (fun t : P.rsIco ↦ P.T.μ t) := by
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (isRdContinuous_const P.T (1 : ℝ)).integrableOn_Ico P.zero_mem P.L_mem
  simpa using P.summable_mu_smul_of_integrableOn (g := fun _ ↦ (1 : ℝ)) hint

theorem tsum_mu_rsIco_le : ∑' t : P.rsIco, P.T.μ t ≤ P.L := by
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (isRdContinuous_const P.T (1 : ℝ)).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun _ ↦ (1 : ℝ)) hint
  rw [P.T.deltaIntegral_const P.zero_mem P.L_mem, sub_zero, smul_eq_mul, mul_one] at h
  simp only [smul_eq_mul, mul_one] at h
  linarith [ENNReal.toReal_nonneg (a := volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)))]

theorem contDensity_add_tsum : P.contDensity + P.L⁻¹ * ∑' t : P.rsIco, P.T.μ t = 1 := by
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (isRdContinuous_const P.T (1 : ℝ)).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun _ ↦ (1 : ℝ)) hint
  rw [P.T.deltaIntegral_const P.zero_mem P.L_mem, sub_zero, smul_eq_mul, mul_one] at h
  simp only [smul_eq_mul, mul_one] at h
  unfold contDensity
  rw [div_eq_inv_mul, ← mul_add, ← h, inv_mul_cancel₀ P.hL.ne']

theorem contDensity_le_one : P.contDensity ≤ 1 := by
  have hnn : 0 ≤ P.L⁻¹ * ∑' t : P.rsIco, P.T.μ t :=
    mul_nonneg (inv_nonneg.mpr P.hL.le) (tsum_nonneg fun t ↦ P.T.mu_nonneg t)
  linarith [P.contDensity_add_tsum]

/-- Series expansion of `γ_{B^c}(z)` valid for every `z : ℂ`:
`γ_{B^c}(z) = p₀ * Re(z) + (1 / L) * ∑' t ∈ rsIco, log ‖1 + μ(t) * z‖`. -/
theorem ergodicGrowthRateOff_eq_tsum (z : ℂ) :
    P.ergodicGrowthRateOff z =
      P.contDensity * z.re + P.L⁻¹ * ∑' t : P.rsIco, Real.log ‖1 + (P.T.μ t : ℂ) * z‖ := by
  have hint : IntegrableOn (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) (Ico (0 : ℝ) P.L)
      P.T.deltaMeasure :=
    ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous
      Complex.continuous_re).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun h ↦ hilgerGrowthRate h z) hint
  unfold ergodicGrowthRateOff contDensity
  rw [h, smul_eq_mul, hilgerGrowthRate_zero, mul_add, div_eq_inv_mul, mul_assoc]
  congr 2
  refine tsum_congr fun t ↦ ?_
  rw [smul_eq_mul, hilgerGrowthRate_of_ne_zero t.2.2.2.ne', mul_div_cancel₀ _ t.2.2.2.ne']

/-- Summability of `t ↦ log ‖1 + μ(t) * z‖` over `P.rsIco` for every `z : ℂ`. -/
theorem summable_log_norm_rsIco (z : ℂ) :
    Summable (fun t : P.rsIco ↦ Real.log ‖1 + (P.T.μ t : ℂ) * z‖) := by
  have hint : IntegrableOn (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) (Ico (0 : ℝ) P.L)
      P.T.deltaMeasure :=
    ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous
      Complex.continuous_re).integrableOn_Ico P.zero_mem P.L_mem
  refine (P.summable_mu_smul_of_integrableOn (g := fun h ↦ hilgerGrowthRate h z) hint).congr ?_
  intro t
  rw [smul_eq_mul, hilgerGrowthRate_of_ne_zero t.2.2.2.ne', mul_div_cancel₀ _ t.2.2.2.ne']

/-- Series expansion of `ω_{B^c}(z)` valid for every `z : ℂ`:
`ω_{B^c}(z) = p₀ * Im(z) + (1 / L) * ∑' t ∈ rsIco, arg(1 + μ(t) * z)`. -/
theorem ergodicFreqOff_eq_tsum (z : ℂ) :
    P.ergodicFreqOff z =
      P.contDensity * z.im + P.L⁻¹ * ∑' t : P.rsIco, (1 + (P.T.μ t : ℂ) * z).arg := by
  have hint : IntegrableOn (fun τ ↦ hilgerFrequency (P.T.μ τ) z) (Ico (0 : ℝ) P.L)
      P.T.deltaMeasure :=
    ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous
      Complex.continuous_im).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun h ↦ hilgerFrequency h z) hint
  unfold ergodicFreqOff contDensity
  rw [h, smul_eq_mul, hilgerFrequency_zero, mul_add, div_eq_inv_mul, mul_assoc]
  congr 2
  refine tsum_congr fun t ↦ ?_
  rw [smul_eq_mul, hilgerFrequency_of_ne_zero t.2.2.2.ne', mul_div_cancel₀ _ t.2.2.2.ne']

/-- Summability of `t ↦ arg(1 + μ(t) * z)` over `P.rsIco` for every `z : ℂ`. -/
theorem summable_arg_rsIco (z : ℂ) :
    Summable (fun t : P.rsIco ↦ (1 + (P.T.μ t : ℂ) * z).arg) := by
  have hint : IntegrableOn (fun τ ↦ hilgerFrequency (P.T.μ τ) z) (Ico (0 : ℝ) P.L)
      P.T.deltaMeasure :=
    ((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous
      Complex.continuous_im).integrableOn_Ico P.zero_mem P.L_mem
  refine (P.summable_mu_smul_of_integrableOn (g := fun h ↦ hilgerFrequency h z) hint).congr ?_
  intro t
  rw [smul_eq_mul, hilgerFrequency_of_ne_zero t.2.2.2.ne', mul_div_cancel₀ _ t.2.2.2.ne']

/-! ### Uniform lower bound on `‖1 + μ(t) * z‖`, openness of `ℂ_{μ(T)}`, and continuity of `γ` -/

/-- For every `z ∈ ℂ_{μ(T)}`, `‖1 + μ(t) * z‖` is uniformly bounded below by a positive constant
over all `t ∈ T`. -/
theorem exists_norm_one_add_mu_ge_of_regressive {z : ℂ} (hz : z ∈ regressivePlane P.T) :
    ∃ δ > 0, ∀ t ∈ P.T, δ ≤ ‖1 + (P.T.μ t : ℂ) * z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    exact ⟨1, one_pos, fun _ _ ↦ by simp⟩
  · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let ε : ℝ := (2 * ‖z‖)⁻¹
    have hε : 0 < ε := by positivity
    let S : Set ℝ := {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ ε ≤ P.T.μ t}
    have hSfin : S.Finite := P.finite_Ico_mu_ge hε
    let F : Finset ℝ := hSfin.toFinset
    by_cases hFne : F.Nonempty
    · let m : ℝ := F.inf' hFne (fun t ↦ ‖1 + (P.T.μ t : ℂ) * z‖)
      have hm : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        exact norm_pos_iff.mpr (hz t (hSfin.mem_toFinset.mp ht).1)
      refine ⟨min (1 / 2) m, lt_min (by norm_num) hm, fun t htT ↦ ?_⟩
      obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
      rw [← hreq]
      by_cases hge : ε ≤ P.T.μ r
      · exact (min_le_right _ _).trans
          (Finset.inf'_le (fun s ↦ ‖1 + (P.T.μ s : ℂ) * z‖)
            (hSfin.mem_toFinset.mpr ⟨hrT, hrIco, hge⟩))
      · push Not at hge
        have hsmall : P.T.μ r * ‖z‖ ≤ 1 / 2 := by
          have h1 : P.T.μ r * ‖z‖ < ε * ‖z‖ := mul_lt_mul_of_pos_right hge hznorm
          have h2 : ε * ‖z‖ = 1 / 2 := by dsimp only [ε]; field_simp [hznorm.ne']
          linarith
        have htri : 1 - P.T.μ r * ‖z‖ ≤ ‖1 + (P.T.μ r : ℂ) * z‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (-((P.T.μ r : ℂ) * z))
          rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (P.T.mu_nonneg r)] at h1
          exact h1
        exact (min_le_left _ _).trans (by linarith)
    · refine ⟨1 / 2, by norm_num, fun t htT ↦ ?_⟩
      obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
      rw [← hreq]
      have hlt : P.T.μ r < ε := by
        by_contra hge
        exact hFne ⟨r, hSfin.mem_toFinset.mpr ⟨hrT, hrIco, not_lt.mp hge⟩⟩
      have hsmall : P.T.μ r * ‖z‖ ≤ 1 / 2 := by
        have h1 : P.T.μ r * ‖z‖ < ε * ‖z‖ := mul_lt_mul_of_pos_right hlt hznorm
        have h2 : ε * ‖z‖ = 1 / 2 := by dsimp only [ε]; field_simp [hznorm.ne']
        linarith
      have htri : 1 - P.T.μ r * ‖z‖ ≤ ‖1 + (P.T.μ r : ℂ) * z‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-((P.T.μ r : ℂ) * z))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (P.T.mu_nonneg r)] at h1
        exact h1
      linarith

/-- Local uniform lower bound on `‖1 + μ(t) * w‖` on a ball around any `z₀ ∈ ℂ_{μ(T)}`. -/
theorem exists_ball_norm_one_add_mu_ge_of_regressive {z₀ : ℂ} (hz₀ : z₀ ∈ regressivePlane P.T) :
    ∃ r > 0, ∃ c > 0, ∀ w ∈ Metric.ball z₀ r, ∀ t ∈ P.T, c ≤ ‖1 + (P.T.μ t : ℂ) * w‖ := by
  obtain ⟨δ, hδ, hge⟩ := P.exists_norm_one_add_mu_ge_of_regressive hz₀
  let r : ℝ := δ / (2 * (P.muMax + 1))
  have hr : 0 < r := by positivity [P.muMax_nonneg]
  refine ⟨r, hr, δ / 2, half_pos hδ, fun w hw t htT ↦ ?_⟩
  have hdist : ‖w - z₀‖ < r := dist_eq_norm w z₀ ▸ Metric.mem_ball.mp hw
  have hdiff : ‖(1 + (P.T.μ t : ℂ) * z₀) - (1 + (P.T.μ t : ℂ) * w)‖ ≤ δ / 2 := by
    have heq : (1 + (P.T.μ t : ℂ) * z₀) - (1 + (P.T.μ t : ℂ) * w) =
        -(P.T.μ t : ℂ) * (w - z₀) := by ring
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (P.T.mu_nonneg t)]
    have h1 : P.T.μ t * ‖w - z₀‖ ≤ P.muMax * r :=
      mul_le_mul (P.mu_le_muMax htT) hdist.le (norm_nonneg _) P.muMax_nonneg
    have h2 : P.muMax * r ≤ δ / 2 := by
      dsimp only [r]
      rw [mul_div_assoc', div_le_iff₀ (by positivity [P.muMax_nonneg])]
      have : P.muMax * δ ≤ (P.muMax + 1) * δ := by nlinarith
      linarith
    exact h1.trans h2
  have htri := norm_sub_norm_le (1 + (P.T.μ t : ℂ) * z₀) (1 + (P.T.μ t : ℂ) * w)
  linarith [hge t htT]

/-- Under (P), the regressive complex plane `ℂ_{μ(T)}` is open in `ℂ`. -/
theorem isOpen_regressivePlane : IsOpen (regressivePlane P.T) := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  obtain ⟨r, hr, c, hc, hball⟩ := P.exists_ball_norm_one_add_mu_ge_of_regressive hz₀
  refine ⟨r, hr, fun w hw t htT ↦ norm_pos_iff.mp (lt_of_lt_of_le hc (hball w hw t htT))⟩

/-- Elementary logarithm Lipschitz bound: for `a, b ≥ c > 0`, `|log a - log b| ≤ |a - b| / c`. -/
private theorem abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha0 hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, ← Real.log_div hb0.ne' ha0.ne']
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    have h3 : (b - a) / a ≤ (b - a) / c :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hc ha
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb0 hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha0.ne' hb0.ne']
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb0.ne']
    have h3 : (a - b) / b ≤ (a - b) / c :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hc hb
    linarith

/-- `γ_{B^c}` is continuous on all of `ℂ_{μ(T)}` (including across the branch cut `B`). -/
theorem continuousOn_ergodicGrowthRateOff :
    ContinuousOn P.ergodicGrowthRateOff (regressivePlane P.T) := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr, c, hc, hball⟩ := P.exists_ball_norm_one_add_mu_ge_of_regressive hz₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (2 + 1 / c)), lt_min hr (by positivity), fun w hw ↦ ?_⟩
  rw [Real.dist_eq]
  have hw_ball : w ∈ Metric.ball z₀ r := lt_of_lt_of_le hw (min_le_left _ _)
  have hw_lt : ‖w - z₀‖ < ε / (2 + 1 / c) := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_right _ _)
  rw [P.ergodicGrowthRateOff_eq_tsum w, P.ergodicGrowthRateOff_eq_tsum z₀]
  have hsub : P.contDensity * w.re + P.L⁻¹ * ∑' t : P.rsIco, Real.log ‖1 + (P.T.μ t : ℂ) * w‖ -
      (P.contDensity * z₀.re + P.L⁻¹ * ∑' t : P.rsIco, Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖) =
      P.contDensity * (w.re - z₀.re) +
        P.L⁻¹ * ∑' t : P.rsIco,
          (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖) := by
    rw [(P.summable_log_norm_rsIco w).tsum_sub (P.summable_log_norm_rsIco z₀)]
    ring
  rw [hsub]
  have hterm : ∀ t : P.rsIco,
      |Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖| ≤
        (‖w - z₀‖ / c) * P.T.μ t := by
    intro t
    have h1 := abs_log_sub_log_le hc (hball w hw_ball t t.2.1)
      (hball z₀ (Metric.mem_ball_self hr) t t.2.1)
    have h2 : |‖1 + (P.T.μ t : ℂ) * w‖ - ‖1 + (P.T.μ t : ℂ) * z₀‖| ≤
        P.T.μ t * ‖w - z₀‖ := by
      have htri := abs_norm_sub_norm_le (1 + (P.T.μ t : ℂ) * w) (1 + (P.T.μ t : ℂ) * z₀)
      have heq : (1 + (P.T.μ t : ℂ) * w) - (1 + (P.T.μ t : ℂ) * z₀) =
          (P.T.μ t : ℂ) * (w - z₀) := by ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (P.T.mu_nonneg t)] at htri
      exact htri
    calc |Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖|
        ≤ |‖1 + (P.T.μ t : ℂ) * w‖ - ‖1 + (P.T.μ t : ℂ) * z₀‖| / c := h1
      _ ≤ (P.T.μ t * ‖w - z₀‖) / c := div_le_div_of_nonneg_right h2 hc.le
      _ = (‖w - z₀‖ / c) * P.T.μ t := by ring
  have hsum_le : |∑' t : P.rsIco,
      (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖)| ≤
      (‖w - z₀‖ / c) * P.L := by
    have habs_sum : Summable (fun t : P.rsIco ↦ (‖w - z₀‖ / c) * P.T.μ t) :=
      P.summable_mu_rsIco.mul_left _
    have h1 : ‖∑' t : P.rsIco,
        (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖)‖ ≤
        ∑' t : P.rsIco, (‖w - z₀‖ / c) * P.T.μ t := by
      refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun t ↦ by simpa [Real.norm_eq_abs] using hterm t) habs_sum)).trans ?_
      exact Summable.tsum_le_tsum (fun t ↦ by simpa [Real.norm_eq_abs] using hterm t)
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun t ↦ by simpa [Real.norm_eq_abs] using hterm t) habs_sum) habs_sum
    rw [Real.norm_eq_abs, tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left P.tsum_mu_rsIco_le (by positivity))
  have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
  calc |P.contDensity * (w.re - z₀.re) +
          P.L⁻¹ * ∑' t : P.rsIco,
            (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖)|
      ≤ |P.contDensity * (w.re - z₀.re)| +
          |P.L⁻¹ * ∑' t : P.rsIco,
            (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖)| :=
        abs_add_le _ _
    _ = P.contDensity * |w.re - z₀.re| +
          P.L⁻¹ * |∑' t : P.rsIco,
            (Real.log ‖1 + (P.T.μ t : ℂ) * w‖ - Real.log ‖1 + (P.T.μ t : ℂ) * z₀‖)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg P.contDensity_nonneg,
          abs_of_pos (inv_pos.mpr P.hL)]
    _ ≤ 1 * ‖w - z₀‖ + P.L⁻¹ * ((‖w - z₀‖ / c) * P.L) := by
        refine add_le_add (mul_le_mul P.contDensity_le_one hre (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr P.hL.le))
    _ = (1 + 1 / c) * ‖w - z₀‖ := by field_simp [P.hL.ne', hc.ne']
    _ ≤ (2 + 1 / c) * ‖w - z₀‖ := by nlinarith [norm_nonneg (w - z₀)]
    _ < ε := by
        have hpos : 0 < 2 + 1 / c := by positivity
        exact (lt_div_iff₀' hpos).mp hw_lt

/-! ### Lemma 3.4: Distinct positive graininesses `M` and branch-cut intervals -/

/-- The set `M` of distinct positive graininess values of `P.T`. -/
def distinctGraininesses : Set ℝ :=
  {h : ℝ | 0 < h ∧ ∃ t ∈ P.T, P.T.μ t = h}

theorem distinctGraininesses_eq_image_rsIco :
    P.distinctGraininesses = P.T.μ '' P.rsIco := by
  ext h
  constructor
  · rintro ⟨hh, t, htT, rfl⟩
    obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
    exact ⟨r, ⟨hrT, hrIco, hreq.symm ▸ hh⟩, hreq⟩
  · rintro ⟨t, ⟨htT, _, hμ⟩, rfl⟩
    exact ⟨hμ, t, htT, rfl⟩

/-- **Lemma 3.4 (countability)**: `M` is at most countable. -/
theorem countable_distinctGraininesses : P.distinctGraininesses.Countable := by
  rw [P.distinctGraininesses_eq_image_rsIco]
  exact P.countable_rsIco.image P.T.μ

/-- For every `ε > 0`, only finitely many distinct graininesses satisfy `ε ≤ h`. -/
theorem finite_distinctGraininesses_ge {ε : ℝ} (hε : 0 < ε) :
    {h ∈ P.distinctGraininesses | ε ≤ h}.Finite := by
  have hsub : {h ∈ P.distinctGraininesses | ε ≤ h} ⊆
      P.T.μ '' {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ ε ≤ P.T.μ t} := by
    rintro h ⟨⟨_, t, htT, rfl⟩, hge⟩
    obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
    exact ⟨r, ⟨hrT, hrIco, hreq.symm ▸ hge⟩, hreq⟩
  exact ((P.finite_Ico_mu_ge hε).image P.T.μ).subset hsub

/-- Every nonempty subset `S ⊆ M` has a maximum element. -/
theorem exists_max_subset_distinctGraininesses {S : Set ℝ}
    (hsub : S ⊆ P.distinctGraininesses) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ h ∈ S, h ≤ m := by
  obtain ⟨h₀, hh₀⟩ := hne
  have hh₀_pos : 0 < h₀ := (hsub hh₀).1
  let Tset : Set ℝ := {h ∈ S | h₀ ≤ h}
  have hTfin : Tset.Finite := (P.finite_distinctGraininesses_ge hh₀_pos).subset
    fun h ⟨hhS, hge⟩ ↦ ⟨hsub hhS, hge⟩
  have hTne : hTfin.toFinset.Nonempty := ⟨h₀, hTfin.mem_toFinset.mpr ⟨hh₀, le_rfl⟩⟩
  obtain ⟨m, hmF, hmmax⟩ := hTfin.toFinset.exists_max_image id hTne
  have hmT : m ∈ Tset := hTfin.mem_toFinset.mp hmF
  refine ⟨m, hmT.1, fun h hhS ↦ ?_⟩
  by_cases hge : h₀ ≤ h
  · exact hmmax h (hTfin.mem_toFinset.mpr ⟨hhS, hge⟩)
  · exact (not_le.mp hge).le.trans hmT.2

/-- Positive distinct graininesses strictly below a threshold `m`. -/
def graininessesBelow (P : PeriodicTimeScale) (m : ℝ) : Set ℝ :=
  {h : ℝ | h ∈ P.distinctGraininesses ∧ h < m}

/-- Strictly decreasing enumeration `graininessAt P 0 = some μ₁, graininessAt P 1 = some μ₂, …`
of `M` (`none` once `M` is exhausted). -/
noncomputable def graininessAt (P : PeriodicTimeScale) : ℕ → Option ℝ
  | 0 => open scoped Classical in if P.HasScattered then some P.muMax else none
  | n + 1 =>
    open scoped Classical in
    match P.graininessAt n with
    | none => none
    | some m =>
      if h : (P.graininessesBelow m).Nonempty then
        some (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow m)
          (fun _ hx ↦ hx.1) h).choose
      else none

theorem graininessAt_mem {n : ℕ} {m : ℝ} (h : P.graininessAt n = some m) :
    m ∈ P.distinctGraininesses := by
  induction n generalizing m with
  | zero =>
    unfold graininessAt at h
    split_ifs at h with hsc
    cases h
    obtain ⟨t, htT, _, hmu⟩ := P.exists_mu_eq_muMax hsc
    exact ⟨P.muMax_pos_iff.mpr hsc, t, htT, hmu⟩
  | succ k _ =>
    unfold graininessAt at h
    cases hk : P.graininessAt k with
    | none => simp [hk] at h
    | some prev =>
      simp only [hk] at h
      split_ifs at h with hne
      cases h
      exact (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow prev)
        (fun _ hx ↦ hx.1) hne).choose_spec.1.1

theorem graininessAt_step {n : ℕ} {a b : ℝ} (ha : P.graininessAt n = some a)
    (hb : P.graininessAt (n + 1) = some b) :
    b < a ∧ ∀ h ∈ P.distinctGraininesses, h < a → h ≤ b := by
  unfold graininessAt at hb
  rw [ha] at hb
  dsimp only at hb
  split_ifs at hb with hne
  cases hb
  have hspec := (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow a)
    (fun _ hx ↦ hx.1) hne).choose_spec
  exact ⟨hspec.1.2, fun h hhM hlt ↦ hspec.2 h ⟨hhM, hlt⟩⟩

theorem graininessAt_none_of_ge {n : ℕ} {a : ℝ} (ha : P.graininessAt n = some a)
    (hnone : P.graininessAt (n + 1) = none) :
    ∀ h ∈ P.distinctGraininesses, a ≤ h := by
  unfold graininessAt at hnone
  rw [ha] at hnone
  dsimp only at hnone
  split_ifs at hnone with hne
  intro h hhM
  by_contra hlt
  exact hne ⟨h, hhM, not_le.mp hlt⟩

/-- Every distinct positive graininess `h ∈ M` appears in `graininessAt`. -/
theorem exists_graininessAt_eq {h : ℝ} (hh : h ∈ P.distinctGraininesses) :
    ∃ n : ℕ, P.graininessAt n = some h := by
  have hfin : {m ∈ P.distinctGraininesses | h < m}.Finite :=
    (P.finite_distinctGraininesses_ge hh.1).subset fun m ⟨hmM, hlt⟩ ↦ ⟨hmM, hlt.le⟩
  set k : ℕ := hfin.toFinset.card
  -- Strong induction on the number of elements of `M` strictly above `h`.
  suffices ∀ c : ℕ, ∀ x ∈ P.distinctGraininesses,
      ∀ (hfx : {m ∈ P.distinctGraininesses | x < m}.Finite),
        hfx.toFinset.card = c → P.graininessAt c = some x by
    exact ⟨k, this k h hh hfin rfl⟩
  intro c
  induction c with
  | zero =>
    intro x hx hfx hcard
    have hempty : ∀ m ∈ P.distinctGraininesses, m ≤ x := by
      intro m hmM
      by_contra hlt
      have hmem : m ∈ hfx.toFinset := hfx.mem_toFinset.mpr ⟨hmM, not_le.mp hlt⟩
      have hpos : 0 < hfx.toFinset.card := Finset.card_pos.mpr ⟨m, hmem⟩
      omega
    have hsc : P.HasScattered := by
      obtain ⟨hxpos, t, htT, rfl⟩ := hx
      exact ⟨t, htT, hxpos⟩
    have hx_eq : x = P.muMax := by
      apply le_antisymm
      · obtain ⟨_, t, htT, rfl⟩ := hx
        exact P.mu_le_muMax htT
      · obtain ⟨t, htT, _, hmu⟩ := P.exists_mu_eq_muMax hsc
        exact hempty P.muMax ⟨P.muMax_pos_iff.mpr hsc, t, htT, hmu⟩
    simp [graininessAt, hsc, hx_eq]
  | succ j ih =>
    intro x hx hfx hcard
    have hne : {m ∈ P.distinctGraininesses | x < m}.Nonempty := by
      have hpos : 0 < hfx.toFinset.card := by omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
      exact ⟨m, hfx.mem_toFinset.mp hm⟩
    -- Let `y` be the minimum element of `{m ∈ M | x < m}` (exists since finite & nonempty).
    obtain ⟨y, hyF, hymin⟩ := hfx.toFinset.exists_min_image id
      (Finset.card_pos.mp (by omega))
    have hy : y ∈ P.distinctGraininesses ∧ x < y := hfx.mem_toFinset.mp hyF
    have hfy : {m ∈ P.distinctGraininesses | y < m}.Finite :=
      (P.finite_distinctGraininesses_ge hy.1.1).subset fun m ⟨hmM, hlt⟩ ↦ ⟨hmM, hlt.le⟩
    have hcard_y : hfy.toFinset.card = j := by
      have hinsert : hfx.toFinset = insert y hfy.toFinset := by
        ext m
        simp only [hfx.mem_toFinset, Finset.mem_insert, hfy.mem_toFinset, mem_ofPred_eq]
        constructor
        · rintro ⟨hmM, hxm⟩
          have hyle : y ≤ m := hymin m (hfx.mem_toFinset.mpr ⟨hmM, hxm⟩)
          rcases eq_or_lt_of_le hyle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hmM, hlt⟩
        · rintro (rfl | ⟨hmM, hym⟩)
          · exact hy
          · exact ⟨hmM, hy.2.trans hym⟩
      have hnot : y ∉ hfy.toFinset := by
        simp [hfy.mem_toFinset]
      rw [hinsert, Finset.card_insert_of_notMem hnot] at hcard
      omega
    have hprev : P.graininessAt j = some y := ih y hy.1 hfy hcard_y
    unfold graininessAt
    rw [hprev]
    dsimp only
    have hne_lt : (P.graininessesBelow y).Nonempty := ⟨x, hx, hy.2⟩
    simp only [hne_lt, ↓reduceDIte, Option.some.injEq]
    have hspec := (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow y)
      (fun _ hm ↦ hm.1) hne_lt).choose_spec
    apply le_antisymm
    · by_contra hgt
      have hlt : x < (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow y)
          (fun _ hm ↦ hm.1) hne_lt).choose := not_le.mp hgt
      have hge_y : y ≤ (P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow y)
          (fun _ hm ↦ hm.1) hne_lt).choose :=
        hymin _ (hfx.mem_toFinset.mpr ⟨hspec.1.1, hlt⟩)
      linarith [hspec.1.2]
    · exact hspec.2 x ⟨hx, hy.2⟩

/-- **Lemma 3.4 (infimum = 0 when `M` is infinite)**: if `M` is infinite, `sInf M = 0` and for
every `ε > 0` there is `h ∈ M` with `h < ε`. -/
theorem exists_distinctGraininess_lt_of_infinite (hinf : P.distinctGraininesses.Infinite)
    {ε : ℝ} (hε : 0 < ε) : ∃ h ∈ P.distinctGraininesses, h < ε := by
  by_contra hall
  push Not at hall
  have hfin : P.distinctGraininesses.Finite :=
    (P.finite_distinctGraininesses_ge hε).subset fun h hh ↦ ⟨hh, hall h hh⟩
  exact hinf hfin

theorem sInf_distinctGraininesses_eq_zero_of_infinite (hinf : P.distinctGraininesses.Infinite) :
    sInf P.distinctGraininesses = 0 := by
  have hne : P.distinctGraininesses.Nonempty := hinf.nonempty
  have hbdd : BddBelow P.distinctGraininesses := ⟨0, fun _ hh ↦ hh.1.le⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨h, hhM, hhε⟩ := P.exists_distinctGraininess_lt_of_infinite hinf hε
    linarith [csInf_le hbdd hhM]
  · exact le_csInf hne fun _ hh ↦ hh.1.le

/-- The `n`-th branch-cut interval `I_n = (-1/μ_{n+1}, -1/μ_n)` (empty if `μ_{n+1}` doesn't
exist). -/
noncomputable def branchInterval (n : ℕ) : Set ℝ :=
  match P.graininessAt n, P.graininessAt (n + 1) with
  | some a, some b => Ioo (-(b⁻¹)) (-(a⁻¹))
  | _, _ => ∅

/-- The leftmost branch-cut interval `I₀ = (-∞, -1/μ_*)` when `M` is finite and nonempty, and `∅`
otherwise. -/
noncomputable def leftmostInterval : Set ℝ :=
  open scoped Classical in
  if P.distinctGraininesses.Finite ∧ P.distinctGraininesses.Nonempty then
    Iio (-(sInf P.distinctGraininesses)⁻¹)
  else ∅

/-- The punctured branch cut on the real axis:
`{x : ℝ | (x : ℂ) ∈ B ∧ (x : ℂ) ∈ ℂ_{μ(T)}}`. -/
noncomputable def puncturedCutReal : Set ℝ :=
  {x : ℝ | (x : ℂ) ∈ P.branchCut ∧ (x : ℂ) ∈ regressivePlane P.T}

theorem mem_puncturedCutReal_iff {x : ℝ} :
    x ∈ P.puncturedCutReal ↔
      0 < P.muMax ∧ x < -(P.muMax)⁻¹ ∧ ∀ t ∈ P.T, 1 + P.T.μ t * x ≠ 0 := by
  constructor
  · rintro ⟨hB, hreg⟩
    unfold branchCut at hB
    split_ifs at hB with hmax
    · have hreg_r : ∀ t ∈ P.T, 1 + P.T.μ t * x ≠ 0 := fun t ht h0 ↦
        hreg t ht (by exact_mod_cast h0)
      have hne_max : x ≠ -(P.muMax)⁻¹ := by
        rintro rfl
        obtain ⟨t, htT, _, hmu⟩ := P.exists_mu_eq_muMax (P.muMax_pos_iff.mp hmax)
        have h0 : 1 + P.T.μ t * (-(P.muMax)⁻¹) = 0 := by
          rw [hmu, mul_neg, mul_inv_cancel₀ hmax.ne', add_neg_cancel]
        exact hreg_r t htT h0
      exact ⟨hmax, lt_of_le_of_ne (by simpa using hB.2) hne_max, hreg_r⟩
    · exact absurd hB (Set.notMem_empty _)
  · rintro ⟨hmax, hlt, hreg_r⟩
    refine ⟨by simp [branchCut, hmax, hlt.le], fun t ht h0 ↦ hreg_r t ht ?_⟩
    have := congrArg Complex.re h0
    simpa using this

/-- **Lemma 3.4 (Partition of `B \ {-1/μ_n}`)**: for every periodic time scale `P`,
`B \ {-1/μ_n} = I₀ ∪ ⋃ n : ℕ, I_n` (where `I₀ = ∅` when `M` is infinite, and `I_n = ∅` for
`n + 1 ≥ |M|` when `M` is finite). -/
theorem puncturedCutReal_eq_leftmost_union_iUnion :
    P.puncturedCutReal = P.leftmostInterval ∪ ⋃ n : ℕ, P.branchInterval n := by
  ext x
  constructor
  · intro hx
    obtain ⟨hmax, hxlt, hreg⟩ := P.mem_puncturedCutReal_iff.mp hx
    have hxneg : x < 0 := lt_trans hxlt (neg_lt_zero.mpr (inv_pos.mpr hmax))
    -- Look at `{h ∈ M | h < (-x)⁻¹}`: either empty (gives `I₀`) or has a max `b`!
    by_cases hlt_ne : (P.graininessesBelow (-x)⁻¹).Nonempty
    · right
      obtain ⟨b, ⟨hbM, hblt⟩, hbmax⟩ :=
        P.exists_max_subset_distinctGraininesses (S := P.graininessesBelow (-x)⁻¹)
          (fun _ h ↦ h.1) hlt_ne
      obtain ⟨k, hk⟩ := P.exists_graininessAt_eq hbM
      -- `b < (-x)⁻¹ < μ_max`, so `k ≥ 1`.
      have hkne : k ≠ 0 := by
        intro hk0
        subst hk0
        have hsc : P.HasScattered := P.muMax_pos_iff.mp hmax
        simp only [graininessAt, hsc, ↓reduceIte, Option.some.injEq] at hk
        subst hk
        have h1 : P.muMax < (-x)⁻¹ := hblt
        have h2 : (-x)⁻¹ < P.muMax := by
          rw [inv_lt_comm₀ (neg_pos.mpr hxneg) hmax]
          linarith
        linarith
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hprev_ne : P.graininessAt n ≠ none := by
        intro hnone
        unfold graininessAt at hk
        rw [hnone] at hk
        cases hk
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hprev_ne
      have hstep := P.graininessAt_step ha hk
      refine mem_iUnion.mpr ⟨n, ?_⟩
      unfold branchInterval
      rw [ha, hk]
      have haM : a ∈ P.distinctGraininesses := P.graininessAt_mem ha
      have ha_gt : (-x)⁻¹ < a := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · obtain ⟨_, t, htT, rfl⟩ := haM
          have h0 : 1 + P.T.μ t * x = 0 := by
            rw [heq]; field_simp [hxneg.ne]; ring
          exact hreg t htT h0
        · linarith [hbmax a ⟨haM, hlt⟩, hstep.1]
      refine ⟨?_, ?_⟩
      · have := (inv_lt_inv₀ (inv_pos.mpr (neg_pos.mpr hxneg)) hbM.1).mpr hblt
        rw [inv_inv] at this
        linarith
      · have := (inv_lt_inv₀ haM.1 (inv_pos.mpr (neg_pos.mpr hxneg))).mpr ha_gt
        rw [inv_inv] at this
        linarith
    · left
      -- No graininess `< (-x)⁻¹`, so `M ⊆ {h ∈ M | (-x)⁻¹ ≤ h}` is finite!
      have hall : ∀ h ∈ P.distinctGraininesses, (-x)⁻¹ ≤ h := fun h hhM ↦
        not_lt.mp fun hlt ↦ hlt_ne ⟨h, hhM, hlt⟩
      have hMfin : P.distinctGraininesses.Finite :=
        (P.finite_distinctGraininesses_ge (inv_pos.mpr (neg_pos.mpr hxneg))).subset
          fun h hh ↦ ⟨hh, hall h hh⟩
      have hMne : P.distinctGraininesses.Nonempty := by
        obtain ⟨t, htT, _, hmu⟩ := P.exists_mu_eq_muMax (P.muMax_pos_iff.mp hmax)
        exact ⟨P.muMax, hmax, t, htT, hmu⟩
      unfold leftmostInterval
      simp only [hMfin, hMne, and_self, ↓reduceIte, mem_Iio]
      -- `sInf M ∈ M` (since `M` is finite and nonempty), so `(-x)⁻¹ < sInf M`.
      have hmin_mem : sInf P.distinctGraininesses ∈ P.distinctGraininesses := by
        obtain ⟨m, hmF, hmmin⟩ := hMfin.toFinset.exists_min_image id
          (by obtain ⟨h, hh⟩ := hMne; exact ⟨h, hMfin.mem_toFinset.mpr hh⟩)
        have hmM : m ∈ P.distinctGraininesses := hMfin.mem_toFinset.mp hmF
        have heq : sInf P.distinctGraininesses = m :=
          le_antisymm (csInf_le ⟨0, fun _ hh ↦ hh.1.le⟩ hmM)
            (le_csInf hMne fun h hh ↦ hmmin h (hMfin.mem_toFinset.mpr hh))
        rwa [heq]
      have hmin_ge : (-x)⁻¹ ≤ sInf P.distinctGraininesses := hall _ hmin_mem
      have hmin_gt : (-x)⁻¹ < sInf P.distinctGraininesses := by
        refine lt_of_le_of_ne hmin_ge fun heq ↦ ?_
        obtain ⟨_, t, htT, hmu⟩ := hmin_mem
        have h0 : 1 + P.T.μ t * x = 0 := by
          rw [hmu, ← heq]; field_simp [hxneg.ne]; ring
        exact hreg t htT h0
      have := (inv_lt_inv₀ hmin_mem.1 (inv_pos.mpr (neg_pos.mpr hxneg))).mpr hmin_gt
      rw [inv_inv] at this
      linarith
  · rintro (hI0 | hIn)
    · unfold leftmostInterval at hI0
      split_ifs at hI0 with hfinne
      · rcases hfinne with ⟨hMfin, hMne⟩
        have hsc : P.HasScattered := by
          obtain ⟨h, hhpos, t, htT, rfl⟩ := hMne
          exact ⟨t, htT, hhpos⟩
        have hmax : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
        obtain ⟨m, hmF, hmmin⟩ := hMfin.toFinset.exists_min_image id
          (by obtain ⟨h, hh⟩ := hMne; exact ⟨h, hMfin.mem_toFinset.mpr hh⟩)
        have hmM : m ∈ P.distinctGraininesses := hMfin.mem_toFinset.mp hmF
        have hinf_eq : sInf P.distinctGraininesses = m :=
          le_antisymm (csInf_le ⟨0, fun _ hh ↦ hh.1.le⟩ hmM)
            (le_csInf hMne fun h hh ↦ hmmin h (hMfin.mem_toFinset.mpr hh))
        rw [mem_Iio, hinf_eq] at hI0
        have hm_le_max : m ≤ P.muMax := by
          obtain ⟨_, t, htT, rfl⟩ := hmM
          exact P.mu_le_muMax htT
        have hlt_max : x < -(P.muMax)⁻¹ :=
          lt_of_lt_of_le hI0 (neg_le_neg ((inv_le_inv₀ hmax hmM.1).mpr hm_le_max))
        refine P.mem_puncturedCutReal_iff.mpr ⟨hmax, hlt_max, fun t htT ↦ ?_⟩
        rcases eq_or_lt_of_le (P.T.mu_nonneg t) with hμ0 | hμpos
        · simp [← hμ0]
        · have hm_le : m ≤ P.T.μ t := hmmin _ (hMfin.mem_toFinset.mpr ⟨hμpos, t, htT, rfl⟩)
          have hxlt : x < -(P.T.μ t)⁻¹ :=
            lt_of_lt_of_le hI0 (neg_le_neg ((inv_le_inv₀ hμpos hmM.1).mpr hm_le))
          have h1 := mul_lt_mul_of_pos_left hxlt hμpos
          rw [mul_neg, mul_inv_cancel₀ hμpos.ne'] at h1
          linarith
      · exact absurd hI0 (Set.notMem_empty _)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hIn
      unfold branchInterval at hn
      cases ha : P.graininessAt n with
      | none => simp [ha] at hn
      | some a =>
        cases hb : P.graininessAt (n + 1) with
        | none => simp [ha, hb] at hn
        | some b =>
          simp only [ha, hb, mem_Ioo] at hn
          have haM : a ∈ P.distinctGraininesses := P.graininessAt_mem ha
          have hbM : b ∈ P.distinctGraininesses := P.graininessAt_mem hb
          have hstep := P.graininessAt_step ha hb
          have hsc : P.HasScattered := by
            obtain ⟨hapos, t, htT, rfl⟩ := haM
            exact ⟨t, htT, hapos⟩
          have hmax : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
          have ha_le : a ≤ P.muMax := by
            obtain ⟨_, t, htT, rfl⟩ := haM
            exact P.mu_le_muMax htT
          have hlt_max : x < -(P.muMax)⁻¹ :=
            lt_of_lt_of_le hn.2 (neg_le_neg ((inv_le_inv₀ hmax haM.1).mpr ha_le))
          refine P.mem_puncturedCutReal_iff.mpr ⟨hmax, hlt_max, fun t htT ↦ ?_⟩
          rcases eq_or_lt_of_le (P.T.mu_nonneg t) with hμ0 | hμpos
          · simp [← hμ0]
          · by_cases hlt : P.T.μ t < a
            · have hle_b : P.T.μ t ≤ b := hstep.2 _ ⟨hμpos, t, htT, rfl⟩ hlt
              have hgt : -(P.T.μ t)⁻¹ < x :=
                lt_of_le_of_lt (neg_le_neg ((inv_le_inv₀ hbM.1 hμpos).mpr hle_b)) hn.1
              have h1 := mul_lt_mul_of_pos_left hgt hμpos
              rw [mul_neg, mul_inv_cancel₀ hμpos.ne'] at h1
              linarith
            · push Not at hlt
              have hlt' : x < -(P.T.μ t)⁻¹ :=
                lt_of_lt_of_le hn.2 (neg_le_neg ((inv_le_inv₀ hμpos haM.1).mpr hlt))
              have h1 := mul_lt_mul_of_pos_left hlt' hμpos
              rw [mul_neg, mul_inv_cancel₀ hμpos.ne'] at h1
              linarith

/-! ### Behavior on the branch cut: one-sided limits, `γ_B'`, `γ_B'' < 0`, saddle points -/

/-- The finite set of right-scattered points `t ∈ [0, L) ∩ T` with `1 + μ(t) * x < 0`. -/
noncomputable def negCutFinset (x : ℝ) : Finset P.rsIco :=
  open scoped Classical in
  if hx : x < 0 then
    (let hfin : ({t : P.rsIco | 1 + P.T.μ t * x < 0}).Finite := by
      have hsub : Subtype.val '' {t : P.rsIco | 1 + P.T.μ t * x < 0} ⊆
          {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ (-x)⁻¹ ≤ P.T.μ t} := by
        rintro _ ⟨t, ht, rfl⟩
        have ht' : 1 + P.T.μ t * x < 0 := ht
        refine ⟨t.2.1, t.2.2.1, ?_⟩
        rw [inv_le_iff_one_le_mul₀' (neg_pos.mpr hx)]
        linarith
      exact Set.Finite.of_finite_image ((P.finite_Ico_mu_ge (inv_pos.mpr (neg_pos.mpr hx))).subset
        hsub) (Subtype.val_injective.injOn)
    hfin.toFinset)
  else ∅

theorem mem_negCutFinset_iff {x : ℝ} (hx : x < 0) {t : P.rsIco} :
    t ∈ P.negCutFinset x ↔ 1 + P.T.μ t * x < 0 := by
  unfold negCutFinset
  simp only [hx, ↓reduceDIte, Set.Finite.mem_toFinset, mem_ofPred_eq]

/-- On `B \ {-1/μ_n}`, `ω_{B^c}(x) = (π / L) * (negCutFinset x).card > 0`. -/
theorem ergodicFreqOff_real_eq {x : ℝ} (hx : x ∈ P.puncturedCutReal) :
    P.ergodicFreqOff (x : ℂ) = (Real.pi / P.L) * (P.negCutFinset x).card := by
  obtain ⟨hmax, hxlt, _⟩ := P.mem_puncturedCutReal_iff.mp hx
  have hxneg : x < 0 := lt_trans hxlt (neg_lt_zero.mpr (inv_pos.mpr hmax))
  rw [P.ergodicFreqOff_eq_tsum (x : ℂ), Complex.ofReal_im, mul_zero, zero_add]
  have hterm : ∀ t : P.rsIco, (1 + (P.T.μ t : ℂ) * (x : ℂ)).arg =
      if t ∈ P.negCutFinset x then Real.pi else 0 := by
    intro t
    have hreal : 1 + (P.T.μ t : ℂ) * (x : ℂ) = ((1 + P.T.μ t * x : ℝ) : ℂ) := by push_cast; ring
    rw [hreal]
    split_ifs with hmem
    · exact Complex.arg_ofReal_of_neg ((P.mem_negCutFinset_iff hxneg).mp hmem)
    · exact Complex.arg_ofReal_of_nonneg (not_lt.mp ((P.mem_negCutFinset_iff hxneg).not.mp hmem))
  simp_rw [hterm]
  have hsum : ∑ t ∈ P.negCutFinset x, (if t ∈ P.negCutFinset x then Real.pi else 0) =
      ∑ _t ∈ P.negCutFinset x, Real.pi :=
    Finset.sum_congr rfl fun t ht ↦ by simp [ht]
  rw [tsum_eq_sum (s := P.negCutFinset x) (fun t ht ↦ by simp [ht]), hsum,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem ergodicFreqOff_real_pos {x : ℝ} (hx : x ∈ P.puncturedCutReal) :
    0 < P.ergodicFreqOff (x : ℂ) := by
  obtain ⟨hmax, hxlt, _⟩ := P.mem_puncturedCutReal_iff.mp hx
  have hxneg : x < 0 := lt_trans hxlt (neg_lt_zero.mpr (inv_pos.mpr hmax))
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax (P.muMax_pos_iff.mp hmax)
  have ht₀_rs : t₀ ∈ P.rsIco := ⟨ht₀T, ht₀Ico, ht₀mu.symm ▸ hmax⟩
  have hmem : (⟨t₀, ht₀_rs⟩ : P.rsIco) ∈ P.negCutFinset x := by
    rw [P.mem_negCutFinset_iff hxneg]
    have h1 := mul_lt_mul_of_pos_left hxlt hmax
    rw [mul_neg, mul_inv_cancel₀ hmax.ne'] at h1
    change 1 + P.T.μ t₀ * x < 0
    rw [ht₀mu]
    linarith
  rw [P.ergodicFreqOff_real_eq hx]
  have hcard : 0 < ((P.negCutFinset x).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  exact mul_pos (div_pos Real.pi_pos P.hL) hcard

/-- Exact positive difference in `γ` when moving vertically off the real axis:
`γ_{B^c}(x + i y) - γ_{B^c}(x) = (1 / (2 L)) * ∑' log(1 + (μ(t) y / (1 + μ(t) x))²)`. -/
theorem ergodicGrowthRateOff_add_mul_I_sub {x : ℝ} (hx : (x : ℂ) ∈ regressivePlane P.T) (y : ℝ) :
    P.ergodicGrowthRateOff ((x : ℂ) + Complex.I * (y : ℂ)) - P.ergodicGrowthRateOff (x : ℂ) =
      (2 * P.L)⁻¹ * ∑' t : P.rsIco,
        Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) := by
  rw [P.ergodicGrowthRateOff_eq_tsum, P.ergodicGrowthRateOff_eq_tsum]
  have hre : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp
  rw [hre, Complex.ofReal_re, add_sub_add_left_eq_sub, ← mul_sub,
    ← (P.summable_log_norm_rsIco _).tsum_sub (P.summable_log_norm_rsIco _)]
  have hterm : ∀ t : P.rsIco,
      Real.log ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ -
        Real.log ‖1 + (P.T.μ t : ℂ) * (x : ℂ)‖ =
      (1 / 2) * Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) := by
    intro t
    have hu_ne : 1 + P.T.μ t * x ≠ 0 := by
      intro h0
      exact hx t t.2.1 (by exact_mod_cast h0)
    have hnorm_x : ‖1 + (P.T.μ t : ℂ) * (x : ℂ)‖ = |1 + P.T.μ t * x| := by
      have heq : 1 + (P.T.μ t : ℂ) * (x : ℂ) = ((1 + P.T.μ t * x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_xy : ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
        (1 + P.T.μ t * x) ^ 2 + (P.T.μ t * y) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, add_zero,
        Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
      ring
    have hpos_x : 0 < |1 + P.T.μ t * x| := abs_pos.mpr hu_ne
    have hpos_xy : 0 < ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ := by
      have hsq_pos : 0 < ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 := by
        rw [hsq_xy]; positivity
      exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
    have hratio : ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 /
        |1 + P.T.μ t * x| ^ 2 = 1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2 := by
      rw [hsq_xy, sq_abs]
      field_simp [hu_ne]
    rw [hnorm_x, ← Real.log_div hpos_xy.ne' hpos_x.ne']
    have h2 : 2 * Real.log (‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ /
        |1 + P.T.μ t * x|) = Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) := by
      rw [← hratio, ← div_pow, Real.log_pow]
      push_cast
      rfl
    linarith
  simp_rw [hterm]
  rw [tsum_mul_left]
  ring

/-- Moving vertically off a regressive real point strictly increases `γ` when `P` has scattered
points. -/
theorem ergodicGrowthRateOff_lt_add_mul_I (hsc : P.HasScattered) {x : ℝ}
    (hx : (x : ℂ) ∈ regressivePlane P.T) {y : ℝ} (hy : y ≠ 0) :
    P.ergodicGrowthRateOff (x : ℂ) < P.ergodicGrowthRateOff ((x : ℂ) + Complex.I * (y : ℂ)) := by
  have hsub := P.ergodicGrowthRateOff_add_mul_I_sub hx y
  suffices 0 < ∑' t : P.rsIco, Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) by
    have : 0 < (2 * P.L)⁻¹ * ∑' t : P.rsIco,
        Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) :=
      mul_pos (inv_pos.mpr (by linarith [P.hL])) this
    linarith
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
  have hmax : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
  let u₀ : P.rsIco := ⟨t₀, ht₀T, ht₀Ico, ht₀mu.symm ▸ hmax⟩
  have hsumm : Summable (fun t : P.rsIco ↦
      Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2)) := by
    have h1 := (P.summable_log_norm_rsIco ((x : ℂ) + Complex.I * (y : ℂ))).sub
      (P.summable_log_norm_rsIco (x : ℂ))
    have h2 := h1.mul_left 2
    refine h2.congr fun t ↦ ?_
    have hu_ne : 1 + P.T.μ t * x ≠ 0 := fun h0 ↦ hx t t.2.1 (by exact_mod_cast h0)
    have hnorm_x : ‖1 + (P.T.μ t : ℂ) * (x : ℂ)‖ = |1 + P.T.μ t * x| := by
      have heq : 1 + (P.T.μ t : ℂ) * (x : ℂ) = ((1 + P.T.μ t * x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_xy : ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
        (1 + P.T.μ t * x) ^ 2 + (P.T.μ t * y) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, add_zero,
        Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
      ring
    have hpos_x : 0 < |1 + P.T.μ t * x| := abs_pos.mpr hu_ne
    have hpos_xy : 0 < ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ := by
      have hsq_pos : 0 < ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 := by
        rw [hsq_xy]; positivity
      exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
        rw [← h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
    have hratio : ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 /
        |1 + P.T.μ t * x| ^ 2 = 1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2 := by
      rw [hsq_xy, sq_abs]; field_simp [hu_ne]
    rw [hnorm_x, ← Real.log_div hpos_xy.ne' hpos_x.ne', ← hratio, ← div_pow, Real.log_pow]
    push_cast; rfl
  have hpos₀ : 0 < Real.log (1 + (P.T.μ u₀ * y / (1 + P.T.μ u₀ * x)) ^ 2) := by
    refine Real.log_pos ?_
    have hu₀_ne : 1 + P.T.μ u₀ * x ≠ 0 := fun h0 ↦ hx u₀.1 u₀.2.1 (by exact_mod_cast h0)
    have hsq_pos : 0 < (P.T.μ u₀ * y / (1 + P.T.μ u₀ * x)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero u₀.2.2.2.ne' hy) hu₀_ne)
    linarith
  have hle : Real.log (1 + (P.T.μ u₀ * y / (1 + P.T.μ u₀ * x)) ^ 2) ≤
      ∑' t : P.rsIco, Real.log (1 + (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2) :=
    hsumm.le_tsum u₀ fun t _ ↦
      Real.log_nonneg (by have : 0 ≤ (P.T.μ t * y / (1 + P.T.μ t * x)) ^ 2 := sq_nonneg _; linarith)
  exact lt_of_lt_of_le hpos₀ hle

/-- Elementary upper bound: for `u > 0` and `v > 0`, `arg(u + i v) ≤ (π / 2) * (v / u)`. -/
private theorem arg_add_mul_I_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((u : ℂ) + Complex.I * (v : ℂ)).arg ≤ (Real.pi / 2) * (v / u) := by
  set z : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  have hre : z.re = u := by simp [z]
  have him : z.im = v := by simp [z]
  have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr (by rw [him]; exact hv.le)
  have harg_le : z.arg ≤ Real.pi / 2 := by
    rw [Complex.arg]
    simp only [hre, hu.le, ↓reduceIte]
    exact Real.arcsin_le_pi_div_two _
  have hsin := Real.mul_le_sin harg_nn harg_le
  have hsin_eq : Real.sin z.arg = v / ‖z‖ := by
    rw [Complex.sin_arg, him]
  rw [hsin_eq] at hsin
  have hnorm_ge : u ≤ ‖z‖ := hre ▸ Complex.re_le_norm z
  have hdiv_le : v / ‖z‖ ≤ v / u := div_le_div_of_nonneg_left hv.le hu hnorm_ge
  have h1 : 2 / Real.pi * z.arg ≤ v / u := hsin.trans hdiv_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hpi.le zero_le_two)
  have hcancel : Real.pi / 2 * (2 / Real.pi * z.arg) = z.arg := by field_simp [hpi.ne']
  rwa [hcancel] at h2

/-- **Theorem 3.5 (Upper one-sided limit onto `B \ {-1/μ_n}`)**:
as `y → 0⁺`, `ξ̄_{B^c}(x + i y) → γ_{B^c}(x) + i * ω_{B^c}(x)`. -/
theorem tendsto_ergodicCylinderOff_nhdsGT_zero {x : ℝ} (hx : x ∈ P.puncturedCutReal) :
    Tendsto (fun y : ℝ ↦ P.ergodicCylinderOff ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((P.ergodicGrowthRateOff (x : ℂ) : ℂ) + Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ))) := by
  have hx_reg : (x : ℂ) ∈ regressivePlane P.T := hx.2
  obtain ⟨hmax, hxlt, hreg⟩ := P.mem_puncturedCutReal_iff.mp hx
  have hxneg : x < 0 := lt_trans hxlt (neg_lt_zero.mpr (inv_pos.mpr hmax))
  obtain ⟨δ, hδ, hge⟩ := P.exists_norm_one_add_mu_ge_of_regressive hx_reg
  -- Real part limit: follows immediately from continuity of `γ_{B^c}` at `x`!
  have hre_lim : Tendsto (fun y : ℝ ↦ P.ergodicGrowthRateOff ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (P.ergodicGrowthRateOff (x : ℂ))) := by
    have hcont := (P.continuousOn_ergodicGrowthRateOff (x : ℂ) hx_reg).continuousAt
      (P.isOpen_regressivePlane.mem_nhds hx_reg)
    have hpath : Tendsto (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have hc : Continuous (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ)) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    exact (hcont.tendsto.comp hpath).mono_left nhdsWithin_le_nhds
  -- Imaginary part limit: split `P.rsIco` into finite `negCutFinset x` and positive tail!
  have him_lim : Tendsto (fun y : ℝ ↦ P.ergodicFreqOff ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (P.ergodicFreqOff (x : ℂ))) := by
    let F : Finset P.rsIco := P.negCutFinset x
    -- Finite sum over `F` tends to `(π / L) * F.card = ω_{B^c}(x)`.
    have hF_lim : Tendsto (fun y : ℝ ↦
        P.L⁻¹ * ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg)
        (𝓝[>] (0 : ℝ)) (𝓝 (P.ergodicFreqOff (x : ℂ))) := by
      rw [P.ergodicFreqOff_real_eq hx]
      have hsum_each : ∀ t ∈ F, Tendsto (fun y : ℝ ↦
          (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg)
          (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
        intro t ht
        have hu_neg : 1 + P.T.μ t * x < 0 := (P.mem_negCutFinset_iff hxneg).mp ht
        have hlim_ratio : Tendsto (fun y : ℝ ↦
            -(P.T.μ t * y) / ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖)
            (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          have hnum : Tendsto (fun y : ℝ ↦ -(P.T.μ t * y)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            have hc : Continuous (fun y : ℝ ↦ -(P.T.μ t * y)) := by fun_prop
            simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          have hnorm_lim : Tendsto (fun y : ℝ ↦
              ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖)
              (𝓝[>] (0 : ℝ)) (𝓝 (-(1 + P.T.μ t * x))) := by
            have hcont : Continuous (fun y : ℝ ↦
                ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖) := by fun_prop
            have h0 : ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * ((0 : ℝ) : ℂ))‖ =
                -(1 + P.T.μ t * x) := by
              have heq : 1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
                  ((1 + P.T.μ t * x : ℝ) : ℂ) := by push_cast; ring
              rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu_neg]
            exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
          have hdiv := hnum.div hnorm_lim (neg_pos.mpr hu_neg).ne'
          rw [zero_div] at hdiv
          exact hdiv
        have harcsin : Tendsto (fun y : ℝ ↦
            Real.arcsin (-(P.T.μ t * y) /
              ‖1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))‖) + Real.pi)
            (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
          simpa [Real.arcsin_zero] using
            ((Real.continuous_arcsin.tendsto 0).comp hlim_ratio).add_const Real.pi
        refine harcsin.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [Complex.arg]
        have hre_neg : ¬0 ≤ (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).re := by
          have : (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).re = 1 + P.T.μ t * x := by
            simp
          rw [this]; exact not_le.mpr hu_neg
        have him_nn : 0 ≤ (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).im := by
          simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, zero_add]
          exact mul_nonneg (P.T.mu_nonneg t) hy.le
        have hneg_im : (-(1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))).im =
            -(P.T.μ t * y) := by simp
        simp only [hre_neg, him_nn, ↓reduceIte, hneg_im]
      have hfin_gen : ∀ s : Finset P.rsIco,
          (∀ t ∈ s, Tendsto (fun y : ℝ ↦
              (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg)
            (𝓝[>] (0 : ℝ)) (𝓝 Real.pi)) →
          Tendsto (fun y : ℝ ↦
              ∑ t ∈ s, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg)
            (𝓝[>] (0 : ℝ)) (𝓝 (∑ _t ∈ s, Real.pi)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          have h2 := ih (fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))
          simpa only [Finset.sum_insert ha] using h1.add h2
      have hfin := hfin_gen F hsum_each
      have hmul := hfin.const_mul P.L⁻¹
      simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_comm P.L⁻¹,
        mul_assoc, mul_left_comm] using hmul
    -- Remainder `ω_{B^c}(x + iy) - (1/L) ∑_{t ∈ F} arg(...)` is squeezed in `[0, (p₀ + π/(2δ)) y]`.
    have hrem_lim : Tendsto (fun y : ℝ ↦
        P.ergodicFreqOff ((x : ℂ) + Complex.I * (y : ℂ)) -
          P.L⁻¹ * ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hupper : Tendsto (fun y : ℝ ↦ (P.contDensity + Real.pi / (2 * δ)) * y)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun y : ℝ ↦ (P.contDensity + Real.pi / (2 * δ)) * y) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [P.ergodicFreqOff_eq_tsum]
        have him_z : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
        rw [him_z]
        have hsplit := (P.summable_arg_rsIco ((x : ℂ) + Complex.I * (y : ℂ))).sum_add_tsum_compl
          (s := F)
        have hdiff : P.contDensity * y +
            P.L⁻¹ * ∑' t : P.rsIco, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg -
            P.L⁻¹ * ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg =
            P.contDensity * y + P.L⁻¹ * ∑' t : ↥(Fᶜ : Set P.rsIco),
              (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg := by
          rw [← hsplit]; ring
        rw [hdiff]
        refine add_nonneg (mul_nonneg P.contDensity_nonneg hy.le)
          (mul_nonneg (inv_nonneg.mpr P.hL.le) (tsum_nonneg fun t ↦ ?_))
        exact Complex.arg_nonneg_iff.mpr (by simp [mul_nonneg (P.T.mu_nonneg t.1) hy.le])
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [P.ergodicFreqOff_eq_tsum]
        have him_z : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
        rw [him_z]
        have hsumm := P.summable_arg_rsIco ((x : ℂ) + Complex.I * (y : ℂ))
        have hsplit := hsumm.sum_add_tsum_compl (s := F)
        have hdiff : P.contDensity * y +
            P.L⁻¹ * ∑' t : P.rsIco, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg -
            P.L⁻¹ * ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg =
            P.contDensity * y + P.L⁻¹ * ∑' t : ↥(Fᶜ : Set P.rsIco),
              (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg := by
          rw [← hsplit]; ring
        rw [hdiff]
        have hbound_compl : ∀ t : ↥(Fᶜ : Set P.rsIco),
            (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg ≤
              (Real.pi / (2 * δ) * y) * P.T.μ t.1 := by
          intro t
          have htnot : t.1 ∉ F := t.2
          have hu_nn : 0 ≤ 1 + P.T.μ t.1 * x :=
            not_lt.mp ((P.mem_negCutFinset_iff hxneg).not.mp htnot)
          have hu_pos : 0 < 1 + P.T.μ t.1 * x := lt_of_le_of_ne hu_nn (Ne.symm (hreg t.1 t.1.2.1))
          have hu_ge : δ ≤ 1 + P.T.μ t.1 * x := by
            have h1 := hge t.1 t.1.2.1
            have heq : 1 + (P.T.μ t.1 : ℂ) * (x : ℂ) = ((1 + P.T.μ t.1 * x : ℝ) : ℂ) := by
              push_cast; ring
            rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos] at h1
            exact h1
          have hz_eq : 1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) =
              ((1 + P.T.μ t.1 * x : ℝ) : ℂ) + Complex.I * ((P.T.μ t.1 * y : ℝ) : ℂ) := by
            push_cast; ring
          rw [hz_eq]
          calc (((1 + P.T.μ t.1 * x : ℝ) : ℂ) + Complex.I * ((P.T.μ t.1 * y : ℝ) : ℂ)).arg
              ≤ (Real.pi / 2) * (P.T.μ t.1 * y / (1 + P.T.μ t.1 * x)) :=
                arg_add_mul_I_le hu_pos (mul_pos t.1.2.2.2 hy)
            _ ≤ (Real.pi / 2) * (P.T.μ t.1 * y / δ) := by
                have hnn : 0 ≤ P.T.μ t.1 * y := mul_nonneg (P.T.mu_nonneg t.1) hy.le
                gcongr
            _ = (Real.pi / (2 * δ) * y) * P.T.μ t.1 := by ring
        have hsumm_c : Summable (fun t : ↥(Fᶜ : Set P.rsIco) ↦
            (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg) :=
          hsumm.subtype _
        have hsumm_b : Summable (fun t : ↥(Fᶜ : Set P.rsIco) ↦
            (Real.pi / (2 * δ) * y) * P.T.μ t.1) :=
          (P.summable_mu_rsIco.subtype _).mul_left _
        have htsum_le : ∑' t : ↥(Fᶜ : Set P.rsIco),
            (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg ≤
            (Real.pi / (2 * δ) * y) * P.L := by
          refine (hsumm_c.tsum_le_tsum hbound_compl hsumm_b).trans ?_
          rw [tsum_mul_left]
          have hsub_le : ∑' t : ↥(Fᶜ : Set P.rsIco), P.T.μ t.1 ≤ ∑' t : P.rsIco, P.T.μ t :=
            Summable.tsum_subtype_le (fun t : P.rsIco ↦ P.T.μ t) (Fᶜ : Set P.rsIco)
              (fun t ↦ P.T.mu_nonneg t) P.summable_mu_rsIco
          exact mul_le_mul_of_nonneg_left (hsub_le.trans P.tsum_mu_rsIco_le) (by positivity)
        have hmul_le : P.L⁻¹ * ∑' t : ↥(Fᶜ : Set P.rsIco),
            (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg ≤
            Real.pi / (2 * δ) * y := by
          calc P.L⁻¹ * ∑' t : ↥(Fᶜ : Set P.rsIco),
                (1 + (P.T.μ t.1 : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).arg
              ≤ P.L⁻¹ * ((Real.pi / (2 * δ) * y) * P.L) :=
                mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr P.hL.le)
            _ = Real.pi / (2 * δ) * y := by field_simp [P.hL.ne']
        linarith
    have hsum_lim := hF_lim.add hrem_lim
    simpa only [add_zero, add_sub_cancel] using hsum_lim
  have hcomb := (Complex.continuous_ofReal.tendsto _).comp hre_lim |>.add
    (((Complex.continuous_ofReal.tendsto _).comp him_lim).const_mul Complex.I)
  refine hcomb.congr fun y ↦ (P.ergodicCylinderOff_eq _).symm

/-- **Theorem 3.5 (Lower one-sided limit onto `B \ {-1/μ_n}`)**:
as `y → 0⁻`, `ξ̄_{B^c}(x + i y) → γ_{B^c}(x) - i * ω_{B^c}(x)`. -/
theorem tendsto_ergodicCylinderOff_nhdsLT_zero {x : ℝ} (hx : x ∈ P.puncturedCutReal) :
    Tendsto (fun y : ℝ ↦ P.ergodicCylinderOff ((x : ℂ) + Complex.I * (y : ℂ)))
      (𝓝[<] (0 : ℝ))
      (𝓝 ((P.ergodicGrowthRateOff (x : ℂ) : ℂ) - Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ))) := by
  have hgt := P.tendsto_ergodicCylinderOff_nhdsGT_zero hx
  have hconj := (Complex.continuous_conj.tendsto _).comp hgt
  have hneg_map : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    exact neg_pos.mpr hy
  have hcomp := hconj.comp hneg_map
  have hval : starRingEnd ℂ ((P.ergodicGrowthRateOff (x : ℂ) : ℂ) +
      Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ)) =
      (P.ergodicGrowthRateOff (x : ℂ) : ℂ) - Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ) := by
    simp [sub_eq_add_neg]
  rw [hval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
  have hmem : (x : ℂ) + Complex.I * ((-y : ℝ) : ℂ) ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with h
    · have him : ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)).im = -y := by simp
      linarith [hB.1]
    · exact hB
  dsimp only [Function.comp_apply]
  rw [← P.ergodicCylinderOff_conj hmem]
  congr 1
  apply Complex.ext <;> simp

/-! ### Derivatives `γ_B'(x)` and `γ_B''(x) < 0` along `ℝ ∩ ℂ_{μ(T)}` -/

/-- The real derivative `γ_B'(x) = (1 / L) ∫_0^L (1 + μ(τ) x)⁻¹ Δτ`. -/
noncomputable def gammaDeriv (x : ℝ) : ℝ :=
  P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) 0 P.L

/-- The real second derivative `γ_B''(x) = -(1 / L) ∫_0^L μ(τ) / (1 + μ(τ) x)² Δτ`. -/
noncomputable def gammaDeriv2 (x : ℝ) : ℝ :=
  -(P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ P.T.μ τ / (1 + P.T.μ τ * x) ^ 2) 0 P.L)

/-- Helper: `τ ↦ (1 + μ(τ) x)⁻¹` is rd-continuous on `P.T` for every `x : ℝ`
(since `μ(s) → 0` at every right-dense point and from the left at every left-dense point). -/
theorem isRdContinuous_inv_one_add_mu_mul_real (x : ℝ) :
    P.T.IsRdContinuous (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) := by
  refine ⟨fun t ht hσ ↦ ?_, fun t hld ↦ ?_⟩
  · have hμ0 : P.T.μ t = 0 := by unfold TimeScale.μ; linarith
    have hcont_mu : ContinuousWithinAt P.T.μ (P.T : Set ℝ) t := P.T.isRdContinuous_mu.1 t ht hσ
    have hlin : ContinuousWithinAt (fun s ↦ 1 + P.T.μ s * x) (P.T : Set ℝ) t :=
      continuousWithinAt_const.add (hcont_mu.mul continuousWithinAt_const)
    exact hlin.inv₀ (by simp [hμ0])
  · have hlim_mu : Tendsto P.T.μ (𝓝[(P.T : Set ℝ) ∩ Iio t] t) (𝓝 0) :=
      P.T.tendsto_mu_left_zero hld
    refine ⟨1, ?_⟩
    have hlin : Tendsto (fun s ↦ 1 + P.T.μ s * x) (𝓝[(P.T : Set ℝ) ∩ Iio t] t) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hlim_mu.mul_const x)
    simpa using hlin.inv₀ one_ne_zero

theorem isRdContinuous_mu_div_sq_real {x : ℝ} (_hx : (x : ℂ) ∈ regressivePlane P.T) :
    P.T.IsRdContinuous (fun τ ↦ P.T.μ τ / (1 + P.T.μ τ * x) ^ 2) := by
  have h1 := P.isRdContinuous_inv_one_add_mu_mul_real x
  have h2 := P.T.isRdContinuous_mu.mul (h1.mul h1)
  have hpt : ∀ s : ℝ, P.T.μ s * ((1 + P.T.μ s * x)⁻¹ * (1 + P.T.μ s * x)⁻¹) =
      P.T.μ s / (1 + P.T.μ s * x) ^ 2 := by
    intro s; rw [← mul_inv, ← sq, div_eq_mul_inv]
  refine ⟨fun t ht hσ ↦ ?_, fun t hld ↦ ?_⟩
  · exact (h2.1 t ht hσ).congr (fun s _ ↦ (hpt s).symm) (hpt t).symm
  · obtain ⟨L, hL⟩ := h2.2 t hld
    exact ⟨L, hL.congr hpt⟩

theorem gammaDeriv_eq_tsum {x : ℝ} (_hx : (x : ℂ) ∈ regressivePlane P.T) :
    P.gammaDeriv x = P.contDensity + P.L⁻¹ * ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * x) := by
  have hint := (P.isRdContinuous_inv_one_add_mu_mul_real x).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun h ↦ (1 + h * x)⁻¹) hint
  unfold gammaDeriv contDensity
  rw [h, smul_eq_mul, zero_mul, add_zero, inv_one, mul_one, mul_add, div_eq_inv_mul]
  congr 1

theorem gammaDeriv2_eq_tsum {x : ℝ} (hx : (x : ℂ) ∈ regressivePlane P.T) :
    P.gammaDeriv2 x = -(P.L⁻¹ * ∑' t : P.rsIco, (P.T.μ t / (1 + P.T.μ t * x)) ^ 2) := by
  have hint := (P.isRdContinuous_mu_div_sq_real hx).integrableOn_Ico P.zero_mem P.L_mem
  have h := P.deltaIntegral_comp_mu_eq (g := fun h ↦ h / (1 + h * x) ^ 2) hint
  unfold gammaDeriv2
  rw [h, smul_eq_mul, zero_div, mul_zero, zero_add]
  congr 2
  refine tsum_congr fun t ↦ by rw [smul_eq_mul, div_pow, mul_div_assoc', ← sq]

/-- First derivative of `x ↦ γ_{B^c}(x)` at any real regressive point `x₀`. -/
theorem hasDerivAt_ergodicGrowthRateOff_real {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ regressivePlane P.T) :
    HasDerivAt (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ)) (P.gammaDeriv x₀) x₀ := by
  obtain ⟨r, hr, c, hc, hball⟩ := P.exists_ball_norm_one_add_mu_ge_of_regressive hx₀
  let μ : Measure ℝ := P.T.deltaMeasure.restrict (Ico 0 P.L)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, P.T.deltaMeasure_Ico P.zero_mem P.L_mem, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hreal_ge : ∀ x ∈ Metric.ball x₀ r, ∀ τ ∈ P.T, c ≤ |1 + P.T.μ τ * x| := by
    intro x hx τ hτ
    have hxC : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx
    have h1 := hball (x : ℂ) hxC τ hτ
    have heq : 1 + (P.T.μ τ : ℂ) * (x : ℂ) = ((1 + P.T.μ τ * x : ℝ) : ℂ) := by push_cast; ring
    rwa [heq, Complex.norm_real, Real.norm_eq_abs] at h1
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (x : ℝ) τ ↦ hilgerGrowthRate (P.T.μ τ) (x : ℂ))
    (F' := fun (x : ℝ) τ ↦ (1 + P.T.μ τ * x)⁻¹)
    (s := Metric.ball x₀ r) (x₀ := x₀) (bound := fun _ ↦ c⁻¹)
    (Metric.ball_mem_nhds x₀ hr)
    (Eventually.of_forall fun x ↦
      (((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T (x : ℂ))).comp_continuous
        Complex.continuous_re).integrableOn_Ico P.zero_mem P.L_mem).aestronglyMeasurable)
    (((P.T.isRdContinuous_cylinder (isRdContinuous_const P.T (x₀ : ℂ))).comp_continuous
      Complex.continuous_re).integrableOn_Ico P.zero_mem P.L_mem)
    ((P.isRdContinuous_inv_one_add_mu_mul_real x₀).integrableOn_Ico
      P.zero_mem P.L_mem).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ x hx
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hc (hreal_ge x hx τ hτ))
    (integrable_const c⁻¹)
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ x hx
      rcases eq_or_lt_of_le (P.T.mu_nonneg τ) with hμ0 | hμpos
      · have hfun : (fun s : ℝ ↦ hilgerGrowthRate (P.T.μ τ) (s : ℂ)) = id := by
          ext s; rw [← hμ0, hilgerGrowthRate_zero, Complex.ofReal_re]; rfl
        rw [hfun, ← hμ0, zero_mul, add_zero, inv_one]
        exact hasDerivAt_id x
      · have hne : 1 + P.T.μ τ * x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc (hreal_ge x hx τ hτ))
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + P.T.μ τ * s) (P.T.μ τ) x := by
          simpa using ((hasDerivAt_id x).const_mul (P.T.μ τ)).const_add 1
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + P.T.μ τ * s))
            (P.T.μ τ / (1 + P.T.μ τ * x)) x := hlin.log hne
        have hdiv := hlog.div_const (P.T.μ τ)
        have hval : P.T.μ τ / (1 + P.T.μ τ * x) / P.T.μ τ = (1 + P.T.μ τ * x)⁻¹ := by
          field_simp [hμpos.ne', hne]
        rw [hval] at hdiv
        refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [hilgerGrowthRate_of_ne_zero hμpos.ne']
        have heq : 1 + (P.T.μ τ : ℂ) * (s : ℂ) = ((1 + P.T.μ τ * s : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, Real.log_abs])
  have hderiv_int : HasDerivAt
      (fun x : ℝ ↦ P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) (x : ℂ)) 0 P.L)
      (P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x₀)⁻¹) 0 P.L) x₀ := by
    have hfun : (fun x : ℝ ↦ P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) (x : ℂ)) 0 P.L) =
        fun x : ℝ ↦ ∫ τ, hilgerGrowthRate (P.T.μ τ) (x : ℂ) ∂μ :=
      funext fun x ↦ P.T.deltaIntegral_of_le _ P.hL.le
    have hval : P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x₀)⁻¹) 0 P.L =
        ∫ τ, (1 + P.T.μ τ * x₀)⁻¹ ∂μ := P.T.deltaIntegral_of_le _ P.hL.le
    rw [hfun, hval]
    exact hkey.2
  exact hderiv_int.const_mul P.L⁻¹

/-- Second derivative of `x ↦ γ_{B^c}(x)` at any real regressive point `x₀`. -/
theorem hasDerivAt_gammaDeriv {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ regressivePlane P.T) :
    HasDerivAt P.gammaDeriv (P.gammaDeriv2 x₀) x₀ := by
  obtain ⟨r, hr, c, hc, hball⟩ := P.exists_ball_norm_one_add_mu_ge_of_regressive hx₀
  let μ : Measure ℝ := P.T.deltaMeasure.restrict (Ico 0 P.L)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, P.T.deltaMeasure_Ico P.zero_mem P.L_mem, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hreal_ge : ∀ x ∈ Metric.ball x₀ r, ∀ τ ∈ P.T, c ≤ |1 + P.T.μ τ * x| := by
    intro x hx τ hτ
    have hxC : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx
    have h1 := hball (x : ℂ) hxC τ hτ
    have heq : 1 + (P.T.μ τ : ℂ) * (x : ℂ) = ((1 + P.T.μ τ * x : ℝ) : ℂ) := by push_cast; ring
    rwa [heq, Complex.norm_real, Real.norm_eq_abs] at h1
  have hmeas_ball : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) μ :=
    Eventually.of_forall fun x ↦
      ((P.isRdContinuous_inv_one_add_mu_mul_real x).integrableOn_Ico
        P.zero_mem P.L_mem).aestronglyMeasurable
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (x : ℝ) τ ↦ (1 + P.T.μ τ * x)⁻¹)
    (F' := fun (x : ℝ) τ ↦ -(P.T.μ τ / (1 + P.T.μ τ * x) ^ 2))
    (s := Metric.ball x₀ r) (x₀ := x₀) (bound := fun _ ↦ P.muMax / c ^ 2)
    (Metric.ball_mem_nhds x₀ hr)
    hmeas_ball
    ((P.isRdContinuous_inv_one_add_mu_mul_real x₀).integrableOn_Ico P.zero_mem P.L_mem)
    (((P.isRdContinuous_mu_div_sq_real hx₀).integrableOn_Ico
      P.zero_mem P.L_mem).neg).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ x hx
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (P.T.mu_nonneg τ),
        abs_pow]
      have hsq_le : c ^ 2 ≤ |1 + P.T.μ τ * x| ^ 2 :=
        sq_le_sq' (by linarith [hreal_ge x hx τ hτ]) (hreal_ge x hx τ hτ)
      exact div_le_div₀ P.muMax_nonneg (P.mu_le_muMax hτ) (sq_pos_of_pos hc) hsq_le)
    (integrable_const (P.muMax / c ^ 2))
    (by
      filter_upwards [ae_restrict_of_ae P.T.ae_mem_deltaMeasure] with τ hτ x hx
      have hne : 1 + P.T.μ τ * x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc (hreal_ge x hx τ hτ))
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + P.T.μ τ * s) (P.T.μ τ) x := by
        simpa using ((hasDerivAt_id x).const_mul (P.T.μ τ)).const_add 1
      have hinv := hlin.inv hne
      rw [neg_div] at hinv
      exact hinv)
  have hderiv_int : HasDerivAt
      (fun x : ℝ ↦ P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) 0 P.L)
      (-P.T.deltaIntegral (fun τ ↦ P.T.μ τ / (1 + P.T.μ τ * x₀) ^ 2) 0 P.L) x₀ := by
    have hfun : (fun x : ℝ ↦ P.T.deltaIntegral (fun τ ↦ (1 + P.T.μ τ * x)⁻¹) 0 P.L) =
        fun x : ℝ ↦ ∫ τ, (1 + P.T.μ τ * x)⁻¹ ∂μ :=
      funext fun x ↦ P.T.deltaIntegral_of_le _ P.hL.le
    have hval : -P.T.deltaIntegral (fun τ ↦ P.T.μ τ / (1 + P.T.μ τ * x₀) ^ 2) 0 P.L =
        ∫ τ, -(P.T.μ τ / (1 + P.T.μ τ * x₀) ^ 2) ∂μ := by
      rw [P.T.deltaIntegral_of_le _ P.hL.le, integral_neg]
    rw [hfun, hval]
    exact hkey.2
  have hmul := hderiv_int.const_mul P.L⁻¹
  have hval2 : P.L⁻¹ * -P.T.deltaIntegral (fun τ ↦ P.T.μ τ / (1 + P.T.μ τ * x₀) ^ 2) 0 P.L =
      P.gammaDeriv2 x₀ := by
    unfold gammaDeriv2; ring
  rw [hval2] at hmul
  exact hmul

/-- Whenever `P` has scattered points, `γ_B''(x) < 0` at every real regressive point `x`. -/
theorem gammaDeriv2_neg (hsc : P.HasScattered) {x : ℝ} (hx : (x : ℂ) ∈ regressivePlane P.T) :
    P.gammaDeriv2 x < 0 := by
  unfold gammaDeriv2
  refine neg_lt_zero.mpr (mul_pos (inv_pos.mpr P.hL) ?_)
  obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
  have hmax : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
  have hμ₀ : 0 < P.T.μ t₀ := ht₀mu.symm ▸ hmax
  have hne : 1 + P.T.μ t₀ * x ≠ 0 := fun h0 ↦ hx t₀ ht₀T (by exact_mod_cast h0)
  have hpos : 0 < P.T.μ t₀ * (P.T.μ t₀ / (1 + P.T.μ t₀ * x) ^ 2) :=
    mul_pos hμ₀ (div_pos hμ₀ (sq_pos_of_ne_zero hne))
  exact lt_of_lt_of_le hpos (P.le_deltaIntegral_of_nonneg (P.isRdContinuous_mu_div_sq_real hx)
    (fun τ _ _ ↦ div_nonneg (P.T.mu_nonneg τ) (sq_nonneg _)) ht₀T ht₀Ico)

/-- On any interval `J` of real regressive points, `γ_B'` is strictly decreasing when `P` has
scattered points. -/
theorem strictAntiOn_gammaDeriv (hsc : P.HasScattered) {J : Set ℝ} (hJ : Convex ℝ J)
    (hJreg : ∀ x ∈ J, (x : ℂ) ∈ regressivePlane P.T) :
    StrictAntiOn P.gammaDeriv J := by
  refine strictAntiOn_of_deriv_neg hJ
    (fun x hx ↦ (P.hasDerivAt_gammaDeriv (hJreg x hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have hxJ : x ∈ J := interior_subset hx
  rw [(P.hasDerivAt_gammaDeriv (hJreg x hxJ)).deriv]
  exact P.gammaDeriv2_neg hsc (hJreg x hxJ)

/-- **Theorem 3.5 (Saddle points on `I_n`)**: for every `n` such that `μ_n` and `μ_{n+1}` exist,
there is a unique saddle point `α_n ∈ I_n = (-1/μ_{n+1}, -1/μ_n)` with `γ_B'(α_n) = 0`. -/
theorem existsUnique_saddlePoint_branchInterval {n : ℕ} {a b : ℝ}
    (ha : P.graininessAt n = some a) (hb : P.graininessAt (n + 1) = some b) :
    ∃! α ∈ P.branchInterval n, P.gammaDeriv α = 0 := by
  have haM : a ∈ P.distinctGraininesses := P.graininessAt_mem ha
  have hbM : b ∈ P.distinctGraininesses := P.graininessAt_mem hb
  have hstep := P.graininessAt_step ha hb
  have hsc : P.HasScattered := by
    obtain ⟨hapos, t, htT, rfl⟩ := haM
    exact ⟨t, htT, hapos⟩
  have hI_eq : P.branchInterval n = Ioo (-(b⁻¹)) (-(a⁻¹)) := by unfold branchInterval; rw [ha, hb]
  have hI_reg : ∀ x ∈ P.branchInterval n, (x : ℂ) ∈ regressivePlane P.T := fun x hx ↦ by
    have hmem : x ∈ P.puncturedCutReal :=
      P.puncturedCutReal_eq_leftmost_union_iUnion.symm ▸ Or.inr (mem_iUnion.mpr ⟨n, hx⟩)
    exact hmem.2
  have hanti : StrictAntiOn P.gammaDeriv (P.branchInterval n) :=
    P.strictAntiOn_gammaDeriv hsc (hI_eq ▸ convex_Ioo _ _) hI_reg
  have hlt_end : -(b⁻¹) < -(a⁻¹) :=
    neg_lt_neg ((inv_lt_inv₀ haM.1 hbM.1).mpr hstep.1)
  -- Find `x₁ ∈ I_n` with `γ_B'(x₁) > 0` (near `-1/b`) and `x₂ ∈ I_n` with `γ_B'(x₂) < 0`.
  have ⟨_, ta, htaT, hta_mu⟩ := haM
  obtain ⟨ra, hraIco, hraT, hra_mu⟩ := P.exists_mem_Ico_mu_eq htaT
  have hra_mu' : P.T.μ ra = a := hra_mu.trans hta_mu
  have ⟨_, tb, htbT, htb_mu⟩ := hbM
  obtain ⟨rb, hrbIco, hrbT, hrb_mu⟩ := P.exists_mem_Ico_mu_eq htbT
  have hrb_mu' : P.T.μ rb = b := hrb_mu.trans htb_mu
  have hpos_ex : ∃ x₁ ∈ P.branchInterval n, 0 < P.gammaDeriv x₁ := by
    -- Lower bound all negative terms uniformly on `(-(b⁻¹), (-(b⁻¹) + -(a⁻¹)) / 2]`:
    -- any `t ∈ rsIco` with `1 + μ(t) x < 0` has `μ(t) ≥ a`, so `|1 + μ(t) x| ≥ a * (-(a⁻¹) - mid)`.
    let mid : ℝ := (-(b⁻¹) + -(a⁻¹)) / 2
    have hmid1 : -(b⁻¹) < mid := by dsimp only [mid]; linarith
    have hmid2 : mid < -(a⁻¹) := by dsimp only [mid]; linarith
    have hgap_a : 0 < a * (-(a⁻¹) - mid) := mul_pos haM.1 (by linarith)
    let C : ℝ := P.L⁻¹ * (P.L / (a * (-(a⁻¹) - mid)))
    -- Pick `x₁ ∈ (-(b⁻¹), mid)` close enough to `-b⁻¹` that `L⁻¹ * b / (1 + b * x₁) > C`.
    let η : ℝ := min ((mid - -(b⁻¹)) / 2) (b / (2 * P.L * (C + 1) * b))
    have hη : 0 < η := lt_min (by linarith) (by positivity [P.hL, haM.1, hbM.1])
    let x₁ : ℝ := -(b⁻¹) + η
    have hx₁_mem : x₁ ∈ P.branchInterval n := by
      rw [hI_eq]
      have hη1 : η ≤ (mid - -(b⁻¹)) / 2 := min_le_left _ _
      exact ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
    refine ⟨x₁, hx₁_mem, ?_⟩
    rw [P.gammaDeriv_eq_tsum (hI_reg x₁ hx₁_mem)]
    have hsumm : Summable (fun t : P.rsIco ↦ P.T.μ t / (1 + P.T.μ t * x₁)) := by
      have hint := (P.isRdContinuous_inv_one_add_mu_mul_real x₁).integrableOn_Ico
        P.zero_mem P.L_mem
      refine (P.summable_mu_smul_of_integrableOn (g := fun h ↦ (1 + h * x₁)⁻¹) hint).congr ?_
      intro t; rw [smul_eq_mul, div_eq_mul_inv]
    let u_b : P.rsIco := ⟨rb, hrbT, hrbIco, hrb_mu'.symm ▸ hbM.1⟩
    -- Compare `∑' t, μ(t) / (1 + μ(t) x₁)` to the `u_b` term minus the bound on negative terms!
    have hterm_ge : ∀ t : P.rsIco,
        (if t = u_b then b / (1 + b * x₁) else -(P.T.μ t / (a * (-(a⁻¹) - mid)))) ≤
          P.T.μ t / (1 + P.T.μ t * x₁) := by
      intro t
      split_ifs with heq
      · subst heq; simp [u_b, hrb_mu']
      · by_cases hpos_d : 0 < 1 + P.T.μ t * x₁
        · exact (neg_nonpos.mpr (div_nonneg (P.T.mu_nonneg t) hgap_a.le)).trans
            (div_nonneg (P.T.mu_nonneg t) hpos_d.le)
        · have hneg_d : 1 + P.T.μ t * x₁ < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos_d) fun h0 ↦
              (hI_reg x₁ hx₁_mem) t t.2.1 (by exact_mod_cast h0)
          -- Since `x₁ > -(b⁻¹)`, `1 + μ(t) x₁ < 0` forces `μ(t) ≥ a`!
          have hμ_ge_a : a ≤ P.T.μ t := by
            by_contra hlt_a
            have hle_b : P.T.μ t ≤ b := hstep.2 _ ⟨t.2.2.2, t.1, t.2.1, rfl⟩ (not_le.mp hlt_a)
            have hx₁_gt : -(b⁻¹) < x₁ := (hI_eq ▸ hx₁_mem).1
            have h1 : -(P.T.μ t)⁻¹ < x₁ :=
              lt_of_le_of_lt (neg_le_neg ((inv_le_inv₀ hbM.1 t.2.2.2).mpr hle_b)) hx₁_gt
            have h2 := mul_lt_mul_of_pos_left h1 t.2.2.2
            rw [mul_neg, mul_inv_cancel₀ t.2.2.2.ne'] at h2
            linarith
          have hden_le : 1 + P.T.μ t * x₁ ≤ -(a * (-(a⁻¹) - mid)) := by
            have hx₁_le : x₁ ≤ mid := by
              dsimp only [x₁, η]
              linarith [min_le_left ((mid - -(b⁻¹)) / 2) (b / (2 * P.L * (C + 1) * b))]
            have h1 : P.T.μ t * x₁ ≤ P.T.μ t * mid :=
              mul_le_mul_of_nonneg_left hx₁_le t.2.2.2.le
            have hmid_neg : mid < 0 := lt_trans hmid2 (neg_lt_zero.mpr (inv_pos.mpr haM.1))
            have h2 : P.T.μ t * mid ≤ a * mid :=
              mul_le_mul_of_nonpos_right hμ_ge_a hmid_neg.le
            have h3 : 1 + a * mid = -(a * (-(a⁻¹) - mid)) := by
              field_simp [haM.1.ne']; ring
            linarith
          have habs_ge : a * (-(a⁻¹) - mid) ≤ -(1 + P.T.μ t * x₁) := by linarith
          have hdiv := div_le_div_of_nonneg_left (P.T.mu_nonneg t) hgap_a habs_ge
          rw [div_neg] at hdiv
          linarith
    have hsumm_lb : Summable (fun t : P.rsIco ↦
        if t = u_b then b / (1 + b * x₁) else -(P.T.μ t / (a * (-(a⁻¹) - mid)))) := by
      have hbase : Summable (fun t : P.rsIco ↦ -(P.T.μ t / (a * (-(a⁻¹) - mid)))) :=
        (P.summable_mu_rsIco.div_const _).neg
      refine hbase.congr_cofinite ?_
      have hmem : ({u_b}ᶜ : Set P.rsIco) ∈ Filter.cofinite :=
        Filter.mem_cofinite.mpr (by rw [compl_compl]; exact Set.finite_singleton u_b)
      filter_upwards [hmem] with t ht
      have hne : t ≠ u_b := ht
      simp [hne]
    have htsum_lb : b / (1 + b * x₁) - P.L / (a * (-(a⁻¹) - mid)) ≤
        ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * x₁) := by
      have h1 := hsumm_lb.tsum_le_tsum hterm_ge hsumm
      have h2 : ∑' t : P.rsIco,
            (if t = u_b then b / (1 + b * x₁) else -(P.T.μ t / (a * (-(a⁻¹) - mid)))) =
          b / (1 + b * x₁) + P.T.μ u_b / (a * (-(a⁻¹) - mid)) -
            (∑' t : P.rsIco, P.T.μ t) / (a * (-(a⁻¹) - mid)) := by
        have hdecomp : (fun t : P.rsIco ↦
            if t = u_b then b / (1 + b * x₁) else -(P.T.μ t / (a * (-(a⁻¹) - mid)))) =
            fun t : P.rsIco ↦ -(P.T.μ t / (a * (-(a⁻¹) - mid))) +
              if t = u_b then b / (1 + b * x₁) + P.T.μ u_b / (a * (-(a⁻¹) - mid)) else 0 := by
          ext t; split_ifs with h <;> [subst h; skip] <;> ring
        rw [hdecomp, Summable.tsum_add ((P.summable_mu_rsIco.div_const _).neg)
            (summable_of_ne_finset_zero (s := {u_b}) fun t ht ↦ by simp at ht; simp [ht]),
          tsum_neg, tsum_div_const, tsum_ite_eq]
        ring
      rw [h2] at h1
      have h3 : (∑' t : P.rsIco, P.T.μ t) / (a * (-(a⁻¹) - mid)) ≤
          P.L / (a * (-(a⁻¹) - mid)) :=
        div_le_div_of_nonneg_right P.tsum_mu_rsIco_le hgap_a.le
      have h4 : 0 ≤ P.T.μ u_b / (a * (-(a⁻¹) - mid)) :=
        div_nonneg (P.T.mu_nonneg u_b) hgap_a.le
      linarith
    have hbig : C < P.L⁻¹ * (b / (1 + b * x₁)) := by
      have hden_eq : 1 + b * x₁ = b * η := by
        dsimp only [x₁]; field_simp [hbM.1.ne']; ring
      have hη_le : η ≤ b / (2 * P.L * (C + 1) * b) := min_le_right _ _
      have hden_le : b * η ≤ b / (2 * P.L * (C + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hη_le hbM.1.le
        have h2 : b * (b / (2 * P.L * (C + 1) * b)) = b / (2 * P.L * (C + 1)) := by
          field_simp [hbM.1.ne', P.hL.ne']
        linarith
      have hden_pos : 0 < 1 + b * x₁ := by rw [hden_eq]; exact mul_pos hbM.1 hη
      have hdiv_ge : 2 * P.L * (C + 1) ≤ b / (1 + b * x₁) := by
        rw [le_div_iff₀ hden_pos, hden_eq]
        have hC1 : 0 < 2 * P.L * (C + 1) := by positivity [P.hL, hgap_a]
        have h1 := (le_div_iff₀ hC1).mp hden_le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge (inv_nonneg.mpr P.hL.le)
      have hsimp : P.L⁻¹ * (2 * P.L * (C + 1)) = 2 * (C + 1) := by field_simp [P.hL.ne']
      have hC_nn : 0 ≤ C := by positivity [P.hL, hgap_a]
      linarith
    have hmul_lb := mul_le_mul_of_nonneg_left htsum_lb (inv_nonneg.mpr P.hL.le)
    rw [mul_sub] at hmul_lb
    linarith [P.contDensity_nonneg]
  have hneg_ex : ∃ x₂ ∈ P.branchInterval n, P.gammaDeriv x₂ < 0 := by
    let mid : ℝ := (-(b⁻¹) + -(a⁻¹)) / 2
    have hmid1 : -(b⁻¹) < mid := by dsimp only [mid]; linarith
    have hmid2 : mid < -(a⁻¹) := by dsimp only [mid]; linarith
    have hgap_b : 0 < b * (mid - -(b⁻¹)) := mul_pos hbM.1 (by linarith)
    let D : ℝ := P.contDensity + P.L⁻¹ * (P.L / (b * (mid - -(b⁻¹))))
    let η : ℝ := min ((-(a⁻¹) - mid) / 2) (a / (2 * P.L * (D + 1) * a))
    have hη : 0 < η :=
      lt_min (by linarith) (by positivity [P.hL, haM.1, hbM.1, P.contDensity_nonneg])
    let x₂ : ℝ := -(a⁻¹) - η
    have hx₂_mem : x₂ ∈ P.branchInterval n := by
      rw [hI_eq]
      have hη1 : η ≤ (-(a⁻¹) - mid) / 2 := min_le_left _ _
      exact ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
    refine ⟨x₂, hx₂_mem, ?_⟩
    rw [P.gammaDeriv_eq_tsum (hI_reg x₂ hx₂_mem)]
    have hsumm : Summable (fun t : P.rsIco ↦ P.T.μ t / (1 + P.T.μ t * x₂)) := by
      have hint := (P.isRdContinuous_inv_one_add_mu_mul_real x₂).integrableOn_Ico
        P.zero_mem P.L_mem
      refine (P.summable_mu_smul_of_integrableOn (g := fun h ↦ (1 + h * x₂)⁻¹) hint).congr ?_
      intro t; rw [smul_eq_mul, div_eq_mul_inv]
    let u_a : P.rsIco := ⟨ra, hraT, hraIco, hra_mu'.symm ▸ haM.1⟩
    have hterm_le : ∀ t : P.rsIco,
        P.T.μ t / (1 + P.T.μ t * x₂) ≤
          if t = u_a then a / (1 + a * x₂) else P.T.μ t / (b * (mid - -(b⁻¹))) := by
      intro t
      split_ifs with heq
      · subst heq; simp [u_a, hra_mu']
      · by_cases hpos_d : 0 < 1 + P.T.μ t * x₂
        · -- Since `x₂ < -(a⁻¹)`, `1 + μ(t) x₂ > 0` forces `μ(t) ≤ b`!
          have hμ_le_b : P.T.μ t ≤ b := by
            refine hstep.2 _ ⟨t.2.2.2, t.1, t.2.1, rfl⟩ ?_
            by_contra hge
            have h1 : x₂ < -(P.T.μ t)⁻¹ :=
              lt_of_lt_of_le (hI_eq ▸ hx₂_mem).2
                (neg_le_neg ((inv_le_inv₀ t.2.2.2 haM.1).mpr (not_lt.mp hge)))
            have h2 := mul_lt_mul_of_pos_left h1 t.2.2.2
            rw [mul_neg, mul_inv_cancel₀ t.2.2.2.ne'] at h2
            linarith
          have hden_ge : b * (mid - -(b⁻¹)) ≤ 1 + P.T.μ t * x₂ := by
            have hx₂_ge : mid ≤ x₂ := by
              dsimp only [x₂, η]
              linarith [min_le_left ((-(a⁻¹) - mid) / 2) (a / (2 * P.L * (D + 1) * a))]
            have h1 : P.T.μ t * mid ≤ P.T.μ t * x₂ :=
              mul_le_mul_of_nonneg_left hx₂_ge t.2.2.2.le
            have hmid_neg : mid < 0 := lt_trans hmid2 (neg_lt_zero.mpr (inv_pos.mpr haM.1))
            have h2 : b * mid ≤ P.T.μ t * mid :=
              mul_le_mul_of_nonpos_right hμ_le_b hmid_neg.le
            have h3 : 1 + b * mid = b * (mid - -(b⁻¹)) := by
              field_simp [hbM.1.ne']; ring
            linarith
          exact div_le_div_of_nonneg_left (P.T.mu_nonneg t) hgap_b hden_ge
        · have hneg_d : 1 + P.T.μ t * x₂ < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos_d) fun h0 ↦
              (hI_reg x₂ hx₂_mem) t t.2.1 (by exact_mod_cast h0)
          exact (div_nonpos_of_nonneg_of_nonpos (P.T.mu_nonneg t) hneg_d.le).trans
            (div_nonneg (P.T.mu_nonneg t) hgap_b.le)
    have hsumm_ub : Summable (fun t : P.rsIco ↦
        if t = u_a then a / (1 + a * x₂) else P.T.μ t / (b * (mid - -(b⁻¹)))) := by
      have hbase : Summable (fun t : P.rsIco ↦ P.T.μ t / (b * (mid - -(b⁻¹)))) :=
        P.summable_mu_rsIco.div_const _
      refine hbase.congr_cofinite ?_
      have hmem : ({u_a}ᶜ : Set P.rsIco) ∈ Filter.cofinite :=
        Filter.mem_cofinite.mpr (by rw [compl_compl]; exact Set.finite_singleton u_a)
      filter_upwards [hmem] with t ht
      have hne : t ≠ u_a := ht
      simp [hne]
    have htsum_ub : ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * x₂) ≤
        a / (1 + a * x₂) + P.L / (b * (mid - -(b⁻¹))) := by
      have h1 := hsumm.tsum_le_tsum hterm_le hsumm_ub
      have h2 : ∑' t : P.rsIco,
            (if t = u_a then a / (1 + a * x₂) else P.T.μ t / (b * (mid - -(b⁻¹)))) =
          a / (1 + a * x₂) - P.T.μ u_a / (b * (mid - -(b⁻¹))) +
            (∑' t : P.rsIco, P.T.μ t) / (b * (mid - -(b⁻¹))) := by
        have hdecomp : (fun t : P.rsIco ↦
            if t = u_a then a / (1 + a * x₂) else P.T.μ t / (b * (mid - -(b⁻¹)))) =
            fun t : P.rsIco ↦ P.T.μ t / (b * (mid - -(b⁻¹))) +
              if t = u_a then a / (1 + a * x₂) - P.T.μ u_a / (b * (mid - -(b⁻¹))) else 0 := by
          ext t; split_ifs with h <;> [subst h; skip] <;> ring
        rw [hdecomp, Summable.tsum_add (P.summable_mu_rsIco.div_const _)
            (summable_of_ne_finset_zero (s := {u_a}) fun t ht ↦ by simp at ht; simp [ht]),
          tsum_div_const, tsum_ite_eq]
        ring
      rw [h2] at h1
      have h3 : (∑' t : P.rsIco, P.T.μ t) / (b * (mid - -(b⁻¹))) ≤
          P.L / (b * (mid - -(b⁻¹))) :=
        div_le_div_of_nonneg_right P.tsum_mu_rsIco_le hgap_b.le
      have h4 : 0 ≤ P.T.μ u_a / (b * (mid - -(b⁻¹))) :=
        div_nonneg (P.T.mu_nonneg u_a) hgap_b.le
      linarith
    have hneg_big : P.L⁻¹ * (a / (1 + a * x₂)) < -D := by
      have hden_eq : 1 + a * x₂ = -(a * η) := by
        dsimp only [x₂]; field_simp [haM.1.ne']; ring
      have hη_le : η ≤ a / (2 * P.L * (D + 1) * a) := min_le_right _ _
      have hden_le : a * η ≤ a / (2 * P.L * (D + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hη_le haM.1.le
        have h2 : a * (a / (2 * P.L * (D + 1) * a)) = a / (2 * P.L * (D + 1)) := by
          field_simp [haM.1.ne', P.hL.ne']
        linarith
      have haη : 0 < a * η := mul_pos haM.1 hη
      have hdiv_ge : 2 * P.L * (D + 1) ≤ a / (a * η) := by
        rw [le_div_iff₀ haη]
        have hD1 : 0 < 2 * P.L * (D + 1) := by positivity [P.hL, hgap_b, P.contDensity_nonneg]
        have h1 := (le_div_iff₀ hD1).mp hden_le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge (inv_nonneg.mpr P.hL.le)
      have hsimp : P.L⁻¹ * (2 * P.L * (D + 1)) = 2 * (D + 1) := by field_simp [P.hL.ne']
      have hD_nn : 0 ≤ D := by positivity [P.hL, hgap_b, P.contDensity_nonneg]
      rw [hden_eq, div_neg, mul_neg]
      linarith
    have hmul_ub := mul_le_mul_of_nonneg_left htsum_ub (inv_nonneg.mpr P.hL.le)
    rw [mul_add] at hmul_ub
    dsimp only [D] at hneg_big
    linarith
  obtain ⟨x₁, hx₁, hpos₁⟩ := hpos_ex
  obtain ⟨x₂, hx₂, hneg₂⟩ := hneg_ex
  have hx₁₂ : x₁ < x₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · linarith
    · linarith [hanti hx₂ hx₁ hlt]
  have hsub_I : Icc x₁ x₂ ⊆ P.branchInterval n := by
    rw [hI_eq] at hx₁ hx₂ ⊢
    exact Icc_subset_Ioo hx₁.1 hx₂.2
  have hcont : ContinuousOn P.gammaDeriv (Icc x₁ x₂) :=
    fun x hx ↦ (P.hasDerivAt_gammaDeriv (hI_reg x (hsub_I hx))).continuousAt.continuousWithinAt
  have hmem0 : (0 : ℝ) ∈ Icc (P.gammaDeriv x₂) (P.gammaDeriv x₁) := ⟨hneg₂.le, hpos₁.le⟩
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' hx₁₂.le hcont hmem0
  refine ⟨α, ⟨hsub_I hα_Icc, hα_eq⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  exact hanti.injOn hy (hsub_I hα_Icc) (hy_eq.trans hα_eq.symm)

/-- **Theorem 3.5 (Saddle point on `I₀` when `p₀ > 0`)**: when `P.contDensity > 0` and
`M = P.distinctGraininesses` is finite and nonempty, there is a unique saddle point
`α₀ ∈ I₀ = (-∞, -1/μ_*)` with `γ_B'(α₀) = 0`. -/
theorem existsUnique_saddlePoint_leftmost (hp0 : 0 < P.contDensity)
    (hfin : P.distinctGraininesses.Finite) (hne : P.distinctGraininesses.Nonempty) :
    ∃! α ∈ P.leftmostInterval, P.gammaDeriv α = 0 := by
  let μmin : ℝ := sInf P.distinctGraininesses
  have hmin_mem : μmin ∈ P.distinctGraininesses := by
    have hfin_ne : hfin.toFinset.Nonempty := by
      obtain ⟨h, hh⟩ := hne
      exact ⟨h, hfin.mem_toFinset.mpr hh⟩
    have hleast : IsLeast P.distinctGraininesses (hfin.toFinset.min' hfin_ne) :=
      ⟨hfin.mem_toFinset.mp (Finset.min'_mem _ hfin_ne),
        fun y hy ↦ Finset.min'_le _ y (hfin.mem_toFinset.mpr hy)⟩
    simpa only [μmin, hleast.csInf_eq] using hleast.1
  have hmin_le : ∀ h ∈ P.distinctGraininesses, μmin ≤ h :=
    fun h hh ↦ csInf_le ⟨0, fun _ hm ↦ hm.1.le⟩ hh
  have hmin_pos : 0 < μmin := hmin_mem.1
  have hsc : P.HasScattered := by
    obtain ⟨_, t, htT, hmu⟩ := hmin_mem
    exact ⟨t, htT, hmu.symm ▸ hmin_pos⟩
  have hI0_eq : P.leftmostInterval = Iio (-(μmin⁻¹)) := by
    simp only [leftmostInterval, hfin, hne, and_self, ↓reduceIte]
    rfl
  have hI0_reg : ∀ x ∈ P.leftmostInterval, (x : ℂ) ∈ regressivePlane P.T := fun x hx ↦ by
    have hmem : x ∈ P.puncturedCutReal :=
      P.puncturedCutReal_eq_leftmost_union_iUnion.symm ▸ Or.inl hx
    exact hmem.2
  have hI0_all_neg : ∀ x ∈ P.leftmostInterval, ∀ t : P.rsIco, 1 + P.T.μ t * x < 0 := by
    intro x hx t
    rw [hI0_eq] at hx
    have htM : P.T.μ t ∈ P.distinctGraininesses := ⟨t.2.2.2, t.1, t.2.1, rfl⟩
    have hle : -(P.T.μ t)⁻¹ ≥ -(μmin⁻¹) :=
      neg_le_neg ((inv_le_inv₀ t.2.2.2 hmin_pos).mpr (hmin_le _ htM))
    have hlt : x < -(P.T.μ t)⁻¹ := lt_of_lt_of_le hx hle
    have hmul := mul_lt_mul_of_pos_left hlt t.2.2.2
    rw [mul_neg, mul_inv_cancel₀ t.2.2.2.ne'] at hmul
    linarith
  have hanti : StrictAntiOn P.gammaDeriv P.leftmostInterval :=
    P.strictAntiOn_gammaDeriv hsc (hI0_eq ▸ convex_Iio _) hI0_reg
  -- Point `x₁ ∈ I₀` with `γ_B'(x₁) > 0` (far to the left, where the sum is `≥ -p₀ / 2`).
  have hpos_ex : ∃ x₁ ∈ P.leftmostInterval, 0 < P.gammaDeriv x₁ := by
    let D : ℝ := 2 / P.contDensity
    have hD : 0 < D := div_pos two_pos hp0
    let x₁ : ℝ := -((D + 1) / μmin)
    have hx₁_mem : x₁ ∈ P.leftmostInterval := by
      rw [hI0_eq, mem_Iio]
      dsimp only [x₁]
      rw [neg_lt_neg_iff, inv_eq_one_div]
      exact div_lt_div_of_pos_right (by linarith) hmin_pos
    refine ⟨x₁, hx₁_mem, ?_⟩
    rw [P.gammaDeriv_eq_tsum (hI0_reg x₁ hx₁_mem)]
    have hsumm : Summable (fun t : P.rsIco ↦ P.T.μ t / (1 + P.T.μ t * x₁)) := by
      have hint := (P.isRdContinuous_inv_one_add_mu_mul_real x₁).integrableOn_Ico P.zero_mem P.L_mem
      exact (P.summable_mu_smul_of_integrableOn (g := fun h ↦ (1 + h * x₁)⁻¹) hint).congr
        fun t ↦ by rw [smul_eq_mul, div_eq_mul_inv]
    have hterm_ge : ∀ t : P.rsIco,
        -(P.T.μ t / D) ≤ P.T.μ t / (1 + P.T.μ t * x₁) := by
      intro t
      have htM : P.T.μ t ∈ P.distinctGraininesses := ⟨t.2.2.2, t.1, t.2.1, rfl⟩
      have hneg_t : 1 + P.T.μ t * x₁ < 0 := hI0_all_neg x₁ hx₁_mem t
      have hden_ge : D ≤ -(1 + P.T.μ t * x₁) := by
        have h1 : μmin * ((D + 1) / μmin) = D + 1 := mul_div_cancel₀ _ hmin_pos.ne'
        have h2 : μmin * ((D + 1) / μmin) ≤ P.T.μ t * ((D + 1) / μmin) :=
          mul_le_mul_of_nonneg_right (hmin_le _ htM) (by positivity)
        have h3 : P.T.μ t * x₁ = -(P.T.μ t * ((D + 1) / μmin)) := by dsimp only [x₁]; ring
        linarith
      have hdiv : P.T.μ t / (-(1 + P.T.μ t * x₁)) ≤ P.T.μ t / D :=
        div_le_div_of_nonneg_left t.2.2.2.le hD hden_ge
      rw [div_neg] at hdiv
      linarith
    have htsum_ge : -(P.L / D) ≤ ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * x₁) := by
      have hlb_summ : Summable (fun t : P.rsIco ↦ -(P.T.μ t / D)) :=
        (P.summable_mu_rsIco.div_const D).neg
      have h1 := hlb_summ.tsum_le_tsum hterm_ge hsumm
      rw [tsum_neg, tsum_div_const] at h1
      have h2 : (∑' t : P.rsIco, P.T.μ t) / D ≤ P.L / D :=
        div_le_div_of_nonneg_right P.tsum_mu_rsIco_le hD.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left htsum_ge (inv_nonneg.mpr P.hL.le)
    have hsimp : P.L⁻¹ * -(P.L / D) = -(P.contDensity / 2) := by
      dsimp only [D]
      field_simp [P.hL.ne', hp0.ne']
    linarith
  -- Point `x₂ ∈ I₀` with `γ_B'(x₂) < 0` (close to `-1/μ_*`, dominated by the `μ_*` term).
  have hneg_ex : ∃ x₂ ∈ P.leftmostInterval, P.gammaDeriv x₂ < 0 := by
    obtain ⟨_, t₀, ht₀T, ht₀mu⟩ := hmin_mem
    obtain ⟨r₀, hr₀Ico, hr₀T, hr₀mu⟩ := P.exists_mem_Ico_mu_eq ht₀T
    have hr₀mu' : P.T.μ r₀ = μmin := hr₀mu.trans ht₀mu
    let u₀ : P.rsIco := ⟨r₀, hr₀T, hr₀Ico, hr₀mu'.symm ▸ hmin_pos⟩
    let η : ℝ := 1 / (2 * P.L * (P.contDensity + 1))
    have hη : 0 < η := by positivity [P.hL, hp0]
    let x₂ : ℝ := -(μmin⁻¹) - η
    have hx₂_mem : x₂ ∈ P.leftmostInterval := by
      rw [hI0_eq, mem_Iio]; dsimp only [x₂]; linarith
    refine ⟨x₂, hx₂_mem, ?_⟩
    rw [P.gammaDeriv_eq_tsum (hI0_reg x₂ hx₂_mem)]
    have hsumm : Summable (fun t : P.rsIco ↦ P.T.μ t / (1 + P.T.μ t * x₂)) := by
      have hint := (P.isRdContinuous_inv_one_add_mu_mul_real x₂).integrableOn_Ico P.zero_mem P.L_mem
      exact (P.summable_mu_smul_of_integrableOn (g := fun h ↦ (1 + h * x₂)⁻¹) hint).congr
        fun t ↦ by rw [smul_eq_mul, div_eq_mul_inv]
    have hle_u₀ : ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * x₂) ≤
        μmin / (1 + μmin * x₂) := by
      have hneg := hsumm.neg.le_tsum u₀ fun t _ ↦
        neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos t.2.2.2.le (hI0_all_neg x₂ hx₂_mem t).le)
      rw [tsum_neg] at hneg
      have hu₀ : P.T.μ u₀ = μmin := hr₀mu'
      rw [hu₀] at hneg
      linarith
    have hval : P.L⁻¹ * (μmin / (1 + μmin * x₂)) = -(2 * (P.contDensity + 1)) := by
      have hden : 1 + μmin * x₂ = -(μmin * η) := by
        dsimp only [x₂]; field_simp [hmin_pos.ne']; ring
      rw [hden]
      dsimp only [η]
      field_simp [P.hL.ne', hmin_pos.ne', (by linarith : P.contDensity + 1 ≠ 0)]
    have hmul := mul_le_mul_of_nonneg_left hle_u₀ (inv_nonneg.mpr P.hL.le)
    linarith
  obtain ⟨x₁, hx₁, hpos₁⟩ := hpos_ex
  obtain ⟨x₂, hx₂, hneg₂⟩ := hneg_ex
  have hx₁₂ : x₁ < x₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · linarith
    · linarith [hanti hx₂ hx₁ hlt]
  have hsub_I0 : Icc x₁ x₂ ⊆ P.leftmostInterval := by
    rw [hI0_eq] at hx₁ hx₂ ⊢
    exact fun x hx ↦ lt_of_le_of_lt hx.2 hx₂
  have hcont : ContinuousOn P.gammaDeriv (Icc x₁ x₂) :=
    fun x hx ↦ (P.hasDerivAt_gammaDeriv (hI0_reg x (hsub_I0 hx))).continuousAt.continuousWithinAt
  have hmem0 : (0 : ℝ) ∈ Icc (P.gammaDeriv x₂) (P.gammaDeriv x₁) := ⟨hneg₂.le, hpos₁.le⟩
  obtain ⟨α, hα_Icc, hα_eq⟩ := intermediate_value_Icc' hx₁₂.le hcont hmem0
  refine ⟨α, ⟨hsub_I0 hα_Icc, hα_eq⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  exact hanti.injOn hy (hsub_I0 hα_Icc) (hy_eq.trans hα_eq.symm)

/-! ### Theorem 3.5: Global Ergodic Cylinder Transformation `ξ̄` and Global Univalence -/

/-- The branch-cut extension `ξ̄_B` on `B \ {-1/μ_n}` matching eqs. (3.4)–(3.5) of Davis, Jackson,
and Poulsen (EJDE 2026) verbatim:
- On `I₀` with `p₀ = 0`: `+i ω₀` throughout;
- On `I₀` with `p₀ > 0`: `+i ω₀` on `(-∞, α₀]` (`γ_B' ≥ 0`) and `-i ω₀` on `(α₀, -1/μ_N)`
  (`γ_B' < 0`);
- On each interior `I_n`: `-i ω_n` on `(-1/μ_{n+1}, α_n]` (`γ_B' ≥ 0`) and `+i ω_n` on
  `(α_n, -1/μ_n)` (`γ_B' < 0`). -/
noncomputable def ergodicCylinderOnCut (x : ℝ) : ℂ :=
  open scoped Classical in
  if ∀ t : P.rsIco, 1 + P.T.μ t * x < 0 then
    if P.contDensity = 0 ∨ 0 ≤ P.gammaDeriv x then
      (P.ergodicGrowthRateOff (x : ℂ) : ℂ) + Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ)
    else
      (P.ergodicGrowthRateOff (x : ℂ) : ℂ) - Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ)
  else
    if 0 ≤ P.gammaDeriv x then
      (P.ergodicGrowthRateOff (x : ℂ) : ℂ) - Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ)
    else
      (P.ergodicGrowthRateOff (x : ℂ) : ℂ) + Complex.I * (P.ergodicFreqOff (x : ℂ) : ℂ)

/-- **Theorem 3.5**: Global ergodic cylinder transformation `ξ̄ : ℂ_{μ(T)} → ℂ^Ω`. -/
noncomputable def ergodicCylinder (z : ℂ) : ℂ :=
  open scoped Classical in
  if z ∈ P.branchCutCompl then P.ergodicCylinderOff z else P.ergodicCylinderOnCut z.re

/-- Global ergodic growth rate `γ(z) = Re(ξ̄(z))`. -/
noncomputable def ergodicGrowthRate (z : ℂ) : ℝ :=
  (P.ergodicCylinder z).re

/-- Global ergodic frequency `ω(z) = Im(ξ̄(z))`. -/
noncomputable def ergodicFreq (z : ℂ) : ℝ :=
  (P.ergodicCylinder z).im

theorem ergodicCylinder_eq_of_mem_branchCutCompl {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    P.ergodicCylinder z = P.ergodicCylinderOff z := by
  simp [ergodicCylinder, hz]

theorem ergodicCylinder_eq_of_mem_branchCut {z : ℂ} (hz : z ∈ P.branchCut) :
    P.ergodicCylinder z = P.ergodicCylinderOnCut z.re := by
  have hnot : z ∉ P.branchCutCompl := fun h ↦ h hz
  simp [ergodicCylinder, hnot]

@[simp]
theorem ergodicCylinder_zero : P.ergodicCylinder 0 = 0 := by
  have h0 : (0 : ℂ) ∈ P.branchCutCompl := by
    intro hB
    unfold branchCut at hB
    split_ifs at hB with hmax
    · have hle : (0 : ℝ) ≤ -(P.muMax)⁻¹ := by simpa using hB.2
      linarith [inv_pos.mpr hmax]
    · exact hB
  rw [P.ergodicCylinder_eq_of_mem_branchCutCompl h0, P.ergodicCylinderOff_zero]

/-- On all of `ℂ_{μ(T)}`, `γ(z) = γ_{B^c}(z)`! -/
theorem ergodicGrowthRate_eq_off (z : ℂ) :
    P.ergodicGrowthRate z = P.ergodicGrowthRateOff z := by
  unfold ergodicGrowthRate ergodicCylinder
  split_ifs with h
  · exact P.ergodicCylinderOff_re z
  · have hB : z ∈ P.branchCut := by simpa [branchCutCompl] using h
    have hzim : z.im = 0 := by
      unfold branchCut at hB
      split_ifs at hB with hmax
      · exact hB.1
      · exact hB.elim
    have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
    unfold ergodicCylinderOnCut
    split_ifs <;> simp [hzR]

theorem continuousOn_ergodicGrowthRate :
    ContinuousOn P.ergodicGrowthRate (regressivePlane P.T) := by
  simpa only [funext P.ergodicGrowthRate_eq_off] using P.continuousOn_ergodicGrowthRateOff

theorem ergodicCylinderOnCut_re (x : ℝ) :
    (P.ergodicCylinderOnCut x).re = P.ergodicGrowthRateOff (x : ℂ) := by
  unfold ergodicCylinderOnCut
  split_ifs <;> simp

theorem ergodicCylinderOnCut_im_eq_or (x : ℝ) :
    (P.ergodicCylinderOnCut x).im = P.ergodicFreqOff (x : ℂ) ∨
      (P.ergodicCylinderOnCut x).im = -P.ergodicFreqOff (x : ℂ) := by
  unfold ergodicCylinderOnCut
  split_ifs <;> simp

theorem ergodicCylinderOnCut_abs_im {x : ℝ} (hx : x ∈ P.puncturedCutReal) :
    |(P.ergodicCylinderOnCut x).im| = P.ergodicFreqOff (x : ℂ) := by
  have hpos := P.ergodicFreqOff_real_pos hx
  rcases P.ergodicCylinderOnCut_im_eq_or x with h | h
  · rw [h, abs_of_pos hpos]
  · rw [h, abs_neg, abs_of_pos hpos]

/-- **Theorem 3.5 (Global Univalence)**: `ξ̄` is globally injective on `ℂ_{μ(T)}`. -/
theorem injOn_ergodicCylinder : Set.InjOn P.ergodicCylinder (regressivePlane P.T) := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_cases h1 : z₁ ∈ P.branchCutCompl <;> by_cases h2 : z₂ ∈ P.branchCutCompl
  · -- Subcase 1: both in `B^c`.
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl h1,
      P.ergodicCylinder_eq_of_mem_branchCutCompl h2] at hfeq
    exact P.injOn_ergodicCylinderOff h1 h2 hfeq
  · -- Subcase 2a: `z₁ ∈ B^c`, `z₂ ∈ B \ {-1/μ_n}` — ruled out by Open Mapping Theorem!
    exfalso
    have h2B : z₂ ∈ P.branchCut := by simpa [branchCutCompl] using h2
    have h2im : z₂.im = 0 := by
      unfold branchCut at h2B; split_ifs at h2B with hmax
      · exact h2B.1
      · exact h2B.elim
    have h2R : (z₂.re : ℂ) = z₂ := Complex.ext (by simp) (by simp [h2im])
    have hx₂ : z₂.re ∈ P.puncturedCutReal := ⟨h2R.symm ▸ h2B, h2R.symm ▸ hz₂⟩
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl h1,
      P.ergodicCylinder_eq_of_mem_branchCut h2B] at hfeq
    have hne : z₁ ≠ z₂ := fun h ↦ h2 (h ▸ h1)
    have hdist : 0 < dist z₁ z₂ := dist_pos.mpr hne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp P.isOpen_branchCutCompl z₁ h1
    let r : ℝ := min r₀ (dist z₁ z₂ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hdist)
    have hball_sub : Metric.ball z₁ r ⊆ P.branchCutCompl :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    have hnhd : P.ergodicCylinderOff '' Metric.ball z₁ r ∈ 𝓝 (P.ergodicCylinderOff z₁) :=
      P.nhds_le_map_nhds_ergodicCylinderOff h1 (image_mem_map (Metric.ball_mem_nhds z₁ hr))
    rw [hfeq] at hnhd
    -- `ergodicCylinderOnCut z₂.re` is either the `y → 0⁺` or `y → 0⁻` limit of `ξ̄_{B^c}(x + iy)`.
    have hlim_cases :
        P.ergodicCylinderOnCut z₂.re =
          (P.ergodicGrowthRateOff (z₂.re : ℂ) : ℂ) +
            Complex.I * (P.ergodicFreqOff (z₂.re : ℂ) : ℂ) ∨
        P.ergodicCylinderOnCut z₂.re =
          (P.ergodicGrowthRateOff (z₂.re : ℂ) : ℂ) -
            Complex.I * (P.ergodicFreqOff (z₂.re : ℂ) : ℂ) := by
      unfold ergodicCylinderOnCut; split_ifs <;> simp
    rcases hlim_cases with hplus | hminus
    · rw [hplus] at hnhd
      have hev := (P.tendsto_ergodicCylinderOff_nhdsGT_zero hx₂).eventually hnhd
      have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y < r :=
        Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hr)⟩
      obtain ⟨y, ⟨hypos, hyr⟩, ⟨w, hw_ball, hw_eq⟩⟩ := (hsmall.and hev).exists
      have hy_compl : (z₂.re : ℂ) + Complex.I * (y : ℂ) ∈ P.branchCutCompl := by
        intro hB; unfold branchCut at hB; split_ifs at hB with hmax
        · have : ((z₂.re : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
          linarith [hB.1]
        · exact hB
      have hweq : w = (z₂.re : ℂ) + Complex.I * (y : ℂ) :=
        P.injOn_ergodicCylinderOff (hball_sub hw_ball) hy_compl hw_eq
      have hd1 : dist w z₁ < dist z₁ z₂ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
      have hd2 : dist w z₂ < dist z₁ z₂ / 2 := by
        have hsub : w - z₂ = Complex.I * (y : ℂ) := by
          rw [hweq, ← h2R]; simp only [Complex.ofReal_re]; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hypos]
        exact lt_of_lt_of_le hyr (min_le_right _ _)
      linarith [dist_triangle z₁ w z₂, dist_comm w z₁]
    · rw [hminus] at hnhd
      have hev := (P.tendsto_ergodicCylinderOff_nhdsLT_zero hx₂).eventually hnhd
      have hsmall : ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 ∧ -r < y :=
        Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hr))⟩
      obtain ⟨y, ⟨hyneg, hyr⟩, ⟨w, hw_ball, hw_eq⟩⟩ := (hsmall.and hev).exists
      have hy_compl : (z₂.re : ℂ) + Complex.I * (y : ℂ) ∈ P.branchCutCompl := by
        intro hB; unfold branchCut at hB; split_ifs at hB with hmax
        · have : ((z₂.re : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
          linarith [hB.1]
        · exact hB
      have hweq : w = (z₂.re : ℂ) + Complex.I * (y : ℂ) :=
        P.injOn_ergodicCylinderOff (hball_sub hw_ball) hy_compl hw_eq
      have hd1 : dist w z₁ < dist z₁ z₂ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
      have hd2 : dist w z₂ < dist z₁ z₂ / 2 := by
        have hsub : w - z₂ = Complex.I * (y : ℂ) := by
          rw [hweq, ← h2R]; simp only [Complex.ofReal_re]; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg hyneg]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
      linarith [dist_triangle z₁ w z₂, dist_comm w z₁]
  · -- Subcase 2b: symmetric to Subcase 2a.
    exfalso
    have h1B : z₁ ∈ P.branchCut := by simpa [branchCutCompl] using h1
    have h1im : z₁.im = 0 := by
      unfold branchCut at h1B; split_ifs at h1B with hmax
      · exact h1B.1
      · exact h1B.elim
    have h1R : (z₁.re : ℂ) = z₁ := Complex.ext (by simp) (by simp [h1im])
    have hx₁ : z₁.re ∈ P.puncturedCutReal := ⟨h1R.symm ▸ h1B, h1R.symm ▸ hz₁⟩
    rw [P.ergodicCylinder_eq_of_mem_branchCut h1B,
      P.ergodicCylinder_eq_of_mem_branchCutCompl h2] at hfeq
    have hne : z₂ ≠ z₁ := fun h ↦ h1 (h ▸ h2)
    have hdist : 0 < dist z₂ z₁ := dist_pos.mpr hne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp P.isOpen_branchCutCompl z₂ h2
    let r : ℝ := min r₀ (dist z₂ z₁ / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hdist)
    have hball_sub : Metric.ball z₂ r ⊆ P.branchCutCompl :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    have hnhd : P.ergodicCylinderOff '' Metric.ball z₂ r ∈ 𝓝 (P.ergodicCylinderOff z₂) :=
      P.nhds_le_map_nhds_ergodicCylinderOff h2 (image_mem_map (Metric.ball_mem_nhds z₂ hr))
    rw [← hfeq] at hnhd
    have hlim_cases :
        P.ergodicCylinderOnCut z₁.re =
          (P.ergodicGrowthRateOff (z₁.re : ℂ) : ℂ) +
            Complex.I * (P.ergodicFreqOff (z₁.re : ℂ) : ℂ) ∨
        P.ergodicCylinderOnCut z₁.re =
          (P.ergodicGrowthRateOff (z₁.re : ℂ) : ℂ) -
            Complex.I * (P.ergodicFreqOff (z₁.re : ℂ) : ℂ) := by
      unfold ergodicCylinderOnCut; split_ifs <;> simp
    rcases hlim_cases with hplus | hminus
    · rw [hplus] at hnhd
      have hev := (P.tendsto_ergodicCylinderOff_nhdsGT_zero hx₁).eventually hnhd
      have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y < r :=
        Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)⟩
      obtain ⟨y, ⟨hypos, hyr⟩, ⟨w, hw_ball, hw_eq⟩⟩ := (hsmall.and hev).exists
      have hy_compl : (z₁.re : ℂ) + Complex.I * (y : ℂ) ∈ P.branchCutCompl := by
        intro hB; unfold branchCut at hB; split_ifs at hB with hmax
        · have : ((z₁.re : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
          linarith [hB.1]
        · exact hB
      have hweq : w = (z₁.re : ℂ) + Complex.I * (y : ℂ) :=
        P.injOn_ergodicCylinderOff (hball_sub hw_ball) hy_compl hw_eq
      have hd1 : dist w z₂ < dist z₂ z₁ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
      have hd2 : dist w z₁ < dist z₂ z₁ / 2 := by
        have hsub : w - z₁ = Complex.I * (y : ℂ) := by
          rw [hweq, ← h1R]; simp only [Complex.ofReal_re]; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hypos]
        exact lt_of_lt_of_le hyr (min_le_right _ _)
      linarith [dist_triangle z₂ w z₁, dist_comm w z₂]
    · rw [hminus] at hnhd
      have hev := (P.tendsto_ergodicCylinderOff_nhdsLT_zero hx₁).eventually hnhd
      have hsmall : ∀ᶠ y : ℝ in 𝓝[<] 0, y < 0 ∧ -r < y :=
        Filter.eventually_and.mpr ⟨self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hr))⟩
      obtain ⟨y, ⟨hyneg, hyr⟩, ⟨w, hw_ball, hw_eq⟩⟩ := (hsmall.and hev).exists
      have hy_compl : (z₁.re : ℂ) + Complex.I * (y : ℂ) ∈ P.branchCutCompl := by
        intro hB; unfold branchCut at hB; split_ifs at hB with hmax
        · have : ((z₁.re : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
          linarith [hB.1]
        · exact hB
      have hweq : w = (z₁.re : ℂ) + Complex.I * (y : ℂ) :=
        P.injOn_ergodicCylinderOff (hball_sub hw_ball) hy_compl hw_eq
      have hd1 : dist w z₂ < dist z₂ z₁ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _)
      have hd2 : dist w z₁ < dist z₂ z₁ / 2 := by
        have hsub : w - z₁ = Complex.I * (y : ℂ) := by
          rw [hweq, ← h1R]; simp only [Complex.ofReal_re]; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg hyneg]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
      linarith [dist_triangle z₂ w z₁, dist_comm w z₂]
  · -- Subcase 3: both `z₁, z₂ ∈ B \ {-1/μ_n}`.
    have h1B : z₁ ∈ P.branchCut := by simpa [branchCutCompl] using h1
    have h2B : z₂ ∈ P.branchCut := by simpa [branchCutCompl] using h2
    have h1im : z₁.im = 0 := by
      unfold branchCut at h1B; split_ifs at h1B with hmax
      · exact h1B.1
      · exact h1B.elim
    have h2im : z₂.im = 0 := by
      unfold branchCut at h2B; split_ifs at h2B with hmax
      · exact h2B.1
      · exact h2B.elim
    have h1R : (z₁.re : ℂ) = z₁ := Complex.ext (by simp) (by simp [h1im])
    have h2R : (z₂.re : ℂ) = z₂ := Complex.ext (by simp) (by simp [h2im])
    have hx₁ : z₁.re ∈ P.puncturedCutReal := ⟨h1R.symm ▸ h1B, h1R.symm ▸ hz₁⟩
    have hx₂ : z₂.re ∈ P.puncturedCutReal := ⟨h2R.symm ▸ h2B, h2R.symm ▸ hz₂⟩
    rw [P.ergodicCylinder_eq_of_mem_branchCut h1B,
      P.ergodicCylinder_eq_of_mem_branchCut h2B] at hfeq
    -- Show `z₁.re = z₂.re` by ruling out `a < b` symmetrically.
    suffices haux : ∀ a b : ℝ, a ∈ P.puncturedCutReal → b ∈ P.puncturedCutReal →
        a < b → P.ergodicCylinderOnCut a ≠ P.ergodicCylinderOnCut b by
      have hre_eq : z₁.re = z₂.re := by
        rcases lt_trichotomy z₁.re z₂.re with hlt | heq | hgt
        · exact absurd hfeq (haux _ _ hx₁ hx₂ hlt)
        · exact heq
        · exact absurd hfeq.symm (haux _ _ hx₂ hx₁ hgt)
      exact Complex.ext hre_eq (h1im.trans h2im.symm)
    intro a b ha hb hab hcut_eq
    obtain ⟨hmax, halt, hrega⟩ := P.mem_puncturedCutReal_iff.mp ha
    obtain ⟨_, hblt, hregb⟩ := P.mem_puncturedCutReal_iff.mp hb
    have haneg : a < 0 := lt_trans halt (neg_lt_zero.mpr (inv_pos.mpr hmax))
    have hbneg : b < 0 := lt_trans hblt (neg_lt_zero.mpr (inv_pos.mpr hmax))
    have hsc : P.HasScattered := P.muMax_pos_iff.mp hmax
    -- Step 1: equal `|Im|` forces `negCutFinset b = negCutFinset a`, so `[a, b] ⊆ ℂ_{μ(T)}`.
    have habs_im : P.ergodicFreqOff (a : ℂ) = P.ergodicFreqOff (b : ℂ) := by
      rw [← P.ergodicCylinderOnCut_abs_im ha, ← P.ergodicCylinderOnCut_abs_im hb, hcut_eq]
    rw [P.ergodicFreqOff_real_eq ha, P.ergodicFreqOff_real_eq hb] at habs_im
    have hcard_eq : (P.negCutFinset a).card = (P.negCutFinset b).card := by
      have hpiL : Real.pi / P.L ≠ 0 := (div_pos Real.pi_pos P.hL).ne'
      exact Nat.cast_injective (mul_left_cancel₀ hpiL habs_im)
    have hsub_fin : P.negCutFinset b ⊆ P.negCutFinset a := by
      intro t ht
      rw [P.mem_negCutFinset_iff haneg]
      have h1 := (P.mem_negCutFinset_iff hbneg).mp ht
      have h2 : P.T.μ t * a < P.T.μ t * b := mul_lt_mul_of_pos_left hab t.2.2.2
      linarith
    have hfin_eq : P.negCutFinset b = P.negCutFinset a :=
      Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.le
    have hIcc_reg : ∀ x ∈ Icc a b, (x : ℂ) ∈ regressivePlane P.T := by
      intro x hx t htT h0
      have h0r : 1 + P.T.μ t * x = 0 := by simpa using congrArg Complex.re h0
      obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
      rw [← hreq] at h0r
      have hrpos : 0 < P.T.μ r := by
        rcases eq_or_lt_of_le (P.T.mu_nonneg r) with hμ0 | hp
        · linarith [show P.T.μ r * x = 0 by rw [← hμ0, zero_mul]]
        · exact hp
      let u : P.rsIco := ⟨r, hrT, hrIco, hrpos⟩
      have hua : u ∈ P.negCutFinset a := by
        rw [P.mem_negCutFinset_iff haneg]
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · exact absurd h0r (hrega r hrT)
        · have : P.T.μ r * a < P.T.μ r * x := mul_lt_mul_of_pos_left hlt hrpos
          change 1 + P.T.μ r * a < 0; linarith
      have hub : u ∉ P.negCutFinset b := by
        rw [P.mem_negCutFinset_iff hbneg]
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact absurd h0r (hregb r hrT)
        · have : P.T.μ r * x < P.T.μ r * b := mul_lt_mul_of_pos_left hlt hrpos
          change ¬(1 + P.T.μ r * b < 0); linarith
      exact hub (hfin_eq.symm ▸ hua)
    -- Step 2: `a` and `b` have the same `isLeftmost` status and the same sign of `Im`.
    have hleft_iff : (∀ t : P.rsIco, 1 + P.T.μ t * a < 0) ↔
        (∀ t : P.rsIco, 1 + P.T.μ t * b < 0) := by
      constructor <;> intro h t
      · exact (P.mem_negCutFinset_iff hbneg).mp
          (hfin_eq.symm ▸ (P.mem_negCutFinset_iff haneg).mpr (h t))
      · exact (P.mem_negCutFinset_iff haneg).mp
          (hfin_eq ▸ (P.mem_negCutFinset_iff hbneg).mpr (h t))
    have hgamma_eq : P.ergodicGrowthRateOff (a : ℂ) = P.ergodicGrowthRateOff (b : ℂ) := by
      have := congrArg Complex.re hcut_eq
      rwa [P.ergodicCylinderOnCut_re, P.ergodicCylinderOnCut_re] at this
    have him_eq : (P.ergodicCylinderOnCut a).im = (P.ergodicCylinderOnCut b).im :=
      congrArg Complex.im hcut_eq
    have hω_pos : 0 < P.ergodicFreqOff (a : ℂ) := P.ergodicFreqOff_real_pos ha
    have hanti : StrictAntiOn P.gammaDeriv (Icc a b) :=
      P.strictAntiOn_gammaDeriv hsc (convex_Icc a b) hIcc_reg
    have hcont_γ : ContinuousOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ)) (Icc a b) :=
      fun x hx ↦
        (P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x hx)).continuousAt.continuousWithinAt
    -- Helper: if `0 ≤ γ'(b)`, then `γ'(x) > 0` on `(a, b)`, so `γ(a) < γ(b)`.
    have hcontra_pos : 0 ≤ P.gammaDeriv b → False := by
      intro hgb
      have hmono : StrictMonoOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ)) (Icc a b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_γ fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x (Ioo_subset_Icc_self hx))).deriv]
        exact lt_of_le_of_lt hgb (hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2)
      exact (hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab).ne hgamma_eq
    -- Helper: if `γ'(a) ≤ 0`, then `γ'(x) < 0` on `(a, b)`, so `γ(a) > γ(b)`.
    have hcontra_neg : P.gammaDeriv a ≤ 0 → False := by
      intro hga
      have hanti_γ : StrictAntiOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ)) (Icc a b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont_γ fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x (Ioo_subset_Icc_self hx))).deriv]
        exact lt_of_lt_of_le (hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1) hga
      exact (hanti_γ (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab).ne' hgamma_eq
    -- Case split on `isLeftmost` and `contDensity = 0`.
    have hω_eq : P.ergodicFreqOff (a : ℂ) = P.ergodicFreqOff (b : ℂ) := by
      rw [P.ergodicFreqOff_real_eq ha, P.ergodicFreqOff_real_eq hb, hcard_eq]
    unfold ergodicCylinderOnCut at him_eq
    by_cases hleft : ∀ t : P.rsIco, 1 + P.T.μ t * a < 0
    · have hleftb : ∀ t : P.rsIco, 1 + P.T.μ t * b < 0 := hleft_iff.mp hleft
      by_cases hp0 : P.contDensity = 0
      · -- On `I₀` with `p₀ = 0`, `γ'(a) < 0` directly!
        have hga_neg : P.gammaDeriv a < 0 := by
          rw [P.gammaDeriv_eq_tsum (hIcc_reg a (left_mem_Icc.mpr hab.le)), hp0, zero_add]
          refine mul_neg_of_pos_of_neg (inv_pos.mpr P.hL) ?_
          obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
          let u₀ : P.rsIco := ⟨t₀, ht₀T, ht₀Ico, ht₀mu.symm ▸ hmax⟩
          have hsumm : Summable (fun t : P.rsIco ↦ P.T.μ t / (1 + P.T.μ t * a)) := by
            have hint := (P.isRdContinuous_inv_one_add_mu_mul_real a).integrableOn_Ico
              P.zero_mem P.L_mem
            exact (P.summable_mu_smul_of_integrableOn (g := fun h ↦ (1 + h * a)⁻¹) hint).congr
              fun t ↦ by rw [smul_eq_mul, div_eq_mul_inv]
          have hle : ∑' t : P.rsIco, P.T.μ t / (1 + P.T.μ t * a) ≤
              P.T.μ u₀ / (1 + P.T.μ u₀ * a) := by
            have hneg := hsumm.neg.le_tsum u₀ fun t _ ↦
              neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos t.2.2.2.le (hleft t).le)
            rw [tsum_neg] at hneg
            linarith
          exact lt_of_le_of_lt hle (div_neg_of_pos_of_neg u₀.2.2.2 (hleft u₀))
        exact hcontra_neg hga_neg.le
      · by_cases hga : 0 ≤ P.gammaDeriv a
        · by_cases hgb : 0 ≤ P.gammaDeriv b
          · exact hcontra_pos hgb
          · simp only [eq_true hleft, eq_true hleftb, hp0, false_or, eq_true hga, eq_false hgb,
              ↓reduceIte, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
              zero_sub] at him_eq
            linarith
        · exact hcontra_neg (not_le.mp hga).le
    · have hnotb : ¬∀ t : P.rsIco, 1 + P.T.μ t * b < 0 := mt hleft_iff.mpr hleft
      by_cases hga : 0 ≤ P.gammaDeriv a
      · by_cases hgb : 0 ≤ P.gammaDeriv b
        · exact hcontra_pos hgb
        · simp only [eq_false hleft, eq_false hnotb, eq_true hga, eq_false hgb, ↓reduceIte,
            Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub] at him_eq
          linarith
      · exact hcontra_neg (not_le.mp hga).le

/-! ### Theorem 3.7: Level sets `Γ₀`, `Γ₋`, `Γ₊`, stability region, and real-ray surjectivity -/

/-- The stability boundary curve `Γ₀ = {z ∈ ℂ_{μ(T)} | γ(z) = 0}`. -/
def gammaZero : Set ℂ :=
  {z ∈ regressivePlane P.T | P.ergodicGrowthRate z = 0}

/-- The region of negative growth rate `Γ₋ = {z ∈ ℂ_{μ(T)} | γ(z) < 0}`. -/
def gammaNeg : Set ℂ :=
  {z ∈ regressivePlane P.T | P.ergodicGrowthRate z < 0}

/-- The region of positive growth rate `Γ₊ = {z ∈ ℂ_{μ(T)} | γ(z) > 0}`. -/
def gammaPos : Set ℂ :=
  {z ∈ regressivePlane P.T | 0 < P.ergodicGrowthRate z}

/-- The region of exponential stability `S(T)` in `ℂ_{μ(T)}`. -/
def stabilityRegion : Set ℂ :=
  {z ∈ regressivePlane P.T |
    ∃ M > 0, ∃ α > 0, ∀ t ∈ P.T, 0 ≤ t →
      ‖P.T.deltaExp (fun _ ↦ z) t 0‖ ≤ M * Real.exp (-α * t)}

theorem stabilityRegion_eq_gammaNeg : P.stabilityRegion = P.gammaNeg := by
  ext z
  simp only [stabilityRegion, gammaNeg, mem_ofPred_eq, P.ergodicGrowthRate_eq_off]
  exact and_congr_right fun hz ↦ P.exponentiallyStable_iff hz

theorem isOpen_gammaNeg : IsOpen P.gammaNeg := by
  have h1 : P.gammaNeg = regressivePlane P.T ∩ P.ergodicGrowthRate ⁻¹' Iio 0 := rfl
  rw [h1]
  exact P.continuousOn_ergodicGrowthRate.isOpen_inter_preimage P.isOpen_regressivePlane isOpen_Iio

theorem isOpen_gammaPos : IsOpen P.gammaPos := by
  have h1 : P.gammaPos = regressivePlane P.T ∩ P.ergodicGrowthRate ⁻¹' Ioi 0 := rfl
  rw [h1]
  exact P.continuousOn_ergodicGrowthRate.isOpen_inter_preimage P.isOpen_regressivePlane isOpen_Ioi

/-- **Theorem 3.7(1), part (a)**: `interior S(T) = Γ₋`. -/
theorem interior_stabilityRegion : interior P.stabilityRegion = P.gammaNeg := by
  rw [P.stabilityRegion_eq_gammaNeg, P.isOpen_gammaNeg.interior_eq]

/-- **Theorem 3.7(1), part (b)**: `Γ₀ = ∂S(T) ∩ ℂ_{μ(T)}`. -/
theorem frontier_stabilityRegion_inter :
    frontier P.stabilityRegion ∩ regressivePlane P.T = P.gammaZero := by
  rw [P.stabilityRegion_eq_gammaNeg]
  ext z
  constructor
  · rintro ⟨⟨hcl, hnotint⟩, hz⟩
    rw [P.isOpen_gammaNeg.interior_eq] at hnotint
    have hge : 0 ≤ P.ergodicGrowthRate z :=
      not_lt.mp fun hlt ↦ hnotint ⟨hz, hlt⟩
    have hle : P.ergodicGrowthRate z ≤ 0 := by
      -- Since `z ∈ closure Γ₋`, `γ(z) ≤ 0` by continuity of `γ` at `z`.
      have hcont := (P.continuousOn_ergodicGrowthRate z hz).continuousAt
        (P.isOpen_regressivePlane.mem_nhds hz)
      by_contra hpos
      push Not at hpos
      have hnhd : P.ergodicGrowthRate ⁻¹' Ioi 0 ∈ 𝓝 z := hcont.preimage_mem_nhds (Ioi_mem_nhds hpos)
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp hcl _ hnhd
      exact not_lt.mpr hw1.le hw2.2
    exact ⟨hz, le_antisymm hle hge⟩
  · rintro ⟨hz, hγ0⟩
    refine ⟨⟨?_, fun h ↦ by
      rw [P.isOpen_gammaNeg.interior_eq] at h
      linarith [h.2]⟩, hz⟩
    -- Every `z ∈ Γ₀` lies in `closure Γ₋`:
    rw [mem_closure_iff_nhds]
    intro U hU
    by_cases hBc : z ∈ P.branchCutCompl
    · -- On `B^c`, `ξ̄_{B^c}` is locally open, so `ξ̄_{B^c}(U ∩ B^c)` contains a ball
      -- around `ξ̄(z)`.
      have hnhd : P.ergodicCylinderOff '' (U ∩ P.branchCutCompl) ∈ 𝓝 (P.ergodicCylinderOff z) :=
        P.nhds_le_map_nhds_ergodicCylinderOff hBc
          (image_mem_map (Filter.inter_mem hU (P.isOpen_branchCutCompl.mem_nhds hBc)))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhd
      let target : ℂ := P.ergodicCylinderOff z - ((ε / 2 : ℝ) : ℂ)
      have htarget : target ∈ Metric.ball (P.ergodicCylinderOff z) ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp [target, abs_of_pos hε, half_lt_self hε]
      obtain ⟨w, ⟨hwU, hwBc⟩, hweq⟩ := hball htarget
      refine ⟨w, hwU, P.branchCutCompl_subset_regressivePlane hwBc, ?_⟩
      rw [P.ergodicGrowthRate_eq_off, ← P.ergodicCylinderOff_re, hweq]
      have hre_z : (P.ergodicCylinderOff z).re = 0 := by
        rw [P.ergodicCylinderOff_re, ← P.ergodicGrowthRate_eq_off, hγ0]
      simp [target, hre_z, half_pos hε]
    · -- On `B \ {-1/μ_n}`, `γ_B''(x) < 0` so `γ_B` takes strictly negative values nearby.
      have hB : z ∈ P.branchCut := by simpa [branchCutCompl] using hBc
      have hzim : z.im = 0 := by
        unfold branchCut at hB; split_ifs at hB with hmax
        · exact hB.1
        · exact hB.elim
      have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
      have hsc : P.HasScattered := by
        unfold branchCut at hB; split_ifs at hB with hmax
        · exact P.muMax_pos_iff.mp hmax
        · exact hB.elim
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (P.isOpen_regressivePlane) z hz
      obtain ⟨r', hr', hr'_U⟩ := Metric.mem_nhds_iff.mp hU
      let ρ : ℝ := min r r' / 2
      have hρ : 0 < ρ := half_pos (lt_min hr hr')
      have hIcc_reg : ∀ x ∈ Icc (z.re - ρ) (z.re + ρ), (x : ℂ) ∈ regressivePlane P.T := by
        intro x hx
        refine hr_sub ?_
        have hsub : (x : ℂ) - z = ((x - z.re : ℝ) : ℂ) := by
          rw [← hzR]; simp only [Complex.ofReal_re]; push_cast; ring
        rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs]
        have : |x - z.re| ≤ ρ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact lt_of_le_of_lt this (lt_of_lt_of_le (half_lt_self (lt_min hr hr')) (min_le_left _ _))
      have hanti := P.strictAntiOn_gammaDeriv hsc (convex_Icc (z.re - ρ) (z.re + ρ)) hIcc_reg
      have hcont_γ : ContinuousOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ))
          (Icc (z.re - ρ) (z.re + ρ)) :=
        fun x hx ↦
          (P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x hx)).continuousAt.continuousWithinAt
      have hγ_z : P.ergodicGrowthRateOff (z.re : ℂ) = 0 := by
        rw [hzR, ← P.ergodicGrowthRate_eq_off, hγ0]
      by_cases hd : P.gammaDeriv z.re ≤ 0
      · -- Move right: on `[z.re, z.re + ρ]`, `γ'` is strictly `< 0` on `(z.re, z.re + ρ)`.
        have hanti_γ : StrictAntiOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ))
            (Icc z.re (z.re + ρ)) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
            (hcont_γ.mono (Icc_subset_Icc (by linarith) le_rfl)) fun x hx ↦ ?_
          rw [interior_Icc] at hx
          have hx_in : x ∈ Icc (z.re - ρ) (z.re + ρ) := ⟨by linarith [hx.1], hx.2.le⟩
          rw [(P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x hx_in)).deriv]
          exact lt_of_lt_of_le (hanti ⟨by linarith, by linarith⟩ hx_in hx.1) hd
        have hlt : P.ergodicGrowthRateOff ((z.re + ρ : ℝ) : ℂ) < 0 := by
          rw [← hγ_z]
          exact hanti_γ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
            (by linarith)
        refine ⟨((z.re + ρ : ℝ) : ℂ), hr'_U ?_, hIcc_reg (z.re + ρ) ⟨by linarith, le_rfl⟩, ?_⟩
        · have hsub : ((z.re + ρ : ℝ) : ℂ) - z = (ρ : ℂ) := by
            rw [← hzR]; simp only [Complex.ofReal_re]; push_cast; ring
          rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hρ]
          exact lt_of_lt_of_le (half_lt_self (lt_min hr hr')) (min_le_right _ _)
        · rwa [P.ergodicGrowthRate_eq_off]
      · -- Move left: `γ'(z.re) > 0`, so `γ'(x) > 0` on `[z.re - ρ, z.re]`.
        have hd_pos : 0 < P.gammaDeriv z.re := not_le.mp hd
        have hmono_γ : StrictMonoOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ))
            (Icc (z.re - ρ) z.re) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (hcont_γ.mono (Icc_subset_Icc le_rfl (by linarith))) fun x hx ↦ ?_
          rw [interior_Icc] at hx
          have hx_in : x ∈ Icc (z.re - ρ) (z.re + ρ) := ⟨hx.1.le, by linarith [hx.2]⟩
          rw [(P.hasDerivAt_ergodicGrowthRateOff_real (hIcc_reg x hx_in)).deriv]
          exact lt_trans hd_pos (hanti hx_in ⟨by linarith, by linarith⟩ hx.2)
        have hlt : P.ergodicGrowthRateOff ((z.re - ρ : ℝ) : ℂ) < 0 := by
          rw [← hγ_z]
          exact hmono_γ (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
            (by linarith)
        refine ⟨((z.re - ρ : ℝ) : ℂ), hr'_U ?_, hIcc_reg (z.re - ρ) ⟨le_rfl, by linarith⟩, ?_⟩
        · have hsub : ((z.re - ρ : ℝ) : ℂ) - z = -(ρ : ℂ) := by
            rw [← hzR]; simp only [Complex.ofReal_re]; push_cast; ring
          rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hρ]
          exact lt_of_lt_of_le (half_lt_self (lt_min hr hr')) (min_le_right _ _)
        · rwa [P.ergodicGrowthRate_eq_off]

/-- **Theorem 3.7(2)** (exact range formulation, accounting for isolated saddle-point gaps per
Examples 3.12–3.13): `ξ̄(Γ₀) = ξ̄(ℂ_{μ(T)}) ∩ {w | Re(w) = 0}`, and similarly for `Γ₋` and `Γ₊`. -/
theorem image_gammaZero :
    P.ergodicCylinder '' P.gammaZero =
      P.ergodicCylinder '' regressivePlane P.T ∩ {w : ℂ | w.re = 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hγ⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hγ⟩
  · rintro ⟨⟨z, hz, rfl⟩, hre⟩
    exact ⟨z, ⟨hz, hre⟩, rfl⟩

theorem image_gammaNeg :
    P.ergodicCylinder '' P.gammaNeg =
      P.ergodicCylinder '' regressivePlane P.T ∩ {w : ℂ | w.re < 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hγ⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hγ⟩
  · rintro ⟨⟨z, hz, rfl⟩, hre⟩
    exact ⟨z, ⟨hz, hre⟩, rfl⟩

theorem image_gammaPos :
    P.ergodicCylinder '' P.gammaPos =
      P.ergodicCylinder '' regressivePlane P.T ∩ {w : ℂ | 0 < w.re} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hγ⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hγ⟩
  · rintro ⟨⟨z, hz, rfl⟩, hre⟩
    exact ⟨z, ⟨hz, hre⟩, rfl⟩

/-- Surjectivity of `x ↦ γ_{B^c}(x)` from the real ray `ℝ ∩ B^c` onto ALL of `ℝ`.
In particular, every real `r : ℝ` has a unique preimage `x ∈ ℝ ∩ B^c` under `ξ̄`, which proves
Theorem 3.7(3) AND guarantees unconditional existence of `Re_T(z)` in Section 4! -/
theorem ergodicCylinder_real_surj (r : ℝ) :
    ∃ x : ℝ, (x : ℂ) ∈ P.branchCutCompl ∧ P.ergodicCylinder (x : ℂ) = (r : ℂ) := by
  by_cases hsc : P.HasScattered
  · have hmax : 0 < P.muMax := P.muMax_pos_iff.mpr hsc
    obtain ⟨t₀, ht₀T, ht₀Ico, ht₀mu⟩ := P.exists_mu_eq_muMax hsc
    let u₀ : P.rsIco := ⟨t₀, ht₀T, ht₀Ico, ht₀mu.symm ▸ hmax⟩
    have hray : ∀ x : ℝ, -(P.muMax)⁻¹ < x → (x : ℂ) ∈ P.branchCutCompl := by
      intro x hx hB
      unfold branchCut at hB
      simp only [hmax, ↓reduceIte, mem_ofPred_eq, Complex.ofReal_re] at hB
      linarith
    -- Show `γ(x) → +∞` as `x → +∞` and `γ(x) → -∞` as `x ↓ -1/μ_max`.
    have hupper : ∃ x₂ : ℝ, -(P.muMax)⁻¹ < x₂ ∧ r ≤ P.ergodicGrowthRateOff (x₂ : ℂ) := by
      let x₂ : ℝ := max 1 ((Real.exp (P.L * (max r 0 + 1)) - 1) / P.muMax)
      have hx₂_pos : 0 < x₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨x₂, lt_trans (neg_lt_zero.mpr (inv_pos.mpr hmax)) hx₂_pos, ?_⟩
      rw [P.ergodicGrowthRateOff_eq_tsum (x₂ : ℂ), Complex.ofReal_re]
      have hterm_nn : ∀ t : P.rsIco, 0 ≤ Real.log ‖1 + (P.T.μ t : ℂ) * (x₂ : ℂ)‖ := by
        intro t
        have heq : 1 + (P.T.μ t : ℂ) * (x₂ : ℂ) = ((1 + P.T.μ t * x₂ : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith [t.2.2.2])]
        exact Real.log_nonneg (by nlinarith [t.2.2.2])
      have hle := (P.summable_log_norm_rsIco (x₂ : ℂ)).le_tsum u₀ (fun t _ ↦ hterm_nn t)
      have hlog_ge : P.L * (max r 0 + 1) ≤ Real.log ‖1 + (P.T.μ u₀ : ℂ) * (x₂ : ℂ)‖ := by
        have heq : 1 + (P.T.μ u₀ : ℂ) * (x₂ : ℂ) = ((1 + P.muMax * x₂ : ℝ) : ℂ) := by
          change 1 + (P.T.μ t₀ : ℂ) * (x₂ : ℂ) = _
          rw [ht₀mu]; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
        have h1 : Real.exp (P.L * (max r 0 + 1)) ≤ 1 + P.muMax * x₂ := by
          have := mul_le_mul_of_nonneg_left (le_max_right 1
            ((Real.exp (P.L * (max r 0 + 1)) - 1) / P.muMax)) hmax.le
          rw [mul_div_cancel₀ _ hmax.ne'] at this
          linarith
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hmul := mul_le_mul_of_nonneg_left (hlog_ge.trans hle) (inv_nonneg.mpr P.hL.le)
      rw [inv_mul_cancel_left₀ P.hL.ne'] at hmul
      linarith [mul_nonneg P.contDensity_nonneg hx₂_pos.le, le_max_left r 0]
    have hlower : ∃ x₁ : ℝ, -(P.muMax)⁻¹ < x₁ ∧ P.ergodicGrowthRateOff (x₁ : ℂ) ≤ r := by
      let δ : ℝ := min ((P.muMax)⁻¹ / 2) (Real.exp (P.L * (min r 0 - 1)) / P.muMax)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      let x₁ : ℝ := -(P.muMax)⁻¹ + δ
      have hx₁_gt : -(P.muMax)⁻¹ < x₁ := by dsimp only [x₁]; linarith
      have hx₁_neg : x₁ < 0 := by
        dsimp only [x₁, δ]
        linarith [min_le_left ((P.muMax)⁻¹ / 2) (Real.exp (P.L * (min r 0 - 1)) / P.muMax),
          inv_pos.mpr hmax]
      refine ⟨x₁, hx₁_gt, ?_⟩
      rw [P.ergodicGrowthRateOff_eq_tsum (x₁ : ℂ), Complex.ofReal_re]
      have hterm_np : ∀ t : P.rsIco, Real.log ‖1 + (P.T.μ t : ℂ) * (x₁ : ℂ)‖ ≤ 0 := by
        intro t
        have hpos_t : 0 < 1 + P.T.μ t * x₁ := by
          have hs := P.one_add_mu_mul_mem_slitPlane (hray x₁ hx₁_gt) t.2.1
          rw [Complex.mem_slitPlane_iff] at hs
          rcases hs with hre | him
          · simpa using hre
          · exfalso; exact him (by simp)
        have heq : 1 + (P.T.μ t : ℂ) * (x₁ : ℂ) = ((1 + P.T.μ t * x₁ : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_t]
        exact Real.log_nonpos hpos_t.le (by nlinarith [t.2.2.2])
      have hle : ∑' t : P.rsIco, Real.log ‖1 + (P.T.μ t : ℂ) * (x₁ : ℂ)‖ ≤
          Real.log ‖1 + (P.T.μ u₀ : ℂ) * (x₁ : ℂ)‖ := by
        have hneg := (P.summable_log_norm_rsIco (x₁ : ℂ)).neg.le_tsum u₀ fun t _ ↦
          neg_nonneg.mpr (hterm_np t)
        rw [tsum_neg] at hneg
        linarith
      have hlog_le : Real.log ‖1 + (P.T.μ u₀ : ℂ) * (x₁ : ℂ)‖ ≤ P.L * (min r 0 - 1) := by
        have hval : 1 + P.muMax * x₁ = P.muMax * δ := by
          dsimp only [x₁]; field_simp [hmax.ne']; ring
        have heq : 1 + (P.T.μ u₀ : ℂ) * (x₁ : ℂ) = ((P.muMax * δ : ℝ) : ℂ) := by
          change 1 + (P.T.μ t₀ : ℂ) * (x₁ : ℂ) = _
          rw [ht₀mu, ← hval]; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hmax hδ)]
        have h1 : P.muMax * δ ≤ Real.exp (P.L * (min r 0 - 1)) := by
          have := mul_le_mul_of_nonneg_left (min_le_right ((P.muMax)⁻¹ / 2)
            (Real.exp (P.L * (min r 0 - 1)) / P.muMax)) hmax.le
          rwa [mul_div_cancel₀ _ hmax.ne'] at this
        have h2 := Real.log_le_log (mul_pos hmax hδ) h1
        rwa [Real.log_exp] at h2
      have hmul := mul_le_mul_of_nonneg_left (hle.trans hlog_le) (inv_nonneg.mpr P.hL.le)
      rw [inv_mul_cancel_left₀ P.hL.ne'] at hmul
      linarith [mul_nonpos_of_nonneg_of_nonpos P.contDensity_nonneg hx₁_neg.le, min_le_left r 0]
    obtain ⟨x₁, hx₁, hle₁⟩ := hlower
    obtain ⟨x₂, hx₂, hge₂⟩ := hupper
    have hx₁₂ : x₁ ≤ x₂ := by
      by_contra hgt
      have hlt :=
        P.strictMonoOn_ergodicGrowthRateOff_real (hray x₂ hx₂) (hray x₁ hx₁) (not_le.mp hgt)
      linarith
    have hcont : ContinuousOn (fun x : ℝ ↦ P.ergodicGrowthRateOff (x : ℂ)) (Icc x₁ x₂) :=
      fun x hx ↦
        (P.hasDerivAt_ergodicGrowthRateOff_real
          (P.branchCutCompl_subset_regressivePlane
            (hray x (lt_of_lt_of_le hx₁ hx.1)))).continuousAt.continuousWithinAt
    obtain ⟨x, hxIcc, hx_eq⟩ := intermediate_value_Icc hx₁₂ hcont ⟨hle₁, hge₂⟩
    dsimp only at hx_eq
    have hxBc : (x : ℂ) ∈ P.branchCutCompl := hray x (lt_of_lt_of_le hx₁ hxIcc.1)
    refine ⟨x, hxBc, ?_⟩
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hxBc, P.ergodicCylinderOff_eq, hx_eq,
      P.ergodicFreqOff_eq_zero_of_im_eq_zero hxBc (Complex.ofReal_im x)]
    simp
  · refine ⟨r, by simp [branchCutCompl, branchCut, P.muMax_pos_iff.not.mpr hsc], ?_⟩
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl
        (by simp [branchCutCompl, branchCut, P.muMax_pos_iff.not.mpr hsc]),
      P.ergodicCylinderOff_of_not_hasScattered hsc]

/-- **Theorem 3.7(3)**: The negative real ray `Γ_c = (-1/μ_max, 0)` (or `(-∞, 0)` when `μ_max = 0`)
maps bijectively onto the negative real ray `(-∞, 0)` in `ℂ^Ω`. -/
theorem image_gammaC :
    P.ergodicCylinder '' {z : ℂ | z ∈ P.branchCutCompl ∧ z.im = 0 ∧ z.re < 0} =
      {w : ℂ | w.im = 0 ∧ w.re < 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hzBc, hzim, hzre⟩, rfl⟩
    have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hzBc, P.ergodicCylinderOff_eq,
      P.ergodicFreqOff_eq_zero_of_im_eq_zero hzBc hzim]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, mem_ofPred_eq, Complex.ofReal_im,
      Complex.ofReal_re, true_and]
    have h0Bc : ((0 : ℝ) : ℂ) ∈ P.branchCutCompl := by
      intro hB; unfold branchCut at hB; split_ifs at hB with hmax
      · have hle : (0 : ℝ) ≤ -(P.muMax)⁻¹ := by simpa using hB.2
        linarith [inv_pos.mpr hmax]
      · exact hB
    have hlt := P.strictMonoOn_ergodicGrowthRateOff_real (hzR.symm ▸ hzBc) h0Bc hzre
    have h0val : P.ergodicGrowthRateOff ((0 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_zero, ← P.ergodicCylinderOff_re, P.ergodicCylinderOff_zero,
        Complex.zero_re]
    dsimp only at hlt
    rwa [hzR, h0val] at hlt
  · rintro ⟨hwim, hwre⟩
    have hwR : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hwim])
    obtain ⟨x, hxBc, hx_eq⟩ := P.ergodicCylinder_real_surj w.re
    refine ⟨(x : ℂ), ⟨hxBc, Complex.ofReal_im x, ?_⟩, hwR ▸ hx_eq⟩
    simp only [Complex.ofReal_re]
    by_contra hx_nn
    push Not at hx_nn
    have h0Bc : ((0 : ℝ) : ℂ) ∈ P.branchCutCompl := by
      intro hB; unfold branchCut at hB; split_ifs at hB with hmax
      · have hle : (0 : ℝ) ≤ -(P.muMax)⁻¹ := by simpa using hB.2
        linarith [inv_pos.mpr hmax]
      · exact hB
    have hle := P.strictMonoOn_ergodicGrowthRateOff_real.monotoneOn h0Bc hxBc hx_nn
    have h0val : P.ergodicGrowthRateOff ((0 : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_zero, ← P.ergodicCylinderOff_re, P.ergodicCylinderOff_zero,
        Complex.zero_re]
    have hxval : P.ergodicGrowthRateOff (x : ℂ) = w.re := by
      have := congrArg Complex.re hx_eq
      rwa [P.ergodicCylinder_eq_of_mem_branchCutCompl hxBc, P.ergodicCylinderOff_re,
        Complex.ofReal_re] at this
    linarith

/-! ### Definition 3.8 & Propositions 3.9, 3.10, 3.14 -/

/-- The partial inverse `ξ̄⁻¹ : ℂ → Option ℂ` of the globally univalent ergodic cylinder
transformation `ξ̄ : ℂ_{μ(T)} → ℂ`. -/
noncomputable def ergodicCylinderInv (w : ℂ) : Option ℂ :=
  open scoped Classical in
  if h : ∃ z ∈ regressivePlane P.T, P.ergodicCylinder z = w then some h.choose else none

theorem ergodicCylinderInv_eq_some_iff {w z : ℂ} :
    P.ergodicCylinderInv w = some z ↔ z ∈ regressivePlane P.T ∧ P.ergodicCylinder z = w := by
  unfold ergodicCylinderInv
  split_ifs with h
  · constructor
    · intro heq
      cases heq
      exact h.choose_spec
    · rintro ⟨hz, hzw⟩
      congr 1
      exact P.injOn_ergodicCylinder h.choose_spec.1 hz (h.choose_spec.2.trans hzw.symm)
  · constructor
    · intro heq; cases heq
    · rintro ⟨hz, hzw⟩; exact absurd ⟨z, hz, hzw⟩ h

theorem ergodicCylinderInv_ergodicCylinder {z : ℂ} (hz : z ∈ regressivePlane P.T) :
    P.ergodicCylinderInv (P.ergodicCylinder z) = some z :=
  P.ergodicCylinderInv_eq_some_iff.mpr ⟨hz, rfl⟩

/-- **Definition 3.8**: The ergodic pure imaginary number `⊙ı ω = ξ̄⁻¹(i ω)` (as `Option ℂ`,
since isolated saddle points may leave `i ω` outside `range ξ̄`). -/
noncomputable def ergodicPureIm (ω : ℝ) : Option ℂ :=
  P.ergodicCylinderInv (Complex.I * (ω : ℂ))

theorem ergodicPureIm_eq_some_iff {ω : ℝ} {z : ℂ} :
    P.ergodicPureIm ω = some z ↔ z ∈ P.gammaZero ∧ P.ergodicFreq z = ω := by
  rw [ergodicPureIm, P.ergodicCylinderInv_eq_some_iff]
  constructor
  · rintro ⟨hz, heq⟩
    refine ⟨⟨hz, ?_⟩, ?_⟩
    · unfold ergodicGrowthRate; rw [heq]; simp
    · unfold ergodicFreq; rw [heq]; simp
  · rintro ⟨⟨hz, hre⟩, him⟩
    refine ⟨hz, Complex.ext ?_ ?_⟩
    · simpa [ergodicGrowthRate] using hre
    · simpa [ergodicFreq] using him

/-- **Proposition 3.10**: `Γ₀` is symmetric about `ℝ`, and for `⊙ı ω ∉ ℝ`,
`⊙ı (-ω) = conj (⊙ı ω)`. -/
theorem conj_mem_gammaZero {z : ℂ} (hz : z ∈ P.gammaZero) (him : z.im ≠ 0) :
    starRingEnd ℂ z ∈ P.gammaZero := by
  have hzBc : z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him hB.1
    · exact hB
  have hczBc : starRingEnd ℂ z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him (by simpa using hB.1)
    · exact hB
  refine ⟨P.branchCutCompl_subset_regressivePlane hczBc, ?_⟩
  rw [P.ergodicGrowthRate_eq_off, P.ergodicGrowthRateOff_conj hzBc, ← P.ergodicGrowthRate_eq_off]
  exact hz.2

theorem ergodicPureIm_neg {ω : ℝ} {z : ℂ} (hz : P.ergodicPureIm ω = some z) (him : z.im ≠ 0) :
    P.ergodicPureIm (-ω) = some (starRingEnd ℂ z) := by
  obtain ⟨hz0, hfreq⟩ := P.ergodicPureIm_eq_some_iff.mp hz
  have hzBc : z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him hB.1
    · exact hB
  have hczBc : starRingEnd ℂ z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him (by simpa using hB.1)
    · exact hB
  refine P.ergodicPureIm_eq_some_iff.mpr ⟨P.conj_mem_gammaZero hz0 him, ?_⟩
  unfold ergodicFreq
  rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hczBc, P.ergodicCylinderOff_conj hzBc,
    Complex.conj_im, ← P.ergodicCylinder_eq_of_mem_branchCutCompl hzBc]
  exact congrArg Neg.neg hfreq

/-- Helper: graininess at `partialSum μs k` on `discretePeriodic μs hpos hne` is `μs[k]`. -/
theorem discretePeriodic_mu_partialSum (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m) (hne : μs ≠ [])
    (k : ℕ) (hk : k < μs.length) :
    (discretePeriodic μs hpos hne).T.μ (partialSum μs k) = μs[k] := by
  let P := discretePeriodic μs hpos hne
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  have hpts_mem : ∀ j : ℕ, j ≤ μs.length → partialSum μs j ∈ P.T := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [partialSum, List.take_length, P] using P.L_mem
    · refine ⟨j, ?_⟩
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  have hlt_step : partialSum μs k < partialSum μs (k + 1) :=
    partialSum_strictMono hpos (Nat.lt_succ_self k) hk
  have hex : ∃ s ∈ P.T, partialSum μs k < s :=
    ⟨partialSum μs (k + 1), hpts_mem (k + 1) hk, hlt_step⟩
  have hσ : P.T.σ (partialSum μs k) = partialSum μs (k + 1) := by
    rw [P.T.sigma_eq_sInf hex]
    apply le_antisymm
    · exact csInf_le ⟨partialSum μs k, fun _ hs ↦ hs.2.le⟩ ⟨hpts_mem (k + 1) hk, hlt_step⟩
    · refine le_csInf hex ?_
      rintro s ⟨⟨m, rfl⟩, hkm⟩
      dsimp only at hkm ⊢
      have hm_gt : k < m := by
        by_contra hle
        push Not at hle
        have hmlt : m < μs.length := lt_of_le_of_lt hle hk
        have hm_eq : ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length) =
            partialSum μs m := by simp [Nat.div_eq_of_lt hmlt, Nat.mod_eq_of_lt hmlt]
        rw [hm_eq] at hkm
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact lt_irrefl _ hkm
        · exact not_lt.mpr (partialSum_strictMono hpos hlt hk.le).le hkm
      have hm_ge : k + 1 ≤ m := Nat.succ_le_of_lt hm_gt
      by_cases hmlt : m < μs.length
      · have hm_eq : ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length) =
            partialSum μs m := by simp [Nat.div_eq_of_lt hmlt, Nat.mod_eq_of_lt hmlt]
        rw [hm_eq]
        rcases eq_or_lt_of_le hm_ge with rfl | hlt
        · exact le_rfl
        · exact (partialSum_strictMono hpos hlt hmlt.le).le
      · push Not at hmlt
        have hdiv : 1 ≤ m / μs.length := (Nat.le_div_iff_mul_le hlen).mpr (by omega)
        have hL_le : μs.sum ≤
            ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length) := by
          have h1 : (1 : ℝ) * μs.sum ≤ ((m / μs.length : ℕ) : ℝ) * μs.sum := by
            have hLpos : 0 < μs.sum := P.hL
            have hdiv' : (1 : ℝ) ≤ (m / μs.length : ℕ) := by exact_mod_cast hdiv
            nlinarith
          have hnn : 0 ≤ partialSum μs (m % μs.length) := by
            rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
            · simp [h0, partialSum_zero]
            · simpa [partialSum_zero] using
                (partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le
          linarith
        have hstep_le : partialSum μs (k + 1) ≤ μs.sum := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with heq | hlt
          · rw [← Nat.succ_eq_add_one, heq, partialSum, List.take_length]
          · simpa [partialSum, List.take_length] using
              (partialSum_strictMono hpos hlt le_rfl).le
        exact hstep_le.trans hL_le
  unfold TimeScale.μ
  rw [hσ, partialSum_succ hk]
  ring

/-- **Proposition 3.9**: On a discrete periodic time scale `𝕋_{μ₁,…,μₙ}` with `μ_min = min_k μ_k`,
the stability boundary `Γ₀` is bounded inside the closed Hilger disk
`‖z + 1/μ_min‖ ≤ 1/μ_min` (equivalently `2 Re(z) + ‖z‖² μ_min ≤ 0`). -/
theorem discretePeriodic_gammaZero_bounded (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m) (hne : μs ≠ []) :
    ∃ μ_min > 0, (∀ m ∈ μs, μ_min ≤ m) ∧
      ∀ z ∈ (discretePeriodic μs hpos hne).gammaZero,
        ‖z + ((μ_min⁻¹ : ℝ) : ℂ)‖ ≤ μ_min⁻¹ := by
  let P := discretePeriodic μs hpos hne
  let F : Finset ℝ := μs.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil μs hne
    exact ⟨m, List.mem_toFinset.mpr hm⟩
  let μ_min : ℝ := F.inf' hFne id
  have hmin_pos : 0 < μ_min := by
    rw [Finset.lt_inf'_iff]
    intro m hm
    exact hpos m (List.mem_toFinset.mp hm)
  have hmin_le : ∀ m ∈ μs, μ_min ≤ m := fun m hm ↦ Finset.inf'_le id (List.mem_toFinset.mpr hm)
  refine ⟨μ_min, hmin_pos, hmin_le, fun z hz ↦ ?_⟩
  have hz_reg : z ∈ regressivePlane P.T := hz.1
  have hγ0 : P.ergodicGrowthRateOff z = 0 := P.ergodicGrowthRate_eq_off z ▸ hz.2
  -- Expand `0 = L * γ_{B^c}(z) = ∑ k : Fin μs.length, log ‖1 + μs[k] * z‖`.
  have hsum0 : ∑ k : Fin μs.length, Real.log ‖1 + (μs[k.1] : ℂ) * z‖ = 0 := by
    have h1 : P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L = 0 := by
      unfold ergodicGrowthRateOff at hγ0
      exact (mul_eq_zero.mp hγ0).resolve_left (inv_ne_zero P.hL.ne')
    rw [discretePeriodic_deltaIntegral] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
    rw [discretePeriodic_mu_partialSum μs hpos hne k.1 k.2, smul_eq_mul,
      hilgerGrowthRate_of_ne_zero hkpos.ne', mul_div_cancel₀ _ hkpos.ne']
  -- Lower bound each `log ‖1 + μ_k z‖ ≥ (μ_k / (2 ‖1 + μ_k z‖²)) * (2 z.re + ‖z‖² μ_min)`.
  have hterm : ∀ k : Fin μs.length,
      (μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)) * (2 * z.re + ‖z‖ ^ 2 * μ_min) ≤
        Real.log ‖1 + (μs[k.1] : ℂ) * z‖ := by
    intro k
    have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
    have hpts_mem : partialSum μs k.1 ∈ P.T := by
      refine ⟨k.1, ?_⟩
      simp [Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]
    have hne_z : 1 + (μs[k.1] : ℂ) * z ≠ 0 := by
      rw [← discretePeriodic_mu_partialSum μs hpos hne k.1 k.2]
      exact hz_reg _ hpts_mem
    have hnorm_pos : 0 < ‖1 + (μs[k.1] : ℂ) * z‖ := norm_pos_iff.mpr hne_z
    have hsq_pos : 0 < ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hlog_ge : 1 - (‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)⁻¹ ≤
        Real.log (‖1 + (μs[k.1] : ℂ) * z‖ ^ 2) :=
      Real.one_sub_inv_le_log_of_pos hsq_pos
    rw [Real.log_pow] at hlog_ge
    have hsq_exp : ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2 - 1 = μs[k.1] * (2 * z.re + ‖z‖ ^ 2 * μs[k.1]) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add]
      ring
    have h1 : (μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)) * (2 * z.re + ‖z‖ ^ 2 * μs[k.1]) ≤
        Real.log ‖1 + (μs[k.1] : ℂ) * z‖ := by
      have heq : 1 - (‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)⁻¹ =
          2 * ((μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)) * (2 * z.re + ‖z‖ ^ 2 * μs[k.1])) := by
        field_simp [hsq_pos.ne']
        linarith [hsq_exp]
      push_cast at hlog_ge
      linarith
    have h2 : 2 * z.re + ‖z‖ ^ 2 * μ_min ≤ 2 * z.re + ‖z‖ ^ 2 * μs[k.1] := by
      gcongr
      exact hmin_le _ (List.getElem_mem k.2)
    have hcoeff_nn : 0 ≤ μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_left h2 hcoeff_nn).trans h1
  have hsum_le : (∑ k : Fin μs.length, μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2)) *
      (2 * z.re + ‖z‖ ^ 2 * μ_min) ≤ 0 := by
    rw [Finset.sum_mul, ← hsum0]
    exact Finset.sum_le_sum fun k _ ↦ hterm k
  have hwt_pos : 0 < ∑ k : Fin μs.length, μs[k.1] / (2 * ‖1 + (μs[k.1] : ℂ) * z‖ ^ 2) := by
    have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
    have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
    have hpts_mem : partialSum μs k.1 ∈ P.T :=
      ⟨k.1, by simp [Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]⟩
    have hne_z : 1 + (μs[k.1] : ℂ) * z ≠ 0 := by
      rw [← discretePeriodic_mu_partialSum μs hpos hne k.1 k.2]
      exact hz_reg _ hpts_mem
    exact div_pos hkpos (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hne_z)))
  have hquad : 2 * z.re + ‖z‖ ^ 2 * μ_min ≤ 0 :=
    nonpos_of_mul_nonpos_right hsum_le hwt_pos
  -- Rewrite `2 Re(z) + ‖z‖² μ_min ≤ 0` as `‖z + μ_min⁻¹‖ ≤ μ_min⁻¹`.
  have hsq_le : ‖z + ((μ_min⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤ (μ_min⁻¹) ^ 2 := by
    have heq : ‖z + ((μ_min⁻¹ : ℝ) : ℂ)‖ ^ 2 - (μ_min⁻¹) ^ 2 =
        μ_min⁻¹ * (2 * z.re + ‖z‖ ^ 2 * μ_min) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      field_simp [hmin_pos.ne']
      ring
    have hnp : μ_min⁻¹ * (2 * z.re + ‖z‖ ^ 2 * μ_min) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmin_pos.le) hquad
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hmin_pos.le)).mp hsq_le

/-- **Proposition 3.14 (Nyquist Frequency Bound)**: On `𝕋_{μ₁,…,μ_N}` with period `L = ∑ μ_k`
and average step `a = L / N`, every `z ∈ ℂ_{μ(T)}` satisfies `-π / a < ω(z) ≤ π / a`. -/
theorem discretePeriodic_ergodicFreq_bounds (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m)
    (hne : μs ≠ []) {z : ℂ} (hz : z ∈ regressivePlane (discretePeriodic μs hpos hne).T) :
    -(Real.pi / ((discretePeriodic μs hpos hne).L / (μs.length : ℝ))) <
      (discretePeriodic μs hpos hne).ergodicFreq z ∧
    (discretePeriodic μs hpos hne).ergodicFreq z ≤
      Real.pi / ((discretePeriodic μs hpos hne).L / (μs.length : ℝ)) := by
  let P := discretePeriodic μs hpos hne
  let a := P.L / (μs.length : ℝ)
  change -(Real.pi / a) < P.ergodicFreq z ∧ P.ergodicFreq z ≤ Real.pi / a
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  have hlenR : (0 : ℝ) < (μs.length : ℝ) := Nat.cast_pos.mpr hlen
  have ha_eq : Real.pi / a = (μs.length : ℝ) * Real.pi / P.L := by
    dsimp only [a]
    field_simp [P.hL.ne', hlenR.ne']
  have hfreq_off : ∀ w : ℂ, P.ergodicFreqOff w =
      P.L⁻¹ * ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * w).arg := by
    intro w
    unfold ergodicFreqOff
    rw [discretePeriodic_deltaIntegral]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkpos : 0 < μs[k.1] := hpos _ (List.getElem_mem k.2)
    rw [discretePeriodic_mu_partialSum μs hpos hne k.1 k.2, smul_eq_mul,
      hilgerFrequency_of_ne_zero hkpos.ne', mul_div_cancel₀ _ hkpos.ne']
  rw [ha_eq]
  by_cases hBc : z ∈ P.branchCutCompl
  · unfold ergodicFreq
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hBc, P.ergodicCylinderOff_im, hfreq_off z]
    have hgt : -((μs.length : ℝ) * Real.pi) <
        ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z).arg := by
      have h1 : ∑ _k : Fin μs.length, (-Real.pi) <
          ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z).arg :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
          fun k _ ↦ Complex.neg_pi_lt_arg _
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hle : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z).arg ≤ (μs.length : ℝ) * Real.pi := by
      have h1 : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * z).arg ≤
          ∑ _k : Fin μs.length, Real.pi :=
        Finset.sum_le_sum fun k _ ↦ Complex.arg_le_pi _
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    constructor
    · rw [div_eq_inv_mul, ← mul_neg]
      exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr P.hL)
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr P.hL.le)
  · -- On the branch cut `B \ {-1/μ_n}`, `P.contDensity = 0` so on `I₀` we get `+Nπ/L` and on `I_n`
    -- we get `±kπ/L` with `0 < k < N`!
    have hB : z ∈ P.branchCut := by simpa [branchCutCompl] using hBc
    have hzim : z.im = 0 := by
      unfold branchCut at hB; split_ifs at hB with hmax
      · exact hB.1
      · exact hB.elim
    have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
    have hx : z.re ∈ P.puncturedCutReal := ⟨hzR.symm ▸ hB, hzR.symm ▸ hz⟩
    have hp0 : P.contDensity = 0 := by
      -- `P.T` is countable (range of `pts : ℕ → ℝ`), so `volume P.T = 0`!
      unfold contDensity
      have hcount : (P.T : Set ℝ).Countable := countable_range _
      have hnull : volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ)) = 0 :=
        measure_mono_null inter_subset_right (hcount.measure_zero volume)
      simp [hnull]
    have hω_le : P.ergodicFreqOff (z.re : ℂ) ≤ (μs.length : ℝ) * Real.pi / P.L := by
      rw [hfreq_off (z.re : ℂ)]
      have hle : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg ≤
          (μs.length : ℝ) * Real.pi := by
        have h1 : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg ≤
            ∑ _k : Fin μs.length, Real.pi :=
          Finset.sum_le_sum fun k _ ↦ Complex.arg_le_pi _
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr P.hL.le)
    unfold ergodicFreq
    rw [P.ergodicCylinder_eq_of_mem_branchCut hB]
    unfold ergodicCylinderOnCut
    by_cases hleft : ∀ t : P.rsIco, 1 + P.T.μ t * z.re < 0
    · simp only [eq_true hleft, hp0, true_or, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
        zero_add]
      exact ⟨lt_trans (neg_lt_zero.mpr (by positivity [Real.pi_pos, P.hL]))
        (P.ergodicFreqOff_real_pos hx), hω_le⟩
    · -- There exists `t ∈ P.rsIco` with `1 + μ(t) * z.re ≥ 0`, hence `> 0`, so `arg = 0 < π`!
      push Not at hleft
      obtain ⟨t, ht_ge⟩ := hleft
      -- Find `k : Fin μs.length` with `partialSum μs k = t.1`.
      obtain ⟨m, hm⟩ := t.2.1
      have hdiv0 : m / μs.length = 0 := by
        by_contra hne0
        have h1 : 1 ≤ m / μs.length := Nat.pos_of_ne_zero hne0
        have hnn : 0 ≤ partialSum μs (m % μs.length) := by
          rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
          · simp [h0, partialSum_zero]
          · simpa [partialSum_zero] using (partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le
        have hgeL : μs.sum ≤
            ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length) := by
          have h1' : (1 : ℝ) ≤ (m / μs.length : ℕ) := by exact_mod_cast h1
          have hLpos : 0 < μs.sum := P.hL
          nlinarith
        dsimp only at hm
        linarith [t.2.2.1.2, show P.L = μs.sum from rfl]
      have hmlt : m < μs.length := (Nat.div_eq_zero_iff_lt hlen).mp hdiv0
      have hteq : (t : ℝ) = partialSum μs m := by
        dsimp only at hm
        rw [← hm, hdiv0, Nat.mod_eq_of_lt hmlt]
        simp
      have hmu_eq : P.T.μ t = μs[m] := by
        rw [hteq, discretePeriodic_mu_partialSum μs hpos hne m hmlt]
      have harg0 : (1 + (μs[m] : ℂ) * (z.re : ℂ)).arg < Real.pi := by
        have heq : 1 + (μs[m] : ℂ) * (z.re : ℂ) = ((1 + μs[m] * z.re : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.arg_ofReal_of_nonneg (hmu_eq ▸ ht_ge)]
        exact Real.pi_pos
      have hω_lt : P.ergodicFreqOff (z.re : ℂ) < (μs.length : ℝ) * Real.pi / P.L := by
        rw [hfreq_off (z.re : ℂ)]
        have hlt_sum : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg <
            (μs.length : ℝ) * Real.pi := by
          have h1 : ∑ k : Fin μs.length, (1 + (μs[k.1] : ℂ) * (z.re : ℂ)).arg <
              ∑ _k : Fin μs.length, Real.pi :=
            Finset.sum_lt_sum (fun k _ ↦ Complex.arg_le_pi _)
              ⟨⟨m, hmlt⟩, Finset.mem_univ _, harg0⟩
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
        rw [div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr P.hL)
      have hnot : ¬∀ t : P.rsIco, 1 + P.T.μ t * z.re < 0 := by
        intro hall; linarith [hall t]
      simp only [hnot, ↓reduceIte]
      split_ifs
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
        exact ⟨neg_lt_neg hω_lt,
          le_trans (neg_nonpos.mpr (P.ergodicFreqOff_real_pos hx).le)
            (by positivity [Real.pi_pos, P.hL])⟩
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_mul, one_mul, zero_add]
        exact ⟨lt_trans (neg_lt_zero.mpr (by positivity [Real.pi_pos, P.hL]))
          (P.ergodicFreqOff_real_pos hx), hω_lt.le⟩

end PeriodicTimeScale

end ErgodicPlane
