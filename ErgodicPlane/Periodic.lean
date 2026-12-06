/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import ErgodicPlane.HilgerPlane

/-!
# Periodic Time Scales, Ergodic Growth Rate, and Ergodic Frequency

This file formalizes Definition 1.6, Remark 1.7, Section 2, and the periodic case of
Theorem 1.4 (Pötzsche–Siegmund–Wirth) from John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale* (EJDE 2026).

## Main definitions

* `ErgodicPlane.PeriodicTimeScale`: a time scale `T` satisfying Assumption (P): periodic with
  period `L > 0`, `0 ∈ T`, `t ∈ T → t + L ∈ T`, and `μ(t + L) = μ(t)` for all `t ∈ T`.
* `ErgodicPlane.PeriodicTimeScale.muMax`: the maximum graininess `μ_max = max {μ(t) | t ∈ T}`.
* `ErgodicPlane.regressivePlane T` (`ℂ_{μ(T)}`): `{z ∈ ℂ | ∀ t ∈ T, 1 + μ(t) z ≠ 0}`.
* `ErgodicPlane.PeriodicTimeScale.branchCut` (`B`) and `branchCutCompl` (`B^c`).
* `ErgodicPlane.ergodicGrowthRateOn`, `ErgodicPlane.ergodicFreqOn` (eqs. (2.2)–(2.3)).
* `ErgodicPlane.PeriodicTimeScale.ergodicGrowthRateOff` (`γ_{B^c}`, eq. (2.7)) and
  `ErgodicPlane.PeriodicTimeScale.ergodicFreqOff` (`ω_{B^c}`, eq. (2.8)).
* `ErgodicPlane.PeriodicTimeScale.discretePeriodic` (`𝕋_{μ₁,…,μₙ}`, Remark 1.7(1)).
* `ErgodicPlane.PeriodicTimeScale.unionIntervals` (`ℙ_{a,b}`, Remark 1.7(2)).

## Main results

* `ErgodicPlane.PeriodicTimeScale.add_period_mem_iff`: for `t ≥ 0`, `t + L ∈ T ↔ t ∈ T`.
* `ErgodicPlane.PeriodicTimeScale.exists_mem_Ico_mu_eq`: every graininess value `μ(t)` (`t ∈ T`)
  already occurs in `[0, L) ∩ T`.
* `ErgodicPlane.PeriodicTimeScale.finite_Ico_mu_ge`: for every `ε > 0`, only finitely many
  `t ∈ [0, L) ∩ T` satisfy `ε ≤ μ(t)`.
* `ErgodicPlane.deltaExp_eq_exp_ergodic` (**Equation (2.1)**): polar decomposition of `e_z(t, t₀)`
  in terms of ergodic growth rate and ergodic frequency.
* `ErgodicPlane.PeriodicTimeScale.tendsto_ergodicGrowthRateOn`,
  `ErgodicPlane.PeriodicTimeScale.tendsto_ergodicFreqOn`: convergence of finite-horizon averages
  to the single-period averages under (P).
* `ErgodicPlane.PeriodicTimeScale.exponentiallyStable_iff` (**Theorem 1.4 under (P)**):
  exponential stability of `x^Δ = z x` on `[0, ∞) ∩ T` iff `γ_{B^c}(z) < 0` (for `z ∈ ℂ_{μ(T)}`).
-/

@[expose] public section

open Set Filter Topology Real Complex MeasureTheory TimeScale

namespace ErgodicPlane

/-! ### Periodic time scales (Definition 1.6 & Assumption (P)) -/

/-- A time scale satisfying Assumption (P) (Definition 1.6 & p. 6):
periodic with period `L > 0`, containing `0`, such that `t ∈ T → t + L ∈ T` and
`μ(t + L) = μ(t)` for all `t ∈ T`. -/
structure PeriodicTimeScale where
  /-- The underlying time scale `T`. -/
  T : TimeScale
  /-- The period `L > 0`. -/
  L : ℝ
  /-- Positivity of the period `L`. -/
  hL : 0 < L
  /-- `0 ∈ T` (Assumption (P)). -/
  zero_mem : (0 : ℝ) ∈ T
  /-- Forward shift invariance: `t ∈ T → t + L ∈ T`. -/
  add_period_mem : ∀ ⦃t : ℝ⦄, t ∈ T → t + L ∈ T
  /-- Periodicity of the graininess: `μ(t + L) = μ(t)` for all `t ∈ T`. -/
  mu_add_period : ∀ ⦃t : ℝ⦄, t ∈ T → T.μ (t + L) = T.μ t

/-- The set of all regressive complex numbers `ℂ_{μ(T)} = {z ∈ ℂ | ∀ t ∈ T, 1 + μ(t) * z ≠ 0}`. -/
def regressivePlane (T : TimeScale) : Set ℂ :=
  {z : ℂ | ∀ t ∈ T, 1 + (T.μ t : ℂ) * z ≠ 0}

namespace PeriodicTimeScale

variable (P : PeriodicTimeScale)

theorem sigma_add_period {t : ℝ} (ht : t ∈ P.T) : P.T.σ (t + P.L) = P.T.σ t + P.L := by
  have h := P.mu_add_period ht
  unfold TimeScale.μ at h
  linarith

theorem add_nsmul_mem {t : ℝ} (ht : t ∈ P.T) (n : ℕ) : t + (n : ℝ) * P.L ∈ P.T := by
  induction n with
  | zero => simpa using ht
  | succ k ih =>
    have heq : t + ((k + 1 : ℕ) : ℝ) * P.L = (t + (k : ℝ) * P.L) + P.L := by push_cast; ring
    rw [heq]
    exact P.add_period_mem ih

theorem mu_add_nsmul {t : ℝ} (ht : t ∈ P.T) (n : ℕ) : P.T.μ (t + (n : ℝ) * P.L) = P.T.μ t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : t + ((k + 1 : ℕ) : ℝ) * P.L = (t + (k : ℝ) * P.L) + P.L := by push_cast; ring
    rw [heq, P.mu_add_period (P.add_nsmul_mem ht k), ih]

theorem nsmul_mem (n : ℕ) : (n : ℝ) * P.L ∈ P.T := by
  simpa using P.add_nsmul_mem P.zero_mem n

theorem L_mem : P.L ∈ P.T := by
  simpa using P.nsmul_mem 1

/-- Every periodic time scale is unbounded above, so `T^κ = T`. -/
theorem kappa_eq_self : P.T.kappa = (P.T : Set ℝ) :=
  P.T.kappa_eq_self_of_no_max fun t ht ↦ ⟨t + P.L, P.add_period_mem ht, by linarith [P.hL]⟩

/-- For `t ≥ 0`, if `t + L ∈ T` then `t ∈ T`. This follows directly from Definition 1.6:
a point in `(u, σ(u)) + L` would force `μ(u + L) < μ(u)`. -/
theorem mem_of_add_period_mem {t : ℝ} (ht0 : 0 ≤ t) (htL : t + P.L ∈ P.T) : t ∈ P.T := by
  by_contra ht
  have h0t : 0 < t := lt_of_le_of_ne ht0 fun h ↦ ht (h ▸ P.zero_mem)
  have hex : ∃ s ∈ P.T, s < t := ⟨0, P.zero_mem, h0t⟩
  set u : ℝ := P.T.ρ t
  have huT : u ∈ P.T := by
    rw [show u = sSup {s : ℝ | s ∈ P.T ∧ s < t} from P.T.rho_eq_sSup hex]
    have hne : {s : ℝ | s ∈ P.T ∧ s < t}.Nonempty := ⟨0, P.zero_mem, h0t⟩
    have hbdd : BddAbove {s : ℝ | s ∈ P.T ∧ s < t} := ⟨t, fun _ hs ↦ hs.2.le⟩
    have hsub : {s : ℝ | s ∈ P.T ∧ s < t} ⊆ (P.T : Set ℝ) := fun _ hs ↦ hs.1
    exact closure_minimal hsub P.T.isClosed (csSup_mem_closure hne hbdd)
  have hut : u < t := lt_of_le_of_ne (P.T.rho_le t) fun heq ↦ ht (heq ▸ huT)
  have htσ : t < P.T.σ u := by
    have hle : t ≤ P.T.σ u := by
      have hex_u : ∃ s ∈ P.T, u < s := ⟨t + P.L, htL, by linarith [P.hL]⟩
      rw [P.T.sigma_eq_sInf hex_u]
      refine le_csInf ⟨t + P.L, htL, by linarith [P.hL]⟩ ?_
      rintro s ⟨hsT, hus⟩
      by_contra hst
      have hst' : s < t := not_le.mp hst
      exact not_le.mpr hus (P.T.le_rho_of_lt hsT hst')
    exact lt_of_le_of_ne hle fun heq ↦ ht (heq ▸ P.T.sigma_mem huT)
  have huLT : u + P.L ∈ P.T := P.add_period_mem huT
  have hlt1 : u + P.L < t + P.L := by linarith
  have hlt2 : t + P.L < P.T.σ (u + P.L) := by
    rw [P.sigma_add_period huT]
    linarith
  exact P.T.not_mem_of_lt_of_lt_sigma hlt1 hlt2 htL

/-- Exact shift equivalence on `[0, ∞)`: `t + L ∈ T ↔ t ∈ T`. -/
theorem add_period_mem_iff {t : ℝ} (ht0 : 0 ≤ t) : t + P.L ∈ P.T ↔ t ∈ P.T :=
  ⟨P.mem_of_add_period_mem ht0, fun h ↦ P.add_period_mem h⟩

theorem add_nsmul_mem_iff {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    t + (n : ℝ) * P.L ∈ P.T ↔ t ∈ P.T := by
  induction n with
  | zero => simp
  | succ k ih =>
    have heq : t + ((k + 1 : ℕ) : ℝ) * P.L = (t + (k : ℝ) * P.L) + P.L := by push_cast; ring
    have hnn : 0 ≤ t + (k : ℝ) * P.L := by positivity [P.hL.le]
    rw [heq, P.add_period_mem_iff hnn, ih]

/-- Every point `t ∈ T` (even `t < 0`) shares its graininess with a point `r ∈ [0, L) ∩ T`. -/
theorem exists_mem_Ico_mu_eq {t : ℝ} (ht : t ∈ P.T) :
    ∃ r ∈ Ico (0 : ℝ) P.L, r ∈ P.T ∧ P.T.μ r = P.T.μ t := by
  -- First shift `t` up into `[0, ∞)` by adding `m * L`.
  obtain ⟨m, hm⟩ := exists_nat_gt (-t / P.L)
  have ht_pos : 0 ≤ t + (m : ℝ) * P.L := by
    have h1 : -t < (m : ℝ) * P.L := (div_lt_iff₀ P.hL).mp hm
    linarith
  have ht_mem : t + (m : ℝ) * P.L ∈ P.T := P.add_nsmul_mem ht m
  have ht_mu : P.T.μ (t + (m : ℝ) * P.L) = P.T.μ t := P.mu_add_nsmul ht m
  -- Now reduce modulo `L` into `[0, L)`.
  set s := t + (m : ℝ) * P.L
  set k : ℕ := ⌊s / P.L⌋₊
  have hk_le : (k : ℝ) ≤ s / P.L := Nat.floor_le (div_nonneg ht_pos P.hL.le)
  have hk_lt : s / P.L < (k : ℝ) + 1 := Nat.lt_floor_add_one (s / P.L)
  let r := s - (k : ℝ) * P.L
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    have := (le_div_iff₀ P.hL).mp hk_le
    linarith
  have hrL : r < P.L := by
    dsimp only [r]
    have := (div_lt_iff₀ P.hL).mp hk_lt
    linarith
  have hs_eq : r + (k : ℝ) * P.L = s := by dsimp only [r]; ring
  have hrT : r ∈ P.T := (P.add_nsmul_mem_iff hr0 k).mp (hs_eq ▸ ht_mem)
  have hr_mu : P.T.μ r = P.T.μ t := by
    rw [← ht_mu, ← hs_eq, P.mu_add_nsmul hrT k]
  exact ⟨r, ⟨hr0, hrL⟩, hrT, hr_mu⟩

/-! ### Translation invariance of `deltaMeasure` and `deltaIntegral` on `[0, ∞)` -/

/-- Shifting `[a, b)` by `+ L` (`0 ≤ a`) pushes forward `μ_Δ|_{[a, b)}` to `μ_Δ|_{[a+L, b+L)}`. -/
theorem deltaMeasure_map_add_period {a b : ℝ} (ha0 : 0 ≤ a) :
    Measure.map (fun t ↦ t + P.L) (P.T.deltaMeasure.restrict (Ico a b)) =
      P.T.deltaMeasure.restrict (Ico (a + P.L) (b + P.L)) := by
  have hmeas_add : Measurable (fun t : ℝ ↦ t + P.L) := measurable_id.add_const P.L
  ext s hs
  rw [Measure.map_apply hmeas_add hs, Measure.restrict_apply (hmeas_add hs),
    Measure.restrict_apply hs]
  have hpre : (fun t ↦ t + P.L) ⁻¹' s ∩ Ico a b =
      (fun t ↦ t + P.L) ⁻¹' (s ∩ Ico (a + P.L) (b + P.L)) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre]
  have hs' : MeasurableSet (s ∩ Ico (a + P.L) (b + P.L)) := hs.inter measurableSet_Ico
  rw [TimeScale.deltaMeasure, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    Measure.restrict_apply (hmeas_add hs'), Measure.restrict_apply hs',
    Measure.sum_apply _ (hmeas_add hs'), Measure.sum_apply _ hs']
  congr 1
  · -- Lebesgue volume part: translation invariance of `volume` + `t + L ∈ T ↔ t ∈ T` on `[a, ∞)`.
    have hset : (fun t ↦ t + P.L) ⁻¹' (s ∩ Ico (a + P.L) (b + P.L)) ∩ (P.T : Set ℝ) =
        (fun t ↦ t + P.L) ⁻¹' (s ∩ Ico (a + P.L) (b + P.L) ∩ (P.T : Set ℝ)) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨⟨hts, hta, htb⟩, htT⟩
        exact ⟨⟨hts, hta, htb⟩, P.add_period_mem htT⟩
      · rintro ⟨⟨hts, hta, htb⟩, htLT⟩
        have ht0 : 0 ≤ t := by linarith
        exact ⟨⟨hts, hta, htb⟩, P.mem_of_add_period_mem ht0 htLT⟩
    rw [hset]
    exact measure_preimage_add_right volume P.L (s ∩ Ico (a + P.L) (b + P.L) ∩ (P.T : Set ℝ))
  · -- Discrete right-scattered sum part: reindex via `t ↦ t + L`.
    have hshift_rs : ∀ t : P.T.rightScatteredSet, t.1 + P.L ∈ P.T.rightScatteredSet := by
      intro ⟨t, hrs⟩
      refine ⟨P.add_period_mem hrs.mem, ?_⟩
      rw [P.sigma_add_period hrs.mem]
      linarith [hrs.lt_sigma]
    have hback_rs : ∀ u : P.T.rightScatteredSet, a + P.L ≤ u.1 →
        u.1 - P.L ∈ P.T.rightScatteredSet := by
      intro ⟨u, hrs⟩ hua
      have hu0 : 0 ≤ u - P.L := by linarith
      have huL : (u - P.L) + P.L = u := sub_add_cancel u P.L
      have hmem : u - P.L ∈ P.T := P.mem_of_add_period_mem hu0 (huL.symm ▸ hrs.mem)
      have hμ : P.T.μ (u - P.L) = P.T.μ u := by
        have := P.mu_add_period hmem
        rw [huL] at this
        exact this.symm
      exact ⟨hmem, (P.T.mu_pos_iff _).mp (hμ.symm ▸ hrs.mu_pos)⟩
    let e : P.T.rightScatteredSet → P.T.rightScatteredSet := fun t ↦ ⟨t.1 + P.L, hshift_rs t⟩
    have he_inj : Function.Injective e := fun t₁ t₂ h ↦
      Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    -- Compare the two `tsum`s by showing terms outside `range e` vanish.
    have htsum :
        (∑' u : P.T.rightScatteredSet,
          (ENNReal.ofReal (P.T.μ u) • Measure.dirac (u : ℝ)) (s ∩ Ico (a + P.L) (b + P.L))) =
        ∑' t : P.T.rightScatteredSet,
          (ENNReal.ofReal (P.T.μ (e t)) • Measure.dirac ((e t) : ℝ))
            (s ∩ Ico (a + P.L) (b + P.L)) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ e x.1) ?_ ?_ ?_
      · intro x y hxy
        exact Subtype.ext (he_inj hxy)
      · intro u hu
        have hu_mem : (u : ℝ) ∈ s ∩ Ico (a + P.L) (b + P.L) := by
          by_contra hnot
          simp only [Function.mem_support, ne_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ hs', hnot, Set.indicator_of_notMem, not_false_eq_true,
            mul_zero] at hu
          exact hu trivial
        let t : P.T.rightScatteredSet := ⟨u.1 - P.L, hback_rs u hu_mem.2.1⟩
        have heq : e t = u := Subtype.ext (sub_add_cancel u.1 P.L)
        refine ⟨⟨t, ?_⟩, heq⟩
        simp only [Function.mem_support, ne_eq]
        rwa [heq]
      · intro _
        rfl
    rw [htsum]
    congr 1
    ext t
    simp only [e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hmeas_add hs'), Measure.dirac_apply' _ hs',
      P.mu_add_period t.2.mem]
    by_cases hmem : (t : ℝ) + P.L ∈ s ∩ Ico (a + P.L) (b + P.L)
    · have hpre_mem : (t : ℝ) ∈ (fun t ↦ t + P.L) ⁻¹' s ∩ Ico a b := hpre.symm ▸ hmem
      simp [hmem, hpre_mem]
    · have hpre_not : (t : ℝ) ∉ (fun t ↦ t + P.L) ⁻¹' s ∩ Ico a b := by rwa [hpre]
      simp [hmem, hpre_not]

/-- Translation of `Δ`-integrals on `[0, ∞)`:
`∫_{a + L}^{b + L} f(t) Δt = ∫_a^b f(t + L) Δt` for `0 ≤ a ≤ b`. -/
theorem deltaIntegral_add_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    P.T.deltaIntegral f (a + P.L) (b + P.L) =
      P.T.deltaIntegral (fun t ↦ f (t + P.L)) a b := by
  have habL : a + P.L ≤ b + P.L := by linarith
  rw [P.T.deltaIntegral_of_le f habL, P.T.deltaIntegral_of_le _ hab,
    ← P.deltaMeasure_map_add_period ha0]
  exact integral_map_equiv (Homeomorph.addRight P.L).toMeasurableEquiv f

/-- Periodicity of `Δ`-integrals for `L`-periodic functions:
`∫_0^{n * L} f(t) Δt = n • ∫_0^L f(t) Δt`. -/
theorem deltaIntegral_nsmul_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → E} (hf : P.T.IsRdContinuous f)
    (hper : ∀ t ∈ P.T, 0 ≤ t → f (t + P.L) = f t) (n : ℕ) :
    P.T.deltaIntegral f 0 ((n : ℝ) * P.L) = (n : ℝ) • P.T.deltaIntegral f 0 P.L := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : P.T.deltaIntegral f 0 (((k + 1 : ℕ) : ℝ) * P.L) =
        P.T.deltaIntegral f 0 ((k : ℝ) * P.L) +
        P.T.deltaIntegral f ((k : ℝ) * P.L) (((k + 1 : ℕ) : ℝ) * P.L) :=
      (P.T.deltaIntegral_add_adjacent hf P.zero_mem (P.nsmul_mem k) (P.nsmul_mem (k + 1))).symm
    rw [hsplit, ih]
    -- Show `∫_{kL}^{(k+1)L} f Δt = ∫_0^L f Δt` by induction on `k`.
    have hshift : ∀ m : ℕ,
        P.T.deltaIntegral f ((m : ℝ) * P.L) (((m + 1 : ℕ) : ℝ) * P.L) =
          P.T.deltaIntegral f 0 P.L := by
      intro m
      induction m with
      | zero => simp
      | succ j ihj =>
        have h1 : ((j + 1 : ℕ) : ℝ) * P.L = (j : ℝ) * P.L + P.L := by push_cast; ring
        have h2 : ((j + 1 + 1 : ℕ) : ℝ) * P.L = ((j + 1 : ℕ) : ℝ) * P.L + P.L := by push_cast; ring
        rw [h1, h2, P.deltaIntegral_add_period f (by positivity [P.hL.le]) (by linarith [P.hL])]
        rw [← ihj]
        have hle : (j : ℝ) * P.L ≤ ((j + 1 : ℕ) : ℝ) * P.L := by push_cast; linarith [P.hL]
        rw [P.T.deltaIntegral_of_le _ hle, P.T.deltaIntegral_of_le _ hle]
        refine setIntegral_congr_ae measurableSet_Ico ?_
        filter_upwards [P.T.ae_mem_deltaMeasure] with t htT htIco
        exact hper t htT ((by positivity [P.hL.le] : (0 : ℝ) ≤ (j : ℝ) * P.L).trans htIco.1)
    rw [hshift k]
    push_cast
    rw [add_smul, one_smul]

/-! ### Finiteness of large graininesses and existence of `μ_max` -/

/-- The sum of graininesses over any finite set of right-scattered points in `[0, L)` is
at most `L`. -/
theorem sum_mu_le_period (F : Finset ℝ)
    (hF : ∀ t ∈ F, t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L) :
    ∑ t ∈ F, P.T.μ t ≤ P.L := by
  have h1 : ∑ t ∈ F, ENNReal.ofReal (P.T.μ t) ≤ P.T.deltaMeasure (Ico 0 P.L) := by
    rw [TimeScale.deltaMeasure, FunLike.coe_add, Pi.add_apply]
    refine le_trans ?_ le_add_self
    rw [Measure.sum_apply _ measurableSet_Ico]
    -- Restrict `F` to right-scattered points (points with `μ t = 0` contribute `0`).
    let Frs : Finset P.T.rightScatteredSet :=
      (F.filter fun t ↦ 0 < P.T.μ t).attach.map
        ⟨fun x ↦
            ⟨x.1, ⟨(hF x.1 ((Finset.mem_filter (p := fun t ↦ 0 < P.T.μ t)).mp x.2).1).1,
              (P.T.mu_pos_iff x.1).mp
                ((Finset.mem_filter (p := fun t ↦ 0 < P.T.μ t)).mp x.2).2⟩⟩,
          fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hsum_eq : ∑ t ∈ F, ENNReal.ofReal (P.T.μ t) =
        ∑ u ∈ Frs, (ENNReal.ofReal (P.T.μ u) • Measure.dirac (u : ℝ)) (Ico 0 P.L) := by
      have hzero : ∑ t ∈ F, ENNReal.ofReal (P.T.μ t) =
          ∑ t ∈ F.filter (fun t ↦ 0 < P.T.μ t), ENNReal.ofReal (P.T.μ t) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs with hpos
        · rfl
        · have hle : P.T.μ t ≤ 0 := not_lt.mp hpos
          rw [ENNReal.ofReal_of_nonpos hle]
      rw [hzero, Finset.sum_map, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxIco : x.1 ∈ Ico (0 : ℝ) P.L :=
        (hF x.1 ((Finset.mem_filter (p := fun t ↦ 0 < P.T.μ t)).mp x.2).1).2
      change ENNReal.ofReal (P.T.μ x.1) =
        (ENNReal.ofReal (P.T.μ x.1) • Measure.dirac x.1) (Ico 0 P.L)
      simp [Measure.dirac_apply' _ measurableSet_Ico, hxIco]
    rw [hsum_eq]
    exact sum_le_tsum Frs
  rw [P.T.deltaMeasure_Ico P.zero_mem P.L_mem, sub_zero] at h1
  have hsum_ofReal : ENNReal.ofReal (∑ t ∈ F, P.T.μ t) = ∑ t ∈ F, ENNReal.ofReal (P.T.μ t) :=
    ENNReal.ofReal_sum_of_nonneg fun t _ ↦ P.T.mu_nonneg t
  rw [← hsum_ofReal] at h1
  exact (ENNReal.ofReal_le_ofReal_iff P.hL.le).mp h1

/-- For every `ε > 0`, only finitely many points `t ∈ [0, L) ∩ T` have `ε ≤ μ(t)`. -/
theorem finite_Ico_mu_ge {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ ε ≤ P.T.μ t}.Finite := by
  by_contra hinf
  have hinf' : {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ ε ≤ P.T.μ t}.Infinite := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (P.L / ε)
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hsum1 : (N : ℝ) * ε ≤ ∑ t ∈ F, P.T.μ t := by
    calc (N : ℝ) * ε = ∑ _t ∈ F, ε := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
      _ ≤ ∑ t ∈ F, P.T.μ t := Finset.sum_le_sum fun t ht ↦ (hFsub ht).2.2
  have hsum2 : ∑ t ∈ F, P.T.μ t ≤ P.L :=
    P.sum_mu_le_period F fun t ht ↦ ⟨(hFsub ht).1, (hFsub ht).2.1⟩
  have hgt : P.L < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith

/-- Predicate stating that `P` has at least one right-scattered point (equivalently `μ ≢ 0`). -/
def HasScattered (P : PeriodicTimeScale) : Prop :=
  ∃ t ∈ P.T, 0 < P.T.μ t

theorem hasScattered_iff_Ico :
    P.HasScattered ↔ ∃ t ∈ P.T, t ∈ Ico (0 : ℝ) P.L ∧ 0 < P.T.μ t := by
  constructor
  · rintro ⟨t, htT, hμ⟩
    obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
    exact ⟨r, hrT, hrIco, hreq.symm ▸ hμ⟩
  · rintro ⟨t, htT, _, hμ⟩
    exact ⟨t, htT, hμ⟩

/-- Under (P), if `P` has any right-scattered point, then `μ` attains a positive global maximum
on `[0, L) ∩ T` (and hence on all of `T`). -/
theorem exists_max_mu_of_hasScattered (h : P.HasScattered) :
    ∃ t₀ ∈ P.T, t₀ ∈ Ico (0 : ℝ) P.L ∧ 0 < P.T.μ t₀ ∧ ∀ t ∈ P.T, P.T.μ t ≤ P.T.μ t₀ := by
  obtain ⟨t₁, ht₁T, ht₁Ico, hμ₁⟩ := P.hasScattered_iff_Ico.mp h
  let S : Set ℝ := {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ P.T.μ t₁ ≤ P.T.μ t}
  have hSfin : S.Finite := P.finite_Ico_mu_ge hμ₁
  have hSne : S.Nonempty := ⟨t₁, ht₁T, ht₁Ico, le_rfl⟩
  let F : Finset ℝ := hSfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
  obtain ⟨t₀, ht₀F, ht₀max⟩ := F.exists_max_image P.T.μ hFne
  have ht₀S : t₀ ∈ S := hSfin.mem_toFinset.mp ht₀F
  refine ⟨t₀, ht₀S.1, ht₀S.2.1, lt_of_lt_of_le hμ₁ ht₀S.2.2, fun t htT ↦ ?_⟩
  obtain ⟨r, hrIco, hrT, hreq⟩ := P.exists_mem_Ico_mu_eq htT
  rw [← hreq]
  by_cases hle : P.T.μ t₁ ≤ P.T.μ r
  · exact ht₀max r (hSfin.mem_toFinset.mpr ⟨hrT, hrIco, hle⟩)
  · exact (not_le.mp hle).le.trans ht₀S.2.2

/-- The maximum graininess `μ_max = max {μ(t) | t ∈ T}` of a periodic time scale `P`
(equals `0` when `P` has no right-scattered points). -/
noncomputable def muMax (P : PeriodicTimeScale) : ℝ :=
  open scoped Classical in
  if h : P.HasScattered then P.T.μ (P.exists_max_mu_of_hasScattered h).choose else 0

theorem muMax_nonneg : 0 ≤ P.muMax := by
  unfold muMax
  split_ifs with h
  · exact P.T.mu_nonneg _
  · exact le_rfl

theorem mu_le_muMax {t : ℝ} (ht : t ∈ P.T) : P.T.μ t ≤ P.muMax := by
  unfold muMax
  split_ifs with h
  · exact (P.exists_max_mu_of_hasScattered h).choose_spec.2.2.2 t ht
  · have hnotpos : ¬0 < P.T.μ t := fun hpos ↦ h ⟨t, ht, hpos⟩
    exact not_lt.mp hnotpos

theorem muMax_pos_iff : 0 < P.muMax ↔ P.HasScattered := by
  unfold muMax
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (P.exists_max_mu_of_hasScattered h).choose_spec.2.2.1⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hs ↦ absurd hs h⟩

theorem exists_mu_eq_muMax (h : P.HasScattered) :
    ∃ t ∈ P.T, t ∈ Ico (0 : ℝ) P.L ∧ P.T.μ t = P.muMax := by
  have hspec := (P.exists_max_mu_of_hasScattered h).choose_spec
  refine ⟨_, hspec.1, hspec.2.1, ?_⟩
  simp only [muMax, h, ↓reduceDIte]

theorem mu_eq_zero_of_not_hasScattered (h : ¬P.HasScattered) {t : ℝ} (ht : t ∈ P.T) :
    P.T.μ t = 0 :=
  le_antisymm (by simpa [muMax, h] using P.mu_le_muMax ht) (P.T.mu_nonneg t)

/-! ### The branch cut `B` and its complement `B^c` (§2, p. 4) -/

/-- The branch cut `B = (-∞, -1/μ_max]` in `ℂ` when `μ_max > 0`, and `∅` when `μ_max = 0`. -/
noncomputable def branchCut (P : PeriodicTimeScale) : Set ℂ :=
  if 0 < P.muMax then {z : ℂ | z.im = 0 ∧ z.re ≤ -(P.muMax)⁻¹} else ∅

/-- The complement `B^c = ℂ \ B` of the branch cut. -/
noncomputable def branchCutCompl (P : PeriodicTimeScale) : Set ℂ :=
  P.branchCutᶜ

theorem isClosed_branchCut : IsClosed P.branchCut := by
  unfold branchCut
  split_ifs with h
  · have h1 : IsClosed {z : ℂ | z.im = 0} := isClosed_eq Complex.continuous_im continuous_const
    have h2 : IsClosed {z : ℂ | z.re ≤ -(P.muMax)⁻¹} :=
      isClosed_le Complex.continuous_re continuous_const
    exact h1.inter h2
  · exact isClosed_empty

theorem isOpen_branchCutCompl : IsOpen P.branchCutCompl :=
  P.isClosed_branchCut.isOpen_compl

/-- Key slit-plane property: for every `z ∈ B^c` and every `t ∈ T`, `1 + μ(t) * z` lies in
`Complex.slitPlane` (avoids the negative real axis `(-∞, 0]`). -/
theorem one_add_mu_mul_mem_slitPlane {z : ℂ} (hz : z ∈ P.branchCutCompl) {t : ℝ} (ht : t ∈ P.T) :
    1 + (P.T.μ t : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le (P.T.mu_nonneg t) with hμ0 | hμpos
  · left
    simp [← hμ0]
  · by_cases him : z.im = 0
    · left
      have hmax_pos : 0 < P.muMax := lt_of_lt_of_le hμpos (P.mu_le_muMax ht)
      have hz_gt : -(P.muMax)⁻¹ < z.re := by
        by_contra hle
        exact hz (by simp [branchCut, hmax_pos, him, not_lt.mp hle])
      have hre : (1 + (P.T.μ t : ℂ) * z).re = 1 + P.T.μ t * z.re := by simp
      rw [hre]
      have hle_max : P.T.μ t ≤ P.muMax := P.mu_le_muMax ht
      have h1 : -(P.T.μ t)⁻¹ ≤ -(P.muMax)⁻¹ := by
        rw [neg_le_neg_iff]
        exact (inv_le_inv₀ hmax_pos hμpos).mpr hle_max
      have h2 : -(P.T.μ t)⁻¹ < z.re := lt_of_le_of_lt h1 hz_gt
      have h3 : -1 < P.T.μ t * z.re := by
        have := mul_lt_mul_of_pos_left h2 hμpos
        rwa [mul_neg, mul_inv_cancel₀ hμpos.ne'] at this
      linarith
    · right
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add]
      exact mul_ne_zero hμpos.ne' him

theorem branchCutCompl_subset_regressivePlane : P.branchCutCompl ⊆ regressivePlane P.T :=
  fun _ hz _ ht ↦ Complex.slitPlane_ne_zero (P.one_add_mu_mul_mem_slitPlane hz ht)

end PeriodicTimeScale

/-! ### Section 2: Ergodic growth rate, ergodic frequency, and Equation (2.1) -/

/-- The finite-horizon ergodic growth rate
`γ_{B^c}(z, t₀, t) = (1/(t - t₀)) ∫_{t₀}^t γ_{μ(τ)}(z) Δτ` (Definition 2.1, eq. (2.2)). -/
noncomputable def ergodicGrowthRateOn (T : TimeScale) (z : ℂ) (t₀ t : ℝ) : ℝ :=
  (t - t₀)⁻¹ * T.deltaIntegral (fun τ ↦ hilgerGrowthRate (T.μ τ) z) t₀ t

/-- The finite-horizon ergodic frequency `ω_{B^c}(z, t₀, t) = (1/(t - t₀)) ∫_{t₀}^t ω_{μ(τ)}(z) Δτ`
(Definition 2.1, eq. (2.3)). -/
noncomputable def ergodicFreqOn (T : TimeScale) (z : ℂ) (t₀ t : ℝ) : ℝ :=
  (t - t₀)⁻¹ * T.deltaIntegral (fun τ ↦ hilgerFrequency (T.μ τ) z) t₀ t

/-- Helper: real and imaginary parts of `∫_a^b f(τ) Δτ` for `f : ℝ → ℂ`. -/
theorem re_deltaIntegral {T : TimeScale} {f : ℝ → ℂ} (hf : T.IsRdContinuous f)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    (T.deltaIntegral f a b).re = T.deltaIntegral (fun τ ↦ (f τ).re) a b := by
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le _ hab]
    exact Complex.reCLM.integral_comp_comm (hf.integrableOn_Ico ha hb) |>.symm
  · rw [T.deltaIntegral_symm f b a, T.deltaIntegral_symm _ b a,
      T.deltaIntegral_of_le f hba, T.deltaIntegral_of_le _ hba, Complex.neg_re]
    congr 1
    exact Complex.reCLM.integral_comp_comm (hf.integrableOn_Ico hb ha) |>.symm

theorem im_deltaIntegral {T : TimeScale} {f : ℝ → ℂ} (hf : T.IsRdContinuous f)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    (T.deltaIntegral f a b).im = T.deltaIntegral (fun τ ↦ (f τ).im) a b := by
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le _ hab]
    exact Complex.imCLM.integral_comp_comm (hf.integrableOn_Ico ha hb) |>.symm
  · rw [T.deltaIntegral_symm f b a, T.deltaIntegral_symm _ b a,
      T.deltaIntegral_of_le f hba, T.deltaIntegral_of_le _ hba, Complex.neg_im]
    congr 1
    exact Complex.imCLM.integral_comp_comm (hf.integrableOn_Ico hb ha) |>.symm

/-- **Equation (2.1)**: Decomposition of the time scale exponential function `e_z(t, t₀)` into
ergodic growth rate and ergodic frequency for any `t₀ ≠ t` in `T`:
`e_z(t, t₀) = exp(γ(z, t₀, t) * (t - t₀)) * exp(i * ω(z, t₀, t) * (t - t₀))`. -/
theorem deltaExp_eq_exp_ergodic (T : TimeScale) (z : ℂ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hne : t ≠ t₀) :
    T.deltaExp (fun _ ↦ z) t t₀ =
      Complex.exp ((ergodicGrowthRateOn T z t₀ t * (t - t₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ergodicFreqOn T z t₀ t * (t - t₀) : ℝ) : ℂ)) := by
  have hcyl : T.IsRdContinuous (fun τ ↦ cylinder (T.μ τ) z) :=
    T.isRdContinuous_cylinder (isRdContinuous_const T z)
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
  have hre : ergodicGrowthRateOn T z t₀ t * (t - t₀) =
      (T.deltaIntegral (fun τ ↦ cylinder (T.μ τ) z) t₀ t).re := by
    unfold ergodicGrowthRateOn hilgerGrowthRate
    rw [← re_deltaIntegral hcyl ht₀ ht]
    field_simp [hsub]
  have him : ergodicFreqOn T z t₀ t * (t - t₀) =
      (T.deltaIntegral (fun τ ↦ cylinder (T.μ τ) z) t₀ t).im := by
    unfold ergodicFreqOn hilgerFrequency
    rw [← im_deltaIntegral hcyl ht₀ ht]
    field_simp [hsub]
  rw [hre, him, ← Complex.exp_add]
  unfold deltaExp
  congr 1
  apply Complex.ext <;> simp

namespace PeriodicTimeScale

variable (P : PeriodicTimeScale)

/-- Single-period ergodic growth rate `γ_{B^c}(z) = (1/L) ∫_0^L γ_{μ(τ)}(z) Δτ` (eq. (2.7)). -/
noncomputable def ergodicGrowthRateOff (z : ℂ) : ℝ :=
  P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L

/-- Single-period ergodic frequency `ω_{B^c}(z) = (1/L) ∫_0^L ω_{μ(τ)}(z) Δτ` (eq. (2.8)). -/
noncomputable def ergodicFreqOff (z : ℂ) : ℝ :=
  P.L⁻¹ * P.T.deltaIntegral (fun τ ↦ hilgerFrequency (P.T.μ τ) z) 0 P.L

/-- General ergodic averaging theorem under (P): for any `L`-periodic rd-continuous function
`g : ℝ → E`, `(1 / t) • ∫_0^t g(τ) Δτ → (1 / L) • ∫_0^L g(τ) Δτ` as `t → ∞` in `T`. -/
theorem tendsto_ergodic_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : ℝ → E} (hg : P.T.IsRdContinuous g)
    (hper : ∀ t ∈ P.T, 0 ≤ t → g (t + P.L) = g t) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • P.T.deltaIntegral g 0 t)
      (atTop ⊓ 𝓟 (P.T : Set ℝ)) (𝓝 (P.L⁻¹ • P.T.deltaIntegral g 0 P.L)) := by
  obtain ⟨M, hM, hbound⟩ := hg.exists_norm_le_on_Icc 0 P.L
  set I := P.T.deltaIntegral g 0 P.L
  -- Bound the error `‖t⁻¹ • ∫_0^t g - L⁻¹ • I‖ ≤ (M * L + ‖I‖) / t` for all `t ∈ T` with `t > 0`.
  have herr : ∀ t ∈ P.T, 0 < t →
      ‖t⁻¹ • P.T.deltaIntegral g 0 t - P.L⁻¹ • I‖ ≤ (M * P.L + ‖I‖) / t := by
    intro t htT htpos
    set k : ℕ := ⌊t / P.L⌋₊
    have hk_le : (k : ℝ) * P.L ≤ t :=
      (le_div_iff₀ P.hL).mp (Nat.floor_le (div_nonneg htpos.le P.hL.le))
    have hk_lt : t < ((k : ℝ) + 1) * P.L := (div_lt_iff₀ P.hL).mp (Nat.lt_floor_add_one (t / P.L))
    have hsplit : P.T.deltaIntegral g 0 t =
        (k : ℝ) • I + P.T.deltaIntegral g ((k : ℝ) * P.L) t := by
      rw [← P.deltaIntegral_nsmul_period hg hper k,
        P.T.deltaIntegral_add_adjacent hg P.zero_mem (P.nsmul_mem k) htT]
    have hrem : ‖P.T.deltaIntegral g ((k : ℝ) * P.L) t‖ ≤ M * P.L := by
      have h1 : ‖P.T.deltaIntegral g ((k : ℝ) * P.L) t‖ ≤ M * (t - (k : ℝ) * P.L) := by
        refine P.T.norm_deltaIntegral_le_of_norm_le (P.nsmul_mem k) htT hk_le ?_
        rintro s ⟨hsT, hks, hst⟩
        let r := s - (k : ℝ) * P.L
        have hr0 : 0 ≤ r := sub_nonneg.mpr hks
        have hrL : r ≤ P.L := by dsimp only [r]; linarith
        have hs_eq : r + (k : ℝ) * P.L = s := sub_add_cancel s _
        have hrT : r ∈ P.T := (P.add_nsmul_mem_iff hr0 k).mp (hs_eq ▸ hsT)
        have hgs : g s = g r := by
          rw [← hs_eq]
          clear hs_eq hst hks hsT
          induction k with
          | zero => simp
          | succ j ihj =>
            have heq : r + ((j + 1 : ℕ) : ℝ) * P.L = (r + (j : ℝ) * P.L) + P.L := by push_cast; ring
            rw [heq, hper _ (P.add_nsmul_mem hrT j) (by positivity [P.hL.le]), ihj]
        rw [hgs]
        exact hbound r ⟨hrT, hr0, hrL⟩
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    have hdecomp : t⁻¹ • P.T.deltaIntegral g 0 t - P.L⁻¹ • I =
        t⁻¹ • P.T.deltaIntegral g ((k : ℝ) * P.L) t + ((t⁻¹ * (k : ℝ) - P.L⁻¹) • I) := by
      rw [hsplit, smul_add, smul_smul, sub_smul]
      abel
    have hcoeff : |t⁻¹ * (k : ℝ) - P.L⁻¹| ≤ t⁻¹ := by
      have heq : t⁻¹ * (k : ℝ) - P.L⁻¹ = -((t - (k : ℝ) * P.L) / (t * P.L)) := by
        field_simp [htpos.ne', P.hL.ne']
        ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hk_le) (mul_pos htpos P.hL).le)]
      calc (t - (k : ℝ) * P.L) / (t * P.L) ≤ P.L / (t * P.L) :=
            div_le_div_of_nonneg_right (by linarith) (mul_pos htpos P.hL).le
        _ = t⁻¹ := by field_simp [htpos.ne', P.hL.ne']
    rw [hdecomp]
    calc ‖t⁻¹ • P.T.deltaIntegral g ((k : ℝ) * P.L) t + (t⁻¹ * (k : ℝ) - P.L⁻¹) • I‖
        ≤ ‖t⁻¹ • P.T.deltaIntegral g ((k : ℝ) * P.L) t‖ + ‖(t⁻¹ * (k : ℝ) - P.L⁻¹) • I‖ :=
          norm_add_le _ _
      _ = t⁻¹ * ‖P.T.deltaIntegral g ((k : ℝ) * P.L) t‖ + |t⁻¹ * (k : ℝ) - P.L⁻¹| * ‖I‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr htpos)]
      _ ≤ t⁻¹ * (M * P.L) + t⁻¹ * ‖I‖ := by gcongr
      _ = (M * P.L + ‖I‖) / t := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Ioi (max 0 ((M * P.L + ‖I‖) / ε)) ∈ atTop := Ioi_mem_atTop _
  have hev : ∀ᶠ t in atTop ⊓ 𝓟 (P.T : Set ℝ),
      max 0 ((M * P.L + ‖I‖) / ε) < t ∧ t ∈ P.T :=
    Filter.eventually_inf_principal.mpr (Filter.eventually_atTop.mpr
      ⟨max 0 ((M * P.L + ‖I‖) / ε) + 1, fun t ht htT ↦ ⟨by linarith, htT⟩⟩)
  filter_upwards [hev] with t ⟨htgt, htT⟩
  have htpos : 0 < t := lt_of_le_of_lt (le_max_left _ _) htgt
  have hgt2 : (M * P.L + ‖I‖) / ε < t := lt_of_le_of_lt (le_max_right _ _) htgt
  rw [dist_eq_norm]
  calc ‖t⁻¹ • P.T.deltaIntegral g 0 t - P.L⁻¹ • I‖
      ≤ (M * P.L + ‖I‖) / t := herr t htT htpos
    _ < ε := (div_lt_iff₀ htpos).mpr (by linarith [(div_lt_iff₀ hε).mp hgt2])

/-- Under (P), `lim_{t → ∞, t ∈ T} γ_{B^c}(z, 0, t) = γ_{B^c}(z)` (§2, p. 6). -/
theorem tendsto_ergodicGrowthRateOn (z : ℂ) :
    Tendsto (fun t : ℝ ↦ ergodicGrowthRateOn P.T z 0 t)
      (atTop ⊓ 𝓟 (P.T : Set ℝ)) (𝓝 (P.ergodicGrowthRateOff z)) := by
  have hg : P.T.IsRdContinuous (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous Complex.continuous_re
  have hper : ∀ t ∈ P.T, 0 ≤ t →
      hilgerGrowthRate (P.T.μ (t + P.L)) z = hilgerGrowthRate (P.T.μ t) z :=
    fun t ht _ ↦ by rw [P.mu_add_period ht]
  simpa only [ergodicGrowthRateOn, ergodicGrowthRateOff, sub_zero, smul_eq_mul] using
    P.tendsto_ergodic_average hg hper

/-- Under (P), `lim_{t → ∞, t ∈ T} ω_{B^c}(z, 0, t) = ω_{B^c}(z)` (§2, p. 6). -/
theorem tendsto_ergodicFreqOn (z : ℂ) :
    Tendsto (fun t : ℝ ↦ ergodicFreqOn P.T z 0 t)
      (atTop ⊓ 𝓟 (P.T : Set ℝ)) (𝓝 (P.ergodicFreqOff z)) := by
  have hg : P.T.IsRdContinuous (fun τ ↦ hilgerFrequency (P.T.μ τ) z) :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous Complex.continuous_im
  have hper : ∀ t ∈ P.T, 0 ≤ t →
      hilgerFrequency (P.T.μ (t + P.L)) z = hilgerFrequency (P.T.μ t) z :=
    fun t ht _ ↦ by rw [P.mu_add_period ht]
  simpa only [ergodicFreqOn, ergodicFreqOff, sub_zero, smul_eq_mul] using
    P.tendsto_ergodic_average hg hper

/-- Norm of `e_z(t, 0)` equals `exp(∫_0^t γ_{μ(τ)}(z) Δτ)`. -/
theorem norm_deltaExp_const (z : ℂ) {t : ℝ} (ht : t ∈ P.T) :
    ‖P.T.deltaExp (fun _ ↦ z) t 0‖ =
      Real.exp (P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 t) := by
  have hcyl : P.T.IsRdContinuous (fun τ ↦ cylinder (P.T.μ τ) z) :=
    P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)
  unfold deltaExp
  rw [Complex.norm_exp, re_deltaIntegral hcyl P.zero_mem ht]
  rfl

/-- **Theorem 1.4 (Pötzsche–Siegmund–Wirth, periodic case)**:
Under (P), for `z ∈ ℂ_{μ(T)}`, the scalar dynamic equation `x^Δ = z x` is exponentially stable
on `[0, ∞) ∩ T` if and only if `γ_{B^c}(z) < 0`. -/
theorem exponentiallyStable_iff {z : ℂ} (hz : z ∈ regressivePlane P.T) :
    (∃ M > 0, ∃ α > 0, ∀ t ∈ P.T, 0 ≤ t →
        ‖P.T.deltaExp (fun _ ↦ z) t 0‖ ≤ M * Real.exp (-α * t)) ↔
      P.ergodicGrowthRateOff z < 0 := by
  have hg : P.T.IsRdContinuous (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).comp_continuous Complex.continuous_re
  have hper : ∀ t ∈ P.T, 0 ≤ t →
      hilgerGrowthRate (P.T.μ (t + P.L)) z = hilgerGrowthRate (P.T.μ t) z :=
    fun t ht _ ↦ by rw [P.mu_add_period ht]
  constructor
  · rintro ⟨M, hM, α, hα, hdecay⟩
    -- Evaluate at `t = n * L` for large `n : ℕ`.
    have hn_bound : ∀ n : ℕ, 0 < n →
        P.ergodicGrowthRateOff z ≤ Real.log M / ((n : ℝ) * P.L) - α := by
      intro n hn
      have hnL : 0 < (n : ℝ) * P.L := mul_pos (Nat.cast_pos.mpr hn) P.hL
      have h1 := hdecay ((n : ℝ) * P.L) (P.nsmul_mem n) hnL.le
      rw [P.norm_deltaExp_const z (P.nsmul_mem n), P.deltaIntegral_nsmul_period hg hper n,
        smul_eq_mul] at h1
      have hlog : (n : ℝ) * P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L ≤
          Real.log M + -α * ((n : ℝ) * P.L) := by
        have hpos_rhs : 0 < M * Real.exp (-α * ((n : ℝ) * P.L)) := mul_pos hM (Real.exp_pos _)
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp, Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
      have hdiv := (div_le_div_iff_of_pos_right hnL).mpr hlog
      have hlhs : (n : ℝ) * P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L /
          ((n : ℝ) * P.L) = P.ergodicGrowthRateOff z := by
        unfold ergodicGrowthRateOff
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [hn_ne, P.hL.ne']
      have hrhs : (Real.log M + -α * ((n : ℝ) * P.L)) / ((n : ℝ) * P.L) =
          Real.log M / ((n : ℝ) * P.L) - α := by
        rw [add_div, neg_mul, neg_div, mul_div_cancel_right₀ α hnL.ne', sub_eq_add_neg]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ Real.log M / ((n : ℝ) * P.L) - α) atTop (𝓝 (0 - α)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.L) atTop atTop :=
        Tendsto.atTop_mul_const P.hL tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds.div_atTop h1).sub tendsto_const_nhds
    have hle : P.ergodicGrowthRateOff z ≤ 0 - α :=
      ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn_bound n hn⟩)
    linarith
  · intro hγ_neg
    set α : ℝ := -P.ergodicGrowthRateOff z
    have hα : 0 < α := neg_pos.mpr hγ_neg
    have hreg : P.T.IsRegressive (fun _ ↦ z) :=
      ⟨isRdContinuous_const P.T z, fun t ht ↦ by simpa [Complex.real_smul] using hz t ht.1⟩
    have hcont_exp := P.T.continuousOn_deltaExp hreg P.zero_mem
    obtain ⟨B, hB, hBbound⟩ :=
      (IsRdContinuous.of_continuousOn hcont_exp).exists_norm_le_on_Icc 0 P.L
    refine ⟨(B + 1) * Real.exp (α * P.L), by positivity, α, hα, fun t htT ht0 ↦ ?_⟩
    set k : ℕ := ⌊t / P.L⌋₊
    have hk_le : (k : ℝ) * P.L ≤ t := (le_div_iff₀ P.hL).mp (Nat.floor_le (div_nonneg ht0 P.hL.le))
    have hk_lt : t < ((k : ℝ) + 1) * P.L := (div_lt_iff₀ P.hL).mp (Nat.lt_floor_add_one (t / P.L))
    have hsplit : P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 t =
        (k : ℝ) * P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L +
        P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) ((k : ℝ) * P.L) t := by
      rw [← smul_eq_mul, ← P.deltaIntegral_nsmul_period hg hper k,
        P.T.deltaIntegral_add_adjacent hg P.zero_mem (P.nsmul_mem k) htT]
    -- Show the remainder integral from `kL` to `t` equals the integral from `0` to `t - kL`.
    let r := t - (k : ℝ) * P.L
    have hr0 : 0 ≤ r := sub_nonneg.mpr hk_le
    have hrL : r ≤ P.L := by dsimp only [r]; linarith
    have hr_add : r + (k : ℝ) * P.L = t := sub_add_cancel t _
    have hrT : r ∈ P.T := (P.add_nsmul_mem_iff hr0 k).mp (hr_add ▸ htT)
    have hrem_eq : P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) ((k : ℝ) * P.L) t =
        P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 r := by
      rw [← hr_add]
      clear hr_add hk_lt hk_le ht0 htT
      induction k with
      | zero => simp
      | succ j ihj =>
        have h1 : ((j + 1 : ℕ) : ℝ) * P.L = (j : ℝ) * P.L + P.L := by push_cast; ring
        have h2 : r + ((j + 1 : ℕ) : ℝ) * P.L = (r + (j : ℝ) * P.L) + P.L := by push_cast; ring
        rw [h2, h1, P.deltaIntegral_add_period _ (by positivity [P.hL.le]) (by linarith)]
        rw [← ihj]
        have hle : (j : ℝ) * P.L ≤ r + (j : ℝ) * P.L := by linarith
        rw [P.T.deltaIntegral_of_le _ hle, P.T.deltaIntegral_of_le _ hle]
        refine setIntegral_congr_ae measurableSet_Ico ?_
        filter_upwards [P.T.ae_mem_deltaMeasure] with s hsT hsIco
        exact hper s hsT ((by positivity [P.hL.le] : (0 : ℝ) ≤ (j : ℝ) * P.L).trans hsIco.1)
    rw [P.norm_deltaExp_const z htT, hsplit, Real.exp_add, hrem_eq, ← P.norm_deltaExp_const z hrT]
    have hk_exp : (k : ℝ) * P.T.deltaIntegral (fun τ ↦ hilgerGrowthRate (P.T.μ τ) z) 0 P.L =
        -α * ((k : ℝ) * P.L) := by
      dsimp only [α, ergodicGrowthRateOff]
      field_simp [P.hL.ne']
    rw [hk_exp]
    have hr_bound : ‖P.T.deltaExp (fun _ ↦ z) r 0‖ ≤ B + 1 :=
      (hBbound r ⟨hrT, hr0, hrL⟩).trans (by linarith)
    calc Real.exp (-α * ((k : ℝ) * P.L)) * ‖P.T.deltaExp (fun _ ↦ z) r 0‖
        ≤ Real.exp (-α * ((k : ℝ) * P.L)) * (B + 1) := by gcongr
      _ = (B + 1) * Real.exp (α * r) * Real.exp (-α * t) := by
          rw [mul_assoc, ← Real.exp_add, mul_comm (B + 1)]
          congr 2
          dsimp only [r]
          ring
      _ ≤ (B + 1) * Real.exp (α * P.L) * Real.exp (-α * t) := by gcongr

/-! ### Prototypical periodic time scales (Remark 1.7) -/

/-- Partial sums `t_0 = 0, t_1 = μ_0, ..., t_k = ∑_{j < k} μ_j` of a list of positive steps. -/
def partialSum (μs : List ℝ) (k : ℕ) : ℝ :=
  (μs.take k).sum

theorem partialSum_zero (μs : List ℝ) : partialSum μs 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ {μs : List ℝ} {k : ℕ} (hk : k < μs.length) :
    partialSum μs (k + 1) = partialSum μs k + μs[k] := by
  unfold partialSum
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]

theorem partialSum_strictMono {μs : List ℝ} (hpos : ∀ m ∈ μs, 0 < m) :
    ∀ {i j : ℕ}, i < j → j ≤ μs.length → partialSum μs i < partialSum μs j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    rw [partialSum_succ (by omega)]
    have hkpos : 0 < μs[k]'(by omega) := hpos _ (List.getElem_mem _)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · linarith
    · linarith [ih hlt (by omega)]

/-- The discrete periodic time scale `𝕋_{μ₁, …, μₙ}` starting at `0` with periodic graininess
sequence `μs = [μ₁, …, μₙ]` (Remark 1.7(1)). -/
def discretePeriodic (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m) (hne : μs ≠ []) :
    PeriodicTimeScale := by
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  have hLpos : 0 < μs.sum := by
    have h0 := partialSum_strictMono hpos hlen le_rfl
    simpa [partialSum, List.take_length] using h0
  let pts : ℕ → ℝ := fun m ↦ ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length)
  have hpts_succ : ∀ m : ℕ, pts (m + 1) = pts m + μs[m % μs.length]'(Nat.mod_lt m hlen) := by
    intro m
    dsimp only [pts]
    have hm_eq : μs.length * (m / μs.length) + m % μs.length = m := Nat.div_add_mod m μs.length
    have hmod_lt : m % μs.length < μs.length := Nat.mod_lt m hlen
    by_cases hmod : m % μs.length + 1 = μs.length
    · have hm1 : m + 1 = μs.length * (m / μs.length + 1) := by
        rw [mul_add, mul_one]; omega
      have hdiv : (m + 1) / μs.length = m / μs.length + 1 := by
        rw [hm1, Nat.mul_div_right _ hlen]
      have hrem : (m + 1) % μs.length = 0 := by
        rw [hm1, Nat.mul_mod_right]
      rw [hdiv, hrem, partialSum_zero, add_zero]
      have hsum : partialSum μs (m % μs.length) + μs[m % μs.length]'hmod_lt = μs.sum := by
        rw [← partialSum_succ hmod_lt, hmod, partialSum, List.take_length]
      push_cast
      linarith
    · have hlt : m % μs.length + 1 < μs.length := by omega
      have hm1 : m + 1 = μs.length * (m / μs.length) + (m % μs.length + 1) := by omega
      have hdiv : (m + 1) / μs.length = m / μs.length := by
        rw [hm1, Nat.mul_add_div hlen, Nat.div_eq_of_lt hlt, add_zero]
      have hrem : (m + 1) % μs.length = m % μs.length + 1 := by
        rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hrem, partialSum_succ hmod_lt]
      ring
  have hpts_strictMono : StrictMono pts :=
    strictMono_nat_of_lt_succ fun m ↦ by
      rw [hpts_succ m]
      linarith [hpos _ (List.getElem_mem (Nat.mod_lt m hlen))]
  have hpts_tendsto : Tendsto pts atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ ↦ ((m / μs.length : ℕ) : ℝ) * μs.sum) ?_ ?_
    · intro m
      dsimp only [pts]
      have hnn : 0 ≤ partialSum μs (m % μs.length) := by
        rcases Nat.eq_zero_or_pos (m % μs.length) with h0 | hp
        · simp [h0, partialSum_zero]
        · exact (partialSum_strictMono hpos hp (Nat.mod_lt m hlen).le).le.trans_eq rfl |> fun h ↦ by
            simpa [partialSum_zero] using h
      linarith
    · refine Tendsto.atTop_mul_const hLpos ?_
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N * μs.length, fun m hm ↦ ?_⟩
      have hdiv : N ≤ m / μs.length := (Nat.le_div_iff_mul_le hlen).mpr hm
      exact hN.trans (Nat.cast_le.mpr hdiv)
  have hclosed : IsClosed (range pts) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hpts_tendsto (|x| + 2)).exists
    let S : Finset ℕ := Finset.range N
    have hne_pts : ∀ n ∈ S, x ≠ pts n := fun n _ heq ↦ hx ⟨n, heq.symm⟩
    by_cases hS : S.Nonempty
    · let d := S.inf' hS (fun n ↦ |x - pts n|)
      have hd : 0 < d := by
        rw [Finset.lt_inf'_iff]
        intro n hn
        exact abs_pos.mpr (sub_ne_zero.mpr (hne_pts n hn))
      refine ⟨min 1 d, lt_min one_pos hd, ?_⟩
      rintro y hy ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      by_cases hn : n < N
      · have hle : d ≤ |x - pts n| := Finset.inf'_le _ (Finset.mem_range.mpr hn)
        have hlt : |pts n - x| < d := lt_of_lt_of_le hy (min_le_right _ _)
        rw [abs_sub_comm] at hlt
        linarith
      · push Not at hn
        have hge : |x| + 2 ≤ pts n := hN.trans (hpts_strictMono.monotone hn)
        have hlt : |pts n - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
        linarith [(abs_lt.mp hlt).2, le_abs_self x]
    · refine ⟨1, one_pos, ?_⟩
      rintro y hy ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hN0 : N = 0 := by
        by_contra h0
        exact hS ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h0)⟩
      have hge : |x| + 2 ≤ pts n := hN.trans (hpts_strictMono.monotone (by omega))
      linarith [(abs_lt.mp hy).2, le_abs_self x]
  let T : TimeScale := ⟨range pts, hclosed, ⟨0, 0, by simp [pts, partialSum_zero]⟩⟩
  have hsigma : ∀ m : ℕ, T.σ (pts m) = pts (m + 1) := by
    intro m
    have hex : ∃ s ∈ T, pts m < s :=
      ⟨pts (m + 1), ⟨m + 1, rfl⟩, hpts_strictMono (Nat.lt_succ_self m)⟩
    rw [T.sigma_eq_sInf hex]
    apply le_antisymm
    · exact csInf_le ⟨pts m, fun _ hs ↦ hs.2.le⟩
        ⟨⟨m + 1, rfl⟩, hpts_strictMono (Nat.lt_succ_self m)⟩
    · refine le_csInf hex ?_
      rintro s ⟨⟨k, rfl⟩, hmk⟩
      exact hpts_strictMono.monotone (Nat.succ_le_of_lt (hpts_strictMono.lt_iff_lt.mp hmk))
  have hmu : ∀ m : ℕ, T.μ (pts m) = μs[m % μs.length]'(Nat.mod_lt m hlen) := by
    intro m
    unfold TimeScale.μ
    rw [hsigma m, hpts_succ m]
    ring
  have hshift : ∀ m : ℕ, pts (m + μs.length) = pts m + μs.sum := by
    intro m
    dsimp only [pts]
    rw [Nat.add_div_right _ hlen, Nat.add_mod_right]
    push_cast
    ring
  exact
    { T := T
      L := μs.sum
      hL := hLpos
      zero_mem := ⟨0, by simp [pts, partialSum_zero]⟩
      add_period_mem := by
        rintro _ ⟨m, rfl⟩
        exact ⟨m + μs.length, hshift m⟩
      mu_add_period := by
        rintro _ ⟨m, rfl⟩
        rw [← hshift m, hmu (m + μs.length), hmu m]
        simp only [Nat.add_mod_right] }

@[simp]
theorem discretePeriodic_L (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m) (hne : μs ≠ []) :
    (discretePeriodic μs hpos hne).L = μs.sum := rfl

/-- Explicit formula for `∫_0^L f(t) Δt` on the discrete periodic time scale `𝕋_{μ₁,…,μₙ}`:
`∫_0^L f(t) Δt = ∑ k : Fin μs.length, μs[k] • f (partialSum μs k)`. -/
theorem discretePeriodic_deltaIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μs : List ℝ) (hpos : ∀ m ∈ μs, 0 < m) (hne : μs ≠ []) (f : ℝ → E) :
    (discretePeriodic μs hpos hne).T.deltaIntegral f 0 (discretePeriodic μs hpos hne).L =
      ∑ k : Fin μs.length, μs[k.1] • f (partialSum μs k.1) := by
  let P := discretePeriodic μs hpos hne
  have hlen : 0 < μs.length := List.length_pos_of_ne_nil hne
  -- Every point of `P.T` is isolated, so `f` is rd-continuous on `P.T`.
  have hpts_mem : ∀ k : ℕ, k ≤ μs.length → partialSum μs k ∈ P.T := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simpa [partialSum, List.take_length, P] using P.L_mem
    · refine ⟨k, ?_⟩
      simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  have hpts_sigma : ∀ k : ℕ, (hk : k < μs.length) →
      P.T.σ (partialSum μs k) = partialSum μs (k + 1) := by
    intro k hk
    have hlt_step : partialSum μs k < partialSum μs (k + 1) :=
      partialSum_strictMono hpos (Nat.lt_succ_self k) hk
    have hex : ∃ s ∈ P.T, partialSum μs k < s :=
      ⟨partialSum μs (k + 1), hpts_mem (k + 1) hk, hlt_step⟩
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
  have hpts_mu : ∀ k : ℕ, (hk : k < μs.length) → P.T.μ (partialSum μs k) = μs[k] := by
    intro k hk
    unfold TimeScale.μ
    rw [hpts_sigma k hk, partialSum_succ hk]
    ring
  -- Prove `∫_0^{partialSum μs n} f Δt = ∑ k ∈ Finset.range n, ...` by induction on `n ≤ μs.length`.
  have hfrd : P.T.IsRdContinuous f := by
    -- Every point of `P.T` is right-scattered (hence `σ(t) ≠ t`) and not left-dense!
    have hnot_σ : ∀ t ∈ P.T, P.T.σ t ≠ t := by
      rintro t ⟨m, rfl⟩
      have hlt :
          P.T.μ (((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length)) > 0 := by
        -- Use periodicity back to `m % μs.length < μs.length`.
        have hmod := Nat.mod_lt m hlen
        have hmem_r : partialSum μs (m % μs.length) ∈ P.T := hpts_mem _ hmod.le
        have hper_eq := P.mu_add_nsmul hmem_r (m / μs.length)
        rw [add_comm] at hper_eq
        change P.T.μ (((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length)) =
          P.T.μ (partialSum μs (m % μs.length)) at hper_eq
        rw [hper_eq, hpts_mu _ hmod]
        exact hpos _ (List.getElem_mem hmod)
      exact ne_of_gt ((P.T.mu_pos_iff _).mp hlt)
    refine ⟨fun t ht hσ ↦ absurd hσ (hnot_σ t ht), fun t hld ↦ ?_⟩
    -- No point of `P.T` is left-dense because `P.T` has a minimum positive step size.
    exfalso
    have hmin_pos : ∃ δ > 0, ∀ s ∈ P.T, s < t → s ≤ t - δ := by
      -- Since `μs` is finite and positive, take `δ = inf' μs`.
      let Fμ : Finset ℝ := μs.toFinset
      have hFμ_ne : Fμ.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil μs hne
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      let δ := Fμ.inf' hFμ_ne id
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        exact hpos x (List.mem_toFinset.mp hx)
      refine ⟨δ, hδ, fun s hsT hst ↦ ?_⟩
      have hσ_le : P.T.σ s ≤ t := P.T.sigma_le_of_lt hld.mem hst
      obtain ⟨r, hrIco, hrT, hrmu⟩ := P.exists_mem_Ico_mu_eq hsT
      -- `r ∈ [0, L) ∩ P.T` must be `partialSum μs k` for some `k < μs.length`.
      obtain ⟨m, rfl⟩ := hrT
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
        exact not_lt.mpr hgeL hrIco.2
      have hmlt : m < μs.length := (Nat.div_eq_zero_iff_lt hlen).mp hdiv0
      have hreq : ((m / μs.length : ℕ) : ℝ) * μs.sum + partialSum μs (m % μs.length) =
          partialSum μs m := by simp [hdiv0, Nat.mod_eq_of_lt hmlt]
      dsimp only at hrmu
      rw [hreq, hpts_mu m hmlt] at hrmu
      have hδ_le : δ ≤ P.T.μ s := by
        rw [← hrmu]
        exact Finset.inf'_le id (List.mem_toFinset.mpr (List.getElem_mem hmlt))
      unfold TimeScale.μ at hδ_le
      linarith
    obtain ⟨δ, hδ, hgap⟩ := hmin_pos
    obtain ⟨s, hsT, hs1, hs2⟩ := (P.T.isLeftDense_iff hld.mem).mp hld δ hδ
    linarith [hgap s hsT hs2]
  have hind : ∀ n : ℕ, (hn : n ≤ μs.length) →
      P.T.deltaIntegral f 0 (partialSum μs n) =
        ∑ k : Fin n, μs[k.1]'(lt_of_lt_of_le k.2 hn) • f (partialSum μs k.1) := by
    intro n hn
    induction n with
    | zero => simp [partialSum_zero]
    | succ k ih =>
      have hk : k < μs.length := Nat.lt_of_succ_le hn
      have hstep : P.T.deltaIntegral f 0 (partialSum μs (k + 1)) =
          P.T.deltaIntegral f 0 (partialSum μs k) +
          P.T.deltaIntegral f (partialSum μs k) (partialSum μs (k + 1)) :=
        (P.T.deltaIntegral_add_adjacent hfrd P.zero_mem
          (hpts_mem k hk.le) (hpts_mem (k + 1) hn)).symm
      rw [hstep, ih hk.le, ← hpts_sigma k hk, P.T.deltaIntegral_sigma f (hpts_mem k hk.le),
        hpts_mu k hk, Fin.sum_univ_castSucc]
      rfl
  have hres := hind μs.length le_rfl
  rw [discretePeriodic_L]
  simpa [partialSum, List.take_length, P] using hres

/-- The periodic union of closed intervals `ℙ_{a, b} = ⋃ k : ℕ, [k(a + b), k(a + b) + a]`
with period `L = a + b` (Remark 1.7(2)). -/
def unionIntervals (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : PeriodicTimeScale := by
  have hab : 0 < a + b := add_pos ha hb
  let seg : ℕ → Set ℝ := fun k ↦ Icc ((k : ℝ) * (a + b)) ((k : ℝ) * (a + b) + a)
  have hlf : LocallyFinite seg := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((x + 1) / (a + b))
    refine (Set.finite_lt_nat N).subset ?_
    intro k hk
    obtain ⟨y, hy1, hy2⟩ := hk
    change k < N
    by_contra hge
    have hge' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
    have h1 : x + 1 < (N : ℝ) * (a + b) := (div_lt_iff₀ hab).mp hN
    have h2 : (N : ℝ) * (a + b) ≤ (k : ℝ) * (a + b) := mul_le_mul_of_nonneg_right hge' hab.le
    linarith [hy1.1, hy2.2]
  have hclosed : IsClosed (⋃ k : ℕ, seg k) := hlf.isClosed_iUnion fun _ ↦ isClosed_Icc
  let T : TimeScale := ⟨⋃ k : ℕ, seg k, hclosed, ⟨0, mem_iUnion.mpr ⟨0, by simp [seg, ha.le]⟩⟩⟩
  have hmu_seg : ∀ (k : ℕ) {t : ℝ}, t ∈ seg k →
      T.μ t = if t = (k : ℝ) * (a + b) + a then b else 0 := by
    intro k t ht
    split_ifs with heq
    · have hnext : ((k + 1 : ℕ) : ℝ) * (a + b) ∈ T :=
        mem_iUnion.mpr ⟨k + 1, by simp [seg, ha.le]⟩
      have hlt_next : t < ((k + 1 : ℕ) : ℝ) * (a + b) := by
        rw [heq]; push_cast; linarith
      have hσ : T.σ t = ((k + 1 : ℕ) : ℝ) * (a + b) := by
        rw [T.sigma_eq_sInf ⟨_, hnext, hlt_next⟩]
        apply le_antisymm
        · exact csInf_le ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨hnext, hlt_next⟩
        · refine le_csInf ⟨_, hnext, hlt_next⟩ ?_
          rintro s ⟨hsT, hts⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hsT
          by_cases hjk : j ≤ k
          · have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
            have : (j : ℝ) * (a + b) + a ≤ (k : ℝ) * (a + b) + a := by nlinarith
            linarith [hj.2]
          · have hjk' : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
            have : ((k + 1 : ℕ) : ℝ) * (a + b) ≤ (j : ℝ) * (a + b) := by nlinarith
            exact this.trans hj.1
      unfold TimeScale.μ
      rw [hσ, heq]
      push_cast
      ring
    · have hlt : t < (k : ℝ) * (a + b) + a := lt_of_le_of_ne ht.2 heq
      have hrd : T.IsRightDense t := by
        rw [T.isRightDense_iff (mem_iUnion.mpr ⟨k, ht⟩)]
        intro ε hε
        let s := t + min (ε / 2) (((k : ℝ) * (a + b) + a - t) / 2)
        have hpos_m : 0 < min (ε / 2) (((k : ℝ) * (a + b) + a - t) / 2) :=
          lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
        refine ⟨s, mem_iUnion.mpr ⟨k, ?_, ?_⟩, by dsimp [s]; linarith, ?_⟩
        · dsimp [s]; linarith [ht.1]
        · dsimp [s]; linarith [min_le_right (ε / 2) (((k : ℝ) * (a + b) + a - t) / 2)]
        · dsimp [s]; linarith [min_le_left (ε / 2) (((k : ℝ) * (a + b) + a - t) / 2)]
      exact hrd.mu_eq_zero
  exact
    { T := T
      L := a + b
      hL := hab
      zero_mem := mem_iUnion.mpr ⟨0, by simp [seg, ha.le]⟩
      add_period_mem := by
        intro t ht
        obtain ⟨k, hk⟩ := mem_iUnion.mp ht
        refine mem_iUnion.mpr ⟨k + 1, ?_, ?_⟩
        · push_cast; linarith [hk.1]
        · push_cast; linarith [hk.2]
      mu_add_period := by
        intro t ht
        obtain ⟨k, hk⟩ := mem_iUnion.mp ht
        have hk1 : t + (a + b) ∈ seg (k + 1) := by
          refine ⟨?_, ?_⟩ <;> (push_cast; linarith [hk.1, hk.2])
        rw [hmu_seg (k + 1) hk1, hmu_seg k hk]
        have hiff : t + (a + b) = ((k + 1 : ℕ) : ℝ) * (a + b) + a ↔
            t = (k : ℝ) * (a + b) + a := by
          push_cast; constructor <;> intro h <;> linarith
        simp only [hiff] }

end PeriodicTimeScale

end ErgodicPlane
