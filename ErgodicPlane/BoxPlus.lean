/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import ErgodicPlane.BranchCut

/-!
# The Box Plus Operation, Exponential Bridges, and Ergodic Decomposition

This file formalizes Section 4 of John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale* (EJDE 2026):

## Main definitions

* `ErgodicPlane.PeriodicTimeScale.nyquistFreq` (`Ω`): the Nyquist frequency `N π / L` for
  discrete periodic time scales (`p₀ = 0` and finite `rsIco`) and `⊤` (`∞`) otherwise.
* `ErgodicPlane.wrapReal`, `ErgodicPlane.wrapStrip`, `ErgodicPlane.stripAdd`,
  `ErgodicPlane.stripSub`, `ErgodicPlane.stripNeg`: exact wrap-around arithmetic `mod 2 i Ω` on
  the cylinder strip `ℂ^Ω = {w : ℂ | -Ω < Im(w) ≤ Ω}`.
* `ErgodicPlane.PeriodicTimeScale.boxPlus` (`⊞_T`), `boxSub` (`⊟_T`), `boxNeg` (`⊟_T z := 0 ⊟_T z`)
  (**Definition 4.3**).
* `ErgodicPlane.PeriodicTimeScale.ergodicRe` (`Re_T`) and `ergodicIm` (`Im_T`)
  (**Definition 4.7**).

## Main results

* `ErgodicPlane.PeriodicTimeScale.ergodicFreq_mem_strip`: every `z ∈ ℂ_{μ(T)}` maps into `ℂ^Ω`.
* `ErgodicPlane.PeriodicTimeScale.ergodicCylinder_hilgerAdd_mod`,
  `ErgodicPlane.PeriodicTimeScale.ergodicCylinder_hilgerNeg_eq` (**Proposition 4.2**):
  exact congruence `(1/L) ∫_0^L ξ_{μ(t)}(z ⊕_{μ(t)} w) Δt ≡ ξ̄_{B^c}(z) + ξ̄_{B^c}(w) (mod 2πi/L)`
  (specializing to `mod 2iΩ` when `N = 1`, e.g. `hℤ`), and similarly for `⊖_{μ(t)}`.
* `ErgodicPlane.PeriodicTimeScale.zero_boxPlus`, `boxPlus_assoc`, `boxPlus_comm`,
  `boxSub_self`, `boxPlus_boxNeg`, `boxNeg_boxNeg`, `boxNeg_boxSub`, `boxNeg_boxPlus`,
  `boxNeg_gammaZero` (**Proposition 4.4 (1)–(8)**).
* `ErgodicPlane.PeriodicTimeScale.conj_deltaExp_ergodicPureIm` (**Proposition 4.5**):
  `conj(e_{⊙ı ω}(t, t₀)) = e_{⊟_T ⊙ı ω}(t, t₀)`.
* `ErgodicPlane.PeriodicTimeScale.deltaExp_circleMinus_ergodicPureIm` (**Proposition 4.6**):
  `e_{⊖_{μ(t)} ⊙ı ω}(t, t₀) = e_{⊟_T ⊙ı ω}(t, t₀) / ‖e_{⊙ı ω}(t, t₀)‖²`.
* `ErgodicPlane.PeriodicTimeScale.ergodic_decomp` (**Proposition 4.8**):
  `z = Re_T(z) ⊞_T ⊙ı Im_T(z)` whenever `⊙ı Im_T(z)` exists.
-/

@[expose] public section

open Set Filter Topology Real Complex MeasureTheory TimeScale

namespace ErgodicPlane

/-! ### Strip arithmetic `mod 2 i Ω` on `ℂ^Ω` -/

/-- Wrap a real number `y` into the half-open interval `(-Ω₀, Ω₀]` modulo `2 * Ω₀`
(for `Ω₀ > 0`). -/
noncomputable def wrapReal (Ω₀ y : ℝ) : ℝ :=
  y - (⌈(y - Ω₀) / (2 * Ω₀)⌉ : ℤ) * (2 * Ω₀)

theorem wrapReal_mem_Ioc {Ω₀ : ℝ} (hΩ : 0 < Ω₀) (y : ℝ) :
    -Ω₀ < wrapReal Ω₀ y ∧ wrapReal Ω₀ y ≤ Ω₀ := by
  unfold wrapReal
  have h2Ω : 0 < 2 * Ω₀ := by linarith
  set k : ℤ := ⌈(y - Ω₀) / (2 * Ω₀)⌉
  have h1 : (y - Ω₀) / (2 * Ω₀) ≤ (k : ℝ) := Int.le_ceil _
  have h2 : (k : ℝ) < (y - Ω₀) / (2 * Ω₀) + 1 := Int.ceil_lt_add_one _
  have h1' : y - Ω₀ ≤ (k : ℝ) * (2 * Ω₀) := (div_le_iff₀ h2Ω).mp h1
  have h2' : (k : ℝ) * (2 * Ω₀) < y + Ω₀ := by
    have := mul_lt_mul_of_pos_right h2 h2Ω
    rw [add_mul, one_mul, div_mul_cancel₀ _ h2Ω.ne'] at this
    linarith
  exact ⟨by linarith, by linarith⟩

theorem wrapReal_unique {Ω₀ y y' : ℝ} (hΩ : 0 < Ω₀) (hy'1 : -Ω₀ < y') (hy'2 : y' ≤ Ω₀)
    {m : ℤ} (hm : y' = y - (m : ℝ) * (2 * Ω₀)) : y' = wrapReal Ω₀ y := by
  have h2Ω : 0 < 2 * Ω₀ := by linarith
  have hw := wrapReal_mem_Ioc hΩ y
  set k : ℤ := ⌈(y - Ω₀) / (2 * Ω₀)⌉
  have hdiff : ((k - m : ℤ) : ℝ) * (2 * Ω₀) = y' - wrapReal Ω₀ y := by
    unfold wrapReal
    push_cast
    linarith
  have hlt1 : -(2 * Ω₀) < ((k - m : ℤ) : ℝ) * (2 * Ω₀) := by linarith [hw.1, hw.2]
  have hlt2 : ((k - m : ℤ) : ℝ) * (2 * Ω₀) < 2 * Ω₀ := by linarith [hw.1, hw.2]
  have hk1 : (-1 : ℝ) < ((k - m : ℤ) : ℝ) := by nlinarith
  have hk2 : ((k - m : ℤ) : ℝ) < 1 := by nlinarith
  have hkm : k - m = 0 := by
    have h1 : (-1 : ℤ) < k - m := by exact_mod_cast hk1
    have h2 : k - m < (1 : ℤ) := by exact_mod_cast hk2
    omega
  have heq : k = m := sub_eq_zero.mp hkm
  unfold wrapReal
  rw [show ⌈(y - Ω₀) / (2 * Ω₀)⌉ = m from heq]
  exact hm

theorem wrapReal_eq_self {Ω₀ y : ℝ} (hΩ : 0 < Ω₀) (h1 : -Ω₀ < y) (h2 : y ≤ Ω₀) :
    wrapReal Ω₀ y = y :=
  (wrapReal_unique hΩ h1 h2 (m := 0) (by simp)).symm

theorem wrapReal_add_left {Ω₀ : ℝ} (hΩ : 0 < Ω₀) (y₁ y₂ : ℝ) :
    wrapReal Ω₀ (wrapReal Ω₀ y₁ + y₂) = wrapReal Ω₀ (y₁ + y₂) := by
  have hw := wrapReal_mem_Ioc hΩ (y₁ + y₂)
  symm
  refine wrapReal_unique hΩ hw.1 hw.2
    (m := ⌈(y₁ + y₂ - Ω₀) / (2 * Ω₀)⌉ - ⌈(y₁ - Ω₀) / (2 * Ω₀)⌉) ?_
  unfold wrapReal
  push_cast
  ring

theorem wrapReal_add_right {Ω₀ : ℝ} (hΩ : 0 < Ω₀) (y₁ y₂ : ℝ) :
    wrapReal Ω₀ (y₁ + wrapReal Ω₀ y₂) = wrapReal Ω₀ (y₁ + y₂) := by
  rw [add_comm, wrapReal_add_left hΩ, add_comm]

theorem wrapReal_neg_wrapReal {Ω₀ : ℝ} (hΩ : 0 < Ω₀) (y : ℝ) :
    wrapReal Ω₀ (-wrapReal Ω₀ y) = wrapReal Ω₀ (-y) := by
  have hw := wrapReal_mem_Ioc hΩ (-y)
  symm
  refine wrapReal_unique hΩ hw.1 hw.2
    (m := ⌈(-y - Ω₀) / (2 * Ω₀)⌉ + ⌈(y - Ω₀) / (2 * Ω₀)⌉) ?_
  unfold wrapReal
  push_cast
  ring

/-- The cylinder strip `ℂ^Ω = {w : ℂ | -Ω < Im(w) ≤ Ω}` for `Ω : WithTop ℝ` (all of `ℂ` when
`Ω = ⊤`). -/
def ergodicStrip (Ω : WithTop ℝ) : Set ℂ :=
  match Ω with
  | ⊤ => Set.univ
  | (Ω₀ : ℝ) => {w : ℂ | -Ω₀ < w.im ∧ w.im ≤ Ω₀}

/-- Wrap `w : ℂ` into `ℂ^Ω` modulo `2 i Ω` (identity when `Ω = ⊤`). -/
noncomputable def wrapStrip (Ω : WithTop ℝ) (w : ℂ) : ℂ :=
  match Ω with
  | ⊤ => w
  | (Ω₀ : ℝ) => (w.re : ℂ) + Complex.I * (wrapReal Ω₀ w.im : ℂ)

/-- Addition modulo `2 i Ω` on `ℂ^Ω`. -/
noncomputable def stripAdd (Ω : WithTop ℝ) (w₁ w₂ : ℂ) : ℂ :=
  wrapStrip Ω (w₁ + w₂)

/-- Subtraction modulo `2 i Ω` on `ℂ^Ω`. -/
noncomputable def stripSub (Ω : WithTop ℝ) (w₁ w₂ : ℂ) : ℂ :=
  wrapStrip Ω (w₁ - w₂)

/-- Unary negation modulo `2 i Ω` on `ℂ^Ω`. -/
noncomputable def stripNeg (Ω : WithTop ℝ) (w : ℂ) : ℂ :=
  wrapStrip Ω (-w)

theorem wrapStrip_re (Ω : WithTop ℝ) (w : ℂ) : (wrapStrip Ω w).re = w.re := by
  cases Ω with
  | top => rfl
  | coe Ω₀ => simp [wrapStrip]

theorem wrapStrip_eq_self {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) {w : ℂ}
    (hw : w ∈ ergodicStrip Ω) : wrapStrip Ω w = w := by
  cases Ω with
  | top => rfl
  | coe Ω₀ =>
    have hΩ₀ : 0 < Ω₀ := WithTop.coe_lt_coe.mp hΩ
    apply Complex.ext
    · simp [wrapStrip]
    · simp only [wrapStrip, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact wrapReal_eq_self hΩ₀ hw.1 hw.2

theorem wrapStrip_add_left {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w₁ w₂ : ℂ) :
    wrapStrip Ω (wrapStrip Ω w₁ + w₂) = wrapStrip Ω (w₁ + w₂) := by
  cases Ω with
  | top => rfl
  | coe Ω₀ =>
    have hΩ₀ : 0 < Ω₀ := WithTop.coe_lt_coe.mp hΩ
    apply Complex.ext
    · simp [wrapStrip]
    · simp only [wrapStrip, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact wrapReal_add_left hΩ₀ w₁.im w₂.im

theorem wrapStrip_add_right {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w₁ w₂ : ℂ) :
    wrapStrip Ω (w₁ + wrapStrip Ω w₂) = wrapStrip Ω (w₁ + w₂) := by
  rw [add_comm, wrapStrip_add_left hΩ, add_comm]

theorem wrapStrip_neg_wrapStrip {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w : ℂ) :
    wrapStrip Ω (-wrapStrip Ω w) = wrapStrip Ω (-w) := by
  cases Ω with
  | top => rfl
  | coe Ω₀ =>
    have hΩ₀ : 0 < Ω₀ := WithTop.coe_lt_coe.mp hΩ
    apply Complex.ext
    · simp [wrapStrip]
    · simp only [wrapStrip, Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      exact wrapReal_neg_wrapReal hΩ₀ w.im

theorem stripAdd_assoc {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w₁ w₂ w₃ : ℂ) :
    stripAdd Ω (stripAdd Ω w₁ w₂) w₃ = stripAdd Ω w₁ (stripAdd Ω w₂ w₃) := by
  unfold stripAdd
  rw [wrapStrip_add_left hΩ, wrapStrip_add_right hΩ, add_assoc]

theorem stripAdd_comm (Ω : WithTop ℝ) (w₁ w₂ : ℂ) :
    stripAdd Ω w₁ w₂ = stripAdd Ω w₂ w₁ := by
  unfold stripAdd
  rw [add_comm]

theorem zero_stripAdd {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) {w : ℂ}
    (hw : w ∈ ergodicStrip Ω) : stripAdd Ω 0 w = w := by
  unfold stripAdd
  rw [zero_add, wrapStrip_eq_self hΩ hw]

theorem stripSub_self {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w : ℂ) :
    stripSub Ω w w = 0 := by
  unfold stripSub
  rw [sub_self]
  refine wrapStrip_eq_self hΩ ?_
  cases Ω with
  | top => trivial
  | coe Ω₀ =>
    have hΩ₀ : 0 < Ω₀ := WithTop.coe_lt_coe.mp hΩ
    exact ⟨by simp [hΩ₀], by simp [hΩ₀.le]⟩

theorem stripAdd_stripNeg {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w : ℂ) :
    stripAdd Ω w (stripNeg Ω w) = 0 := by
  unfold stripAdd stripNeg
  rw [wrapStrip_add_right hΩ, add_neg_cancel]
  simpa only [stripSub, sub_self] using stripSub_self hΩ w

theorem stripNeg_stripNeg {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) {w : ℂ}
    (hw : w ∈ ergodicStrip Ω) : stripNeg Ω (stripNeg Ω w) = w := by
  unfold stripNeg
  rw [wrapStrip_neg_wrapStrip hΩ, neg_neg, wrapStrip_eq_self hΩ hw]

theorem stripNeg_stripSub {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w₁ w₂ : ℂ) :
    stripNeg Ω (stripSub Ω w₁ w₂) = stripSub Ω w₂ w₁ := by
  unfold stripNeg stripSub
  rw [wrapStrip_neg_wrapStrip hΩ, neg_sub]

theorem stripNeg_stripAdd {Ω : WithTop ℝ} (hΩ : (0 : WithTop ℝ) < Ω) (w₁ w₂ : ℂ) :
    stripNeg Ω (stripAdd Ω w₁ w₂) = stripAdd Ω (stripNeg Ω w₁) (stripNeg Ω w₂) := by
  unfold stripNeg stripAdd
  rw [wrapStrip_neg_wrapStrip hΩ, wrapStrip_add_left hΩ, wrapStrip_add_right hΩ, neg_add]

theorem zero_stripSub (Ω : WithTop ℝ) (w : ℂ) : stripSub Ω 0 w = stripNeg Ω w := by
  simp [stripSub, stripNeg]

/-! ### Nyquist frequency `Ω` of a periodic time scale -/

namespace PeriodicTimeScale

variable (P : PeriodicTimeScale)

/-- The Nyquist frequency `Ω` of a periodic time scale `P`:
equals `N * π / L` when `P` is purely discrete with `N` right-scattered points per period
(`p₀ = 0` and `rsIco` finite), and `⊤` (`∞`) otherwise. -/
noncomputable def nyquistFreq : WithTop ℝ :=
  open scoped Classical in
  if h : P.contDensity = 0 ∧ P.rsIco.Finite then
    ((h.2.toFinset.card : ℝ) * Real.pi / P.L : ℝ)
  else ⊤

theorem nyquistFreq_pos : (0 : WithTop ℝ) < P.nyquistFreq := by
  unfold nyquistFreq
  split_ifs with h
  · rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
    have hne : P.rsIco.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htsum0 : ∑' t : P.rsIco, P.T.μ t = 0 := by
        have : IsEmpty P.rsIco := Set.isEmpty_coe_sort.mpr hempty
        exact tsum_empty
      have h1 := P.contDensity_add_tsum
      rw [h.1, htsum0, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    obtain ⟨t, ht⟩ := hne
    have hcard : 0 < (h.2.toFinset.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, h.2.mem_toFinset.mpr ht⟩)
    exact div_pos (mul_pos hcard Real.pi_pos) P.hL
  · exact WithTop.coe_lt_top 0

/-- Every point `z ∈ ℂ_{μ(T)}` maps under `ξ̄` into the cylinder strip `ℂ^Ω`. -/
theorem ergodicCylinder_mem_strip {z : ℂ} (hz : z ∈ regressivePlane P.T) :
    P.ergodicCylinder z ∈ ergodicStrip P.nyquistFreq := by
  unfold nyquistFreq
  split_ifs with h
  · rcases h with ⟨hp0, hfin⟩
    set F : Finset ℝ := hfin.toFinset
    have hcard_pos : 0 < F.card := by
      by_contra h0
      have hcard0 : F.card = 0 := Nat.eq_zero_of_not_pos h0
      have hempty : P.rsIco = ∅ := by
        ext t
        simp only [mem_empty_iff_false, iff_false]
        intro ht
        exact Finset.notMem_empty t (Finset.card_eq_zero.mp hcard0 ▸ hfin.mem_toFinset.mpr ht)
      have htsum0 : ∑' t : P.rsIco, P.T.μ t = 0 := by
        have : IsEmpty P.rsIco := Set.isEmpty_coe_sort.mpr hempty
        exact tsum_empty
      have h1 := P.contDensity_add_tsum
      rw [hp0, htsum0, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    -- Bijection between `P.rsIco` and `F`.
    let e : P.rsIco ≃ F :=
      { toFun := fun t ↦ ⟨t.1, hfin.mem_toFinset.mpr t.2⟩
        invFun := fun t ↦ ⟨t.1, hfin.mem_toFinset.mp t.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfreq_off : ∀ w : ℂ, P.ergodicFreqOff w =
        P.L⁻¹ * ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * w).arg := by
      intro w
      rw [P.ergodicFreqOff_eq_tsum w, hp0, zero_mul, zero_add]
      congr 1
      rw [← Equiv.tsum_eq e.symm]
      rw [tsum_fintype, ← Finset.sum_attach (s := F)]
      rfl
    change -((F.card : ℝ) * Real.pi / P.L) < (P.ergodicCylinder z).im ∧
      (P.ergodicCylinder z).im ≤ (F.card : ℝ) * Real.pi / P.L
    by_cases hBc : z ∈ P.branchCutCompl
    · rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hBc, P.ergodicCylinderOff_im, hfreq_off z]
      have hneF : F.Nonempty := Finset.card_pos.mp hcard_pos
      have hgt : -((F.card : ℝ) * Real.pi) < ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * z).arg := by
        have h1 : ∑ _t ∈ F, (-Real.pi) < ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * z).arg :=
          Finset.sum_lt_sum_of_nonempty hneF fun t _ ↦ Complex.neg_pi_lt_arg _
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
      have hle : ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * z).arg ≤ (F.card : ℝ) * Real.pi := by
        have h1 : ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * z).arg ≤ ∑ _t ∈ F, Real.pi :=
          Finset.sum_le_sum fun t _ ↦ Complex.arg_le_pi _
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
      constructor
      · rw [div_eq_inv_mul, ← mul_neg]
        exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr P.hL)
      · rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr P.hL.le)
    · have hB : z ∈ P.branchCut := by simpa [branchCutCompl] using hBc
      have hzim : z.im = 0 := by
        unfold branchCut at hB; split_ifs at hB with hmax
        · exact hB.1
        · exact hB.elim
      have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
      have hx : z.re ∈ P.puncturedCutReal := ⟨hzR.symm ▸ hB, hzR.symm ▸ hz⟩
      have hω_le : P.ergodicFreqOff (z.re : ℂ) ≤ (F.card : ℝ) * Real.pi / P.L := by
        rw [hfreq_off (z.re : ℂ)]
        have h1 : ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * (z.re : ℂ)).arg ≤ ∑ _t ∈ F, Real.pi :=
          Finset.sum_le_sum fun t _ ↦ Complex.arg_le_pi _
        simp only [Finset.sum_const, nsmul_eq_mul] at h1
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr P.hL.le)
      rw [P.ergodicCylinder_eq_of_mem_branchCut hB]
      unfold ergodicCylinderOnCut
      by_cases hleft : ∀ t : P.rsIco, 1 + P.T.μ t * z.re < 0
      · simp only [eq_true hleft, hp0, true_or, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
          zero_add]
        exact ⟨lt_trans (neg_lt_zero.mpr (by positivity [Real.pi_pos, P.hL, hcard_pos]))
          (P.ergodicFreqOff_real_pos hx), hω_le⟩
      · push Not at hleft
        obtain ⟨t₀, ht₀⟩ := hleft
        have ht₀F : (t₀ : ℝ) ∈ F := hfin.mem_toFinset.mpr t₀.2
        have harg0 : (1 + (P.T.μ t₀ : ℂ) * (z.re : ℂ)).arg < Real.pi := by
          have heq : 1 + (P.T.μ t₀ : ℂ) * (z.re : ℂ) = ((1 + P.T.μ t₀ * z.re : ℝ) : ℂ) := by
            push_cast; ring
          rw [heq, Complex.arg_ofReal_of_nonneg ht₀]
          exact Real.pi_pos
        have hω_lt : P.ergodicFreqOff (z.re : ℂ) < (F.card : ℝ) * Real.pi / P.L := by
          rw [hfreq_off (z.re : ℂ)]
          have h1 : ∑ t ∈ F, (1 + (P.T.μ t : ℂ) * (z.re : ℂ)).arg < ∑ _t ∈ F, Real.pi :=
            Finset.sum_lt_sum (fun t _ ↦ Complex.arg_le_pi _) ⟨t₀.1, ht₀F, harg0⟩
          simp only [Finset.sum_const, nsmul_eq_mul] at h1
          rw [div_eq_inv_mul]
          exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr P.hL)
        have hnot : ¬∀ t : P.rsIco, 1 + P.T.μ t * z.re < 0 := fun hall ↦ by linarith [hall t₀]
        simp only [hnot, ↓reduceIte]
        split_ifs
        · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
          exact ⟨neg_lt_neg hω_lt,
            le_trans (neg_nonpos.mpr (P.ergodicFreqOff_real_pos hx).le)
              (by positivity [Real.pi_pos, P.hL])⟩
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, zero_mul, one_mul, zero_add]
          exact ⟨lt_trans (neg_lt_zero.mpr (by positivity [Real.pi_pos, P.hL, hcard_pos]))
            (P.ergodicFreqOff_real_pos hx), hω_lt.le⟩
  · trivial

/-! ### Proposition 4.2: Averaged cylinder transformation of `⊕_{μ(t)}` and `⊖_{μ(t)}` -/

/-- **Proposition 4.2 (Pointwise `⊕_{μ(t)}`)**: For all `z, w ∈ ℂ_{μ(T)}`, the period average of
`ξ_{μ(t)}(z ⊕_{μ(t)} w)` equals `ξ̄_{B^c}(z) + ξ̄_{B^c}(w)` modulo `2πi / L`:
`∃ K : ℤ, (1 / L) ∫_0^L ξ_{μ(t)}(z ⊕_{μ(t)} w) Δt = ξ̄_{B^c}(z) + ξ̄_{B^c}(w) + K * (2πi / L)`.

Note: On a uniform discrete time scale `hℤ` (`N = 1`, `L = h`, `Ω = π/h`), `2πi / L = 2iΩ`,
recovering the `mod 2iΩ` congruence. On nonuniform discrete periodic time scales (`N ≥ 2`),
individual graininesses may wrap independently by multiples of `2πi / L` (`= 2iΩ / N`). -/
theorem ergodicCylinder_hilgerAdd_mod {z w : ℂ} (hz : z ∈ regressivePlane P.T)
    (hw : w ∈ regressivePlane P.T) :
    ∃ K : ℤ, (P.L : ℂ)⁻¹ * P.T.deltaIntegral
        (fun τ ↦ cylinder (P.T.μ τ) (hilgerAdd (P.T.μ τ) z w)) 0 P.L =
      P.ergodicCylinderOff z + P.ergodicCylinderOff w +
        (K : ℂ) * (2 * Real.pi * Complex.I / (P.L : ℂ)) := by
  have hadd_rd : P.T.IsRdContinuous (fun τ ↦ hilgerAdd (P.T.μ τ) z w) := by
    unfold hilgerAdd
    exact ((isRdContinuous_const P.T z).add (isRdContinuous_const P.T w)).add
      (((P.T.isRdContinuous_mu.comp_continuous Complex.continuous_ofReal).mul
        (isRdContinuous_const P.T z)).mul (isRdContinuous_const P.T w))
  have hint_add : IntegrableOn (fun τ ↦ cylinder (P.T.μ τ) (hilgerAdd (P.T.μ τ) z w))
      (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (P.T.isRdContinuous_cylinder hadd_rd).integrableOn_Ico P.zero_mem P.L_mem
  have hint_z : IntegrableOn (fun τ ↦ cylinder (P.T.μ τ) z) (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)).integrableOn_Ico P.zero_mem P.L_mem
  have hint_w : IntegrableOn (fun τ ↦ cylinder (P.T.μ τ) w) (Ico (0 : ℝ) P.L) P.T.deltaMeasure :=
    (P.T.isRdContinuous_cylinder (isRdContinuous_const P.T w)).integrableOn_Ico P.zero_mem P.L_mem
  -- For each `t ∈ P.rsIco`, extract the integer wrapping number `k t : ℤ`.
  have hk_ex : ∀ t : P.rsIco, ∃ k : ℤ,
      (P.T.μ t : ℂ) * cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w) -
        ((P.T.μ t : ℂ) * cylinder (P.T.μ t) z + (P.T.μ t : ℂ) * cylinder (P.T.μ t) w) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro t
    obtain ⟨k, hk⟩ := cylinder_hilgerAdd_mod t.2.2.2 (hz t t.2.1) (hw t t.2.1)
    refine ⟨k, ?_⟩
    have hμC : (P.T.μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.2.2.2.ne'
    have hmul := congrArg (fun x : ℂ ↦ (P.T.μ t : ℂ) * x) hk
    have hdiv : (P.T.μ t : ℂ) * ((k : ℂ) * (2 * Real.pi * Complex.I / (P.T.μ t : ℂ))) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hμC]
    rw [mul_add, mul_add, hdiv] at hmul
    rw [hmul]
    ring
  choose k hk using hk_ex
  -- Show `k t = 0` for all sufficiently small `μ(t)` (hence `{t | k t ≠ 0}` is finite!).
  let ε : ℝ := (2 * (‖z‖ + ‖w‖ + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hsmall_zero : ∀ t : P.rsIco, P.T.μ t < ε → k t = 0 := by
    intro t htlt
    have hμC : (P.T.μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.2.2.2.ne'
    have harg_bound : ∀ u : ℂ, ‖u‖ ≤ ‖z‖ + ‖w‖ + 1 →
        |(1 + (P.T.μ t : ℂ) * u).arg| < Real.pi / 2 := by
      intro u hu
      have hprod : P.T.μ t * ‖u‖ < 1 / 2 := by
        have h1 : P.T.μ t * ‖u‖ ≤ P.T.μ t * (‖z‖ + ‖w‖ + 1) :=
          mul_le_mul_of_nonneg_left hu t.2.2.2.le
        have h2 : P.T.μ t * (‖z‖ + ‖w‖ + 1) < ε * (‖z‖ + ‖w‖ + 1) :=
          mul_lt_mul_of_pos_right htlt (by positivity)
        have h3 : ε * (‖z‖ + ‖w‖ + 1) = 1 / 2 := by
          dsimp only [ε]; field_simp [(by positivity : 0 < ‖z‖ + ‖w‖ + 1).ne']
        linarith
      have hre_pos : 0 < (1 + (P.T.μ t : ℂ) * u).re := by
        have h1 : |((P.T.μ t : ℂ) * u).re| ≤ ‖(P.T.μ t : ℂ) * u‖ := Complex.abs_re_le_norm _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t.2.2.2] at h1
        have h2 := (abs_le.mp h1).1
        simp only [Complex.add_re, Complex.one_re]
        linarith
      exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hz_arg := harg_bound z (by linarith [norm_nonneg w])
    have hw_arg := harg_bound w (by linarith [norm_nonneg z])
    have him := congrArg Complex.im (hk t)
    have hlhs : ((P.T.μ t : ℂ) * cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w) -
        ((P.T.μ t : ℂ) * cylinder (P.T.μ t) z + (P.T.μ t : ℂ) * cylinder (P.T.μ t) w)).im =
        (1 + (P.T.μ t : ℂ) * hilgerAdd (P.T.μ t) z w).arg -
          ((1 + (P.T.μ t : ℂ) * z).arg + (1 + (P.T.μ t : ℂ) * w).arg) := by
      simp only [cylinder_of_ne_zero t.2.2.2.ne', mul_div_cancel₀ _ hμC, Complex.sub_im,
        Complex.add_im, Complex.log_im]
    have hrhs : ((k t : ℂ) * (2 * Real.pi * Complex.I)).im = (k t : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    rw [hlhs, hrhs] at him
    have hsum_arg : |(1 + (P.T.μ t : ℂ) * z).arg + (1 + (P.T.μ t : ℂ) * w).arg| < Real.pi := by
      linarith [abs_add_le (1 + (P.T.μ t : ℂ) * z).arg (1 + (P.T.μ t : ℂ) * w).arg]
    have hprod_arg := Complex.neg_pi_lt_arg (1 + (P.T.μ t : ℂ) * hilgerAdd (P.T.μ t) z w)
    have hprod_arg2 := Complex.arg_le_pi (1 + (P.T.μ t : ℂ) * hilgerAdd (P.T.μ t) z w)
    have hk_lt1 : |(k t : ℝ)| < 1 := by
      have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have habs : |(k t : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← him]
        rw [abs_lt]
        have h1 := (abs_lt.mp hsum_arg).1
        have h2 := (abs_lt.mp hsum_arg).2
        exact ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos h2pi] at habs
      nlinarith
    have hk_int1 : (-1 : ℤ) < k t := by exact_mod_cast (abs_lt.mp hk_lt1).1
    have hk_int2 : k t < 1 := by exact_mod_cast (abs_lt.mp hk_lt1).2
    omega
  have hfin_k : ({t : P.rsIco | k t ≠ 0}).Finite := by
    have hsub : Subtype.val '' {t : P.rsIco | k t ≠ 0} ⊆
        {t : ℝ | t ∈ P.T ∧ t ∈ Ico (0 : ℝ) P.L ∧ ε ≤ P.T.μ t} := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t.2.1, t.2.2.1, ?_⟩
      by_contra hlt
      exact ht (hsmall_zero t (not_le.mp hlt))
    exact Set.Finite.of_finite_image ((P.finite_Ico_mu_ge hε).subset hsub)
      (Subtype.val_injective.injOn)
  let F : Finset P.rsIco := hfin_k.toFinset
  refine ⟨∑ t ∈ F, k t, ?_⟩
  -- Use `deltaIntegral_comp_mu_eq` on all three integrals!
  have h1 := P.deltaIntegral_comp_mu_eq (g := fun h ↦ cylinder h (hilgerAdd h z w)) hint_add
  have h2 := P.deltaIntegral_comp_mu_eq (g := fun h ↦ cylinder h z) hint_z
  have h3 := P.deltaIntegral_comp_mu_eq (g := fun h ↦ cylinder h w) hint_w
  have hs1 :=
    P.summable_mu_smul_of_integrableOn (g := fun h ↦ cylinder h (hilgerAdd h z w)) hint_add
  have hs2 := P.summable_mu_smul_of_integrableOn (g := fun h ↦ cylinder h z) hint_z
  have hs3 := P.summable_mu_smul_of_integrableOn (g := fun h ↦ cylinder h w) hint_w
  unfold ergodicCylinderOff
  rw [h1, h2, h3]
  have hzero_term : cylinder 0 (hilgerAdd 0 z w) = cylinder 0 z + cylinder 0 w := by
    simp [hilgerAdd]
  have htsum_diff :
      (∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w)) -
        ((∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) z) +
          (∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) w)) =
        ((∑ t ∈ F, k t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← Summable.tsum_add hs2 hs3, ← Summable.tsum_sub hs1 (hs2.add hs3)]
    have hpt : (fun t : P.rsIco ↦ P.T.μ t • cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w) -
          (P.T.μ t • cylinder (P.T.μ t) z + P.T.μ t • cylinder (P.T.μ t) w)) =
        fun t : P.rsIco ↦ (k t : ℂ) * (2 * Real.pi * Complex.I) := by
      ext t
      simpa only [Complex.real_smul] using hk t
    rw [hpt, tsum_eq_sum (s := F) fun t ht ↦ by
      have hk0 : k t = 0 := by
        by_contra hne
        exact ht (hfin_k.mem_toFinset.mpr hne)
      simp [hk0]]
    rw [← Finset.sum_mul, Int.cast_sum]
  have hdiff_eq :
      (P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal •
          cylinder 0 (hilgerAdd 0 z w) +
          ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w)) -
        ((P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 z +
          ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) z) +
        (P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 w +
          ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) w)) =
      ((∑ t ∈ F, k t : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (P.L : ℂ)) := by
    rw [hzero_term, smul_add]
    have halg : (P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 z +
        (volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 w +
        ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w)) -
      ((P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 z +
        ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) z) +
      (P.L : ℂ)⁻¹ * ((volume (Ico (0 : ℝ) P.L ∩ (P.T : Set ℝ))).toReal • cylinder 0 w +
        ∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) w)) =
      (P.L : ℂ)⁻¹ * ((∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) (hilgerAdd (P.T.μ t) z w)) -
        ((∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) z) +
          (∑' t : P.rsIco, P.T.μ t • cylinder (P.T.μ t) w))) := by ring
    rw [halg, htsum_diff, div_eq_inv_mul]
    ring
  linear_combination hdiff_eq

/-- **Proposition 4.2 (Pointwise `⊖_{μ(t)}` on `B^c`)**: For every `z ∈ B^c`,
`(1 / L) ∫_0^L ξ_{μ(t)}(⊖_{μ(t)} z) Δt = -ξ̄_{B^c}(z)`. -/
theorem ergodicCylinder_hilgerNeg_eq {z : ℂ} (hz : z ∈ P.branchCutCompl) :
    (P.L : ℂ)⁻¹ * P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) (hilgerNeg (P.T.μ τ) z)) 0 P.L =
      -P.ergodicCylinderOff z := by
  unfold ergodicCylinderOff
  rw [← mul_neg, P.T.deltaIntegral_of_le _ P.hL.le, P.T.deltaIntegral_of_le _ P.hL.le,
    ← integral_neg]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [P.T.ae_mem_deltaMeasure] with τ hτ _
  rcases eq_or_lt_of_le (P.T.mu_nonneg τ) with hμ0 | hμpos
  · simp [← hμ0, hilgerNeg]
  · have h1 : 1 + (P.T.μ τ : ℂ) * hilgerNeg (P.T.μ τ) z = (1 + (P.T.μ τ : ℂ) * z)⁻¹ := by
      unfold hilgerNeg
      have hne : 1 + (P.T.μ τ : ℂ) * z ≠ 0 := P.branchCutCompl_subset_regressivePlane hz τ hτ
      field_simp [hne]
      ring
    rw [cylinder_of_ne_zero hμpos.ne', cylinder_of_ne_zero hμpos.ne', h1, ← neg_div]
    congr 1
    have harg_ne : (1 + (P.T.μ τ : ℂ) * z).arg ≠ Real.pi := by
      intro harg
      have hslit := P.one_add_mu_mul_mem_slitPlane hz hτ
      rw [Complex.mem_slitPlane_iff] at hslit
      have hneg := Complex.arg_eq_pi_iff.mp harg
      rcases hslit with hre | him
      · linarith [hneg.1]
      · exact him hneg.2
    exact Complex.log_inv _ harg_ne

/-! ### Definition 4.3 & Proposition 4.4: Box Plus `⊞_T` and Box Minus `⊟_T` -/

/-- **Definition 4.3**: Box plus `z ⊞_T w = ξ̄⁻¹(ξ̄(z) + ξ̄(w) (mod 2iΩ))` as a partial operation
(`Option ℂ`). -/
noncomputable def boxPlus (z w : ℂ) : Option ℂ :=
  P.ergodicCylinderInv (stripAdd P.nyquistFreq (P.ergodicCylinder z) (P.ergodicCylinder w))

/-- **Definition 4.3**: Box minus `z ⊟_T w = ξ̄⁻¹(ξ̄(z) - ξ̄(w) (mod 2iΩ))`. -/
noncomputable def boxSub (z w : ℂ) : Option ℂ :=
  P.ergodicCylinderInv (stripSub P.nyquistFreq (P.ergodicCylinder z) (P.ergodicCylinder w))

/-- **Definition 4.3**: Unary box minus `⊟_T z := 0 ⊟_T z = ξ̄⁻¹(-ξ̄(z) (mod 2iΩ))`. -/
noncomputable def boxNeg (z : ℂ) : Option ℂ :=
  P.boxSub 0 z

theorem boxNeg_eq_inv_stripNeg (z : ℂ) :
    P.boxNeg z = P.ergodicCylinderInv (stripNeg P.nyquistFreq (P.ergodicCylinder z)) := by
  unfold boxNeg boxSub
  rw [P.ergodicCylinder_zero, zero_stripSub]

/-- **Proposition 4.4(1)**: `0 ⊞_T z = z` for every `z ∈ ℂ_{μ(T)}`. -/
theorem zero_boxPlus {z : ℂ} (hz : z ∈ regressivePlane P.T) : P.boxPlus 0 z = some z := by
  unfold boxPlus
  rw [P.ergodicCylinder_zero, zero_stripAdd P.nyquistFreq_pos (P.ergodicCylinder_mem_strip hz),
    P.ergodicCylinderInv_ergodicCylinder hz]

/-- **Proposition 4.4(2)**: Associativity: if `z ⊞_T w = zw` and `w ⊞_T u = wu`, then
`(z ⊞_T w) ⊞_T u = z ⊞_T (w ⊞_T u)` (as `Option ℂ`, so one exists iff the other does and they
agree!). -/
theorem boxPlus_assoc {z w u zw wu : ℂ} (hzw : P.boxPlus z w = some zw)
    (hwu : P.boxPlus w u = some wu) : P.boxPlus zw u = P.boxPlus z wu := by
  obtain ⟨_, hzw_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hzw
  obtain ⟨_, hwu_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hwu
  unfold boxPlus
  rw [hzw_eq, hwu_eq, stripAdd_assoc P.nyquistFreq_pos]

/-- **Proposition 4.4(3)**: Commutativity: `z ⊞_T w = w ⊞_T z`. -/
theorem boxPlus_comm (z w : ℂ) : P.boxPlus z w = P.boxPlus w z := by
  unfold boxPlus
  rw [stripAdd_comm]

/-- **Proposition 4.4(4), part (a)**: `z ⊟_T z = 0`. -/
theorem boxSub_self (z : ℂ) : P.boxSub z z = some 0 := by
  have h0reg : (0 : ℂ) ∈ regressivePlane P.T := fun _ _ ↦ by simp
  unfold boxSub
  rw [stripSub_self P.nyquistFreq_pos]
  exact (congrArg P.ergodicCylinderInv P.ergodicCylinder_zero.symm).trans
    (P.ergodicCylinderInv_ergodicCylinder h0reg)

/-- **Proposition 4.4(4), part (b)**: If `⊟_T z = nz`, then `z ⊞_T nz = 0`. -/
theorem boxPlus_boxNeg {z nz : ℂ} (hnz : P.boxNeg z = some nz) : P.boxPlus z nz = some 0 := by
  have h0reg : (0 : ℂ) ∈ regressivePlane P.T := fun _ _ ↦ by simp
  rw [P.boxNeg_eq_inv_stripNeg] at hnz
  obtain ⟨_, hnz_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hnz
  unfold boxPlus
  rw [hnz_eq, stripAdd_stripNeg P.nyquistFreq_pos]
  exact (congrArg P.ergodicCylinderInv P.ergodicCylinder_zero.symm).trans
    (P.ergodicCylinderInv_ergodicCylinder h0reg)

/-- **Proposition 4.4(5)**: Involution: if `z ∈ ℂ_{μ(T)}` and `⊟_T z = nz`, then `⊟_T nz = z`. -/
theorem boxNeg_boxNeg {z nz : ℂ} (hz : z ∈ regressivePlane P.T) (hnz : P.boxNeg z = some nz) :
    P.boxNeg nz = some z := by
  rw [P.boxNeg_eq_inv_stripNeg] at hnz ⊢
  obtain ⟨_, hnz_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hnz
  rw [hnz_eq, stripNeg_stripNeg P.nyquistFreq_pos (P.ergodicCylinder_mem_strip hz),
    P.ergodicCylinderInv_ergodicCylinder hz]

/-- **Proposition 4.4(6)**: If `z ⊟_T w = d`, then `⊟_T d = w ⊟_T z`. -/
theorem boxNeg_boxSub {z w d : ℂ} (hd : P.boxSub z w = some d) : P.boxNeg d = P.boxSub w z := by
  obtain ⟨_, hd_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hd
  rw [P.boxNeg_eq_inv_stripNeg, hd_eq, stripNeg_stripSub P.nyquistFreq_pos]
  rfl

/-- **Proposition 4.4(7)**: If `z ⊞_T w = s`, `⊟_T z = nz`, and `⊟_T w = nw`, then
`⊟_T s = nz ⊞_T nw`. -/
theorem boxNeg_boxPlus {z w s nz nw : ℂ} (hs : P.boxPlus z w = some s)
    (hnz : P.boxNeg z = some nz) (hnw : P.boxNeg w = some nw) :
    P.boxNeg s = P.boxPlus nz nw := by
  obtain ⟨_, hs_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hs
  rw [P.boxNeg_eq_inv_stripNeg] at hnz hnw ⊢
  obtain ⟨_, hnz_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hnz
  obtain ⟨_, hnw_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hnw
  unfold boxPlus
  rw [hs_eq, hnz_eq, hnw_eq, stripNeg_stripAdd P.nyquistFreq_pos]

/-- **Proposition 4.4(8)**: For `z ∈ Γ₀ \ ℝ`, `⊟_T z` exists and equals `conj z`.
In particular, if `z = ⊙ı ω` with `z ∉ ℝ`, then `⊟_T (⊙ı ω) = ⊙ı (-ω) = conj (⊙ı ω)`. -/
theorem boxNeg_gammaZero {z : ℂ} (hz : z ∈ P.gammaZero) (him : z.im ≠ 0) :
    P.boxNeg z = some (starRingEnd ℂ z) := by
  have hzBc : z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him hB.1
    · exact hB
  have hczBc : starRingEnd ℂ z ∈ P.branchCutCompl := by
    intro hB; unfold branchCut at hB; split_ifs at hB with hmax
    · exact him (by simpa using hB.1)
    · exact hB
  have hcz_reg : starRingEnd ℂ z ∈ regressivePlane P.T :=
    P.branchCutCompl_subset_regressivePlane hczBc
  have hcz_cyl : P.ergodicCylinder (starRingEnd ℂ z) = -P.ergodicCylinder z := by
    rw [P.ergodicCylinder_eq_of_mem_branchCutCompl hczBc, P.ergodicCylinderOff_conj hzBc,
      P.ergodicCylinder_eq_of_mem_branchCutCompl hzBc]
    have hre : (P.ergodicCylinderOff z).re = 0 := by
      rw [P.ergodicCylinderOff_re, ← P.ergodicGrowthRate_eq_off]
      exact hz.2
    apply Complex.ext
    · simp [hre]
    · simp
  rw [P.boxNeg_eq_inv_stripNeg, P.ergodicCylinderInv_eq_some_iff]
  refine ⟨hcz_reg, ?_⟩
  rw [hcz_cyl]
  have hmem : -P.ergodicCylinder z ∈ ergodicStrip P.nyquistFreq :=
    hcz_cyl ▸ P.ergodicCylinder_mem_strip hcz_reg
  exact (wrapStrip_eq_self P.nyquistFreq_pos hmem).symm

theorem boxNeg_ergodicPureIm {ω : ℝ} {z : ℂ} (hz : P.ergodicPureIm ω = some z) (him : z.im ≠ 0) :
    P.boxNeg z = P.ergodicPureIm (-ω) := by
  obtain ⟨hz0, _⟩ := P.ergodicPureIm_eq_some_iff.mp hz
  rw [P.boxNeg_gammaZero hz0 him, P.ergodicPureIm_neg hz him]

/-! ### Propositions 4.5 & 4.6: Time-scale exponentials under `⊟_T` and `⊖_{μ(t)}` -/

/-- Conjugate of a constant-coefficient time-scale exponential on `B^c`:
`conj (e_z(t, t₀)) = e_{conj z}(t, t₀)`. -/
theorem conj_deltaExp_of_mem_branchCutCompl {z : ℂ} (hz : z ∈ P.branchCutCompl)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ P.T) (ht : t ∈ P.T) :
    starRingEnd ℂ (P.T.deltaExp (fun _ ↦ z) t t₀) =
      P.T.deltaExp (fun _ ↦ starRingEnd ℂ z) t t₀ := by
  have hcyl : P.T.IsRdContinuous (fun τ ↦ cylinder (P.T.μ τ) z) :=
    P.T.isRdContinuous_cylinder (isRdContinuous_const P.T z)
  unfold deltaExp
  rw [← Complex.exp_conj]
  congr 1
  have hconj_int : ∀ a b : ℝ, a ∈ P.T → b ∈ P.T → a ≤ b →
      starRingEnd ℂ (P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) z) a b) =
        P.T.deltaIntegral (fun τ ↦ cylinder (P.T.μ τ) (starRingEnd ℂ z)) a b := by
    intro a b ha hb hab
    rw [P.T.deltaIntegral_of_le _ hab, P.T.deltaIntegral_of_le _ hab]
    change Complex.conjCLE.toContinuousLinearMap
      (∫ τ in Ico a b, cylinder (P.T.μ τ) z ∂P.T.deltaMeasure) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hcyl.integrableOn_Ico ha hb)]
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [P.T.ae_mem_deltaMeasure] with τ hτ _
    exact (cylinder_conj (P.one_add_mu_mul_mem_slitPlane hz hτ)).symm
  rcases le_total t₀ t with hle | hle
  · exact hconj_int t₀ t ht₀ ht hle
  · rw [P.T.deltaIntegral_symm _ t t₀, P.T.deltaIntegral_symm _ t t₀, map_neg,
      hconj_int t t₀ ht ht₀ hle]

/-- **Proposition 4.5**: For `z = ⊙ı ω ∈ Γ₀ ∩ B^c` (i.e. `z ∈ Γ₀ \ ℝ` or `z = 0`) with
`⊟_T z = nz`, `conj(e_z(t, t₀)) = e_{⊟_T z}(t, t₀)` for all `t, t₀ ∈ T`. -/
theorem conj_deltaExp_ergodicPureIm {z nz : ℂ} (hz : z ∈ P.gammaZero)
    (hBc : z ∈ P.branchCutCompl) (hnz : P.boxNeg z = some nz)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ P.T) (ht : t ∈ P.T) :
    starRingEnd ℂ (P.T.deltaExp (fun _ ↦ z) t t₀) = P.T.deltaExp (fun _ ↦ nz) t t₀ := by
  have hnz_eq : nz = starRingEnd ℂ z := by
    by_cases him : z.im ≠ 0
    · have h1 := P.boxNeg_gammaZero hz him
      rw [hnz] at h1
      exact Option.some.inj h1
    · push Not at him
      have hz0 : z = 0 := by
        have hzR : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
        have h0Bc : ((0 : ℝ) : ℂ) ∈ P.branchCutCompl := by
          intro hB; unfold branchCut at hB; split_ifs at hB with hmax
          · have hle : (0 : ℝ) ≤ -(P.muMax)⁻¹ := by simpa using hB.2
            linarith [inv_pos.mpr hmax]
          · exact hB
        have hre0 : P.ergodicGrowthRateOff (z.re : ℂ) = P.ergodicGrowthRateOff ((0 : ℝ) : ℂ) := by
          rw [hzR, ← P.ergodicGrowthRate_eq_off, hz.2, Complex.ofReal_zero,
            ← P.ergodicCylinderOff_re, P.ergodicCylinderOff_zero, Complex.zero_re]
        have hx0 : z.re = 0 :=
          P.strictMonoOn_ergodicGrowthRateOff_real.injOn (hzR.symm ▸ hBc) h0Bc hre0
        exact Complex.ext hx0 him
      subst hz0
      have h1 : P.boxNeg 0 = some 0 := P.boxSub_self 0
      rw [hnz] at h1
      simpa using Option.some.inj h1
  rw [hnz_eq]
  exact P.conj_deltaExp_of_mem_branchCutCompl hBc ht₀ ht

/-- **Proposition 4.6**: For `z = ⊙ı ω ∈ Γ₀ ∩ B^c` with `⊟_T z = nz` and all `t, t₀ ∈ T`,
`e_{⊖_{μ(t)} z}(t, t₀) = e_{⊟_T z}(t, t₀) / ‖e_z(t, t₀)‖²`. -/
theorem deltaExp_circleMinus_ergodicPureIm {z nz : ℂ} (hz : z ∈ P.gammaZero)
    (hBc : z ∈ P.branchCutCompl) (hnz : P.boxNeg z = some nz)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ P.T) (ht : t ∈ P.T) :
    P.T.deltaExp (P.T.circleMinus (fun _ ↦ z)) t t₀ =
      P.T.deltaExp (fun _ ↦ nz) t t₀ /
        (((‖P.T.deltaExp (fun _ ↦ z) t t₀‖ : ℝ) ^ 2 : ℝ) : ℂ) := by
  have hreg : P.T.IsRegressive (fun _ ↦ z) :=
    ⟨isRdContinuous_const P.T z, fun s hs ↦ by simpa [Complex.real_smul] using hz.1 s hs.1⟩
  rw [P.T.deltaExp_circleMinus hreg ht ht₀, ← P.conj_deltaExp_ergodicPureIm hz hBc hnz ht₀ ht]
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.ofReal_inv, mul_comm]

/-! ### Definition 4.7 & Proposition 4.8: Ergodic Real/Imaginary Parts & Decomposition -/

/-- **Definition 4.7**: The ergodic real part `Re_T(z) := ξ̄⁻¹(Re(ξ̄(z)))`, which exists uniquely
on the real ray `ℝ ∩ B^c` for EVERY `z ∈ ℂ` by surjectivity of `ξ̄` from `ℝ ∩ B^c` onto `ℝ`. -/
noncomputable def ergodicRe (z : ℂ) : ℝ :=
  (P.ergodicCylinder_real_surj (P.ergodicGrowthRate z)).choose

/-- **Definition 4.7**: The ergodic imaginary part `Im_T(z) := Im(ξ̄(z))`. -/
noncomputable def ergodicIm (z : ℂ) : ℝ :=
  P.ergodicFreq z

theorem ergodicRe_mem_branchCutCompl (z : ℂ) : (P.ergodicRe z : ℂ) ∈ P.branchCutCompl :=
  (P.ergodicCylinder_real_surj (P.ergodicGrowthRate z)).choose_spec.1

theorem ergodicCylinder_ergodicRe (z : ℂ) :
    P.ergodicCylinder (P.ergodicRe z : ℂ) = (P.ergodicGrowthRate z : ℂ) :=
  (P.ergodicCylinder_real_surj (P.ergodicGrowthRate z)).choose_spec.2

theorem ergodicCylinderInv_ergodicGrowthRate (z : ℂ) :
    P.ergodicCylinderInv (P.ergodicGrowthRate z : ℂ) = some (P.ergodicRe z : ℂ) :=
  P.ergodicCylinderInv_eq_some_iff.mpr
    ⟨P.branchCutCompl_subset_regressivePlane (P.ergodicRe_mem_branchCutCompl z),
      P.ergodicCylinder_ergodicRe z⟩

/-- **Proposition 4.8 (Rectangular Ergodic Decomposition)**: For every `z ∈ ℂ_{μ(T)}`, whenever
`⊙ı Im_T(z) = w` exists, `z = Re_T(z) ⊞_T ⊙ı Im_T(z)`. -/
theorem ergodic_decomp {z w : ℂ} (hz : z ∈ regressivePlane P.T)
    (hw : P.ergodicPureIm (P.ergodicIm z) = some w) :
    P.boxPlus (P.ergodicRe z : ℂ) w = some z := by
  obtain ⟨_, hw_eq⟩ := P.ergodicCylinderInv_eq_some_iff.mp hw
  unfold boxPlus stripAdd
  rw [P.ergodicCylinder_ergodicRe z, hw_eq]
  have hsum : (P.ergodicGrowthRate z : ℂ) + Complex.I * (P.ergodicIm z : ℂ) =
      P.ergodicCylinder z := by
    apply Complex.ext
    · simp [ergodicGrowthRate]
    · simp [ergodicIm, ergodicFreq]
  rw [hsum, wrapStrip_eq_self P.nyquistFreq_pos (P.ergodicCylinder_mem_strip hz),
    P.ergodicCylinderInv_ergodicCylinder hz]

end PeriodicTimeScale

end ErgodicPlane
