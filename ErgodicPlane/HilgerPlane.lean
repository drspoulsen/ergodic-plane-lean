/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TimeScales.Exponential

/-!
# Hilger's Complex Plane and Local Cylinder Transformation

This file formalizes Section 1 of John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale*
(Electronic Journal of Differential Equations, Vol. 2026, No. 04, pp. 1–20).

## Main definitions

* `ErgodicPlane.hilgerPlane h` (`ℂ_h`): the Hilger complex plane `{z : ℂ | 1 + h * z ≠ 0}`.
* `ErgodicPlane.cylinderStrip h` (`ℂ^{Ω(h)}`): the cylinder strip
  `{z : ℂ | -π/h < z.im ≤ π/h}` for `h > 0` (and `Set.univ` for `h = 0`).
* `ErgodicPlane.cylinderInv h` (`ξ_h⁻¹`): the inverse cylinder transformation
  `(exp(h * z) - 1) / h` for `h ≠ 0` and `z` for `h = 0` (eq. (1.2)).
* `ErgodicPlane.hilgerAdd h`, `ErgodicPlane.hilgerNeg h`: pointwise circle-plus `⊕_h` and
  circle-minus `⊖_h` on `ℂ_h`.
* `ErgodicPlane.hilgerRe h`, `ErgodicPlane.hilgerIm h`, `ErgodicPlane.hilgerPureIm h`:
  the Hilger real part `Re_h`, Hilger imaginary part `Im_h`, and Hilger pure imaginary
  part `ι̊ Im_h`.
* `ErgodicPlane.hilgerDisk h` (`ℋ_h`), `ErgodicPlane.hilgerCircle h` (`𝕀_h`).
* `ErgodicPlane.localGrowthRate h` (`γ_h`), `ErgodicPlane.localFreq h` (`ω_h`) (Remark 1.3).

## Main results

* `ErgodicPlane.cylinderEquiv`: bijection `ξ_h : ℂ_h ≃ ℂ^{Ω(h)}` for `h ≥ 0`.
* `ErgodicPlane.cylinder_hilgerAdd_eq_add_int_mul`: `ξ_h(z ⊕_h w) ≡ ξ_h(z) + ξ_h(w) (mod 2πi/h)`.
* `ErgodicPlane.hilgerRe_eq_lim`, `ErgodicPlane.hilgerIm_eq_lim`,
  `ErgodicPlane.hilgerPureIm_eq_lim` (**Proposition 1.2**): right-hand limit formulas as `τ ↘ h`.
* `ErgodicPlane.hilger_decomp`: `z = Re_h(z) ⊕_h ι̊ Im_h(z)` for every `z ∈ ℂ_h`.
* `ErgodicPlane.mem_hilgerDisk_iff`, `ErgodicPlane.mem_hilgerCircle_iff`: preimage
  characterizations under `ξ_h`.
-/

@[expose] public section

open Set Filter Topology Real Complex TimeScale

namespace ErgodicPlane

/-! ### Hilger complex plane, cylinder strip, and inverse cylinder transformation -/

/-- The Hilger complex plane `ℂ_h = {z ∈ ℂ | 1 + h * z ≠ 0}` (equals `ℂ` when `h = 0`, and
`ℂ \ {-1/h}` when `h > 0`). -/
def hilgerPlane (h : ℝ) : Set ℂ :=
  {z : ℂ | 1 + (h : ℂ) * z ≠ 0}

/-- The cylinder strip `ℂ^{Ω(h)}`: `{z ∈ ℂ | -π/h < Im(z) ≤ π/h}` when `h > 0`, and all of `ℂ`
when `h ≤ 0`. -/
noncomputable def cylinderStrip (h : ℝ) : Set ℂ :=
  if 0 < h then {z : ℂ | -(Real.pi / h) < z.im ∧ z.im ≤ Real.pi / h} else Set.univ

/-- The inverse cylinder transformation `ξ_h⁻¹` (eq. (1.2)):
`ξ_h⁻¹(z) = (exp(h * z) - 1) / h` for `h ≠ 0`, and `ξ_0⁻¹(z) = z`. -/
noncomputable def cylinderInv (h : ℝ) (z : ℂ) : ℂ :=
  if h = 0 then z else (Complex.exp ((h : ℂ) * z) - 1) / (h : ℂ)

@[simp]
theorem hilgerPlane_zero : hilgerPlane 0 = Set.univ := by
  ext z
  simp [hilgerPlane]

@[simp]
theorem cylinderStrip_zero : cylinderStrip 0 = Set.univ := by
  simp [cylinderStrip]

@[simp]
theorem cylinderInv_zero (z : ℂ) : cylinderInv 0 z = z := by
  simp [cylinderInv]

theorem cylinderInv_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    cylinderInv h z = (Complex.exp ((h : ℂ) * z) - 1) / (h : ℂ) := by
  simp [cylinderInv, hh]

/-- `1 + h * ξ_h⁻¹(w) = exp(h * w)` for all `h : ℝ` and `w : ℂ`. -/
theorem one_add_mul_cylinderInv (h : ℝ) (w : ℂ) :
    1 + (h : ℂ) * cylinderInv h w = Complex.exp ((h : ℂ) * w) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [cylinderInv_of_ne_zero hh]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [mul_div_cancel₀ _ hhC, add_sub_cancel]

/-- `ξ_h⁻¹` always lands in the Hilger complex plane `ℂ_h`. -/
theorem cylinderInv_mem_hilgerPlane (h : ℝ) (w : ℂ) : cylinderInv h w ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * cylinderInv h w ≠ 0
  rw [one_add_mul_cylinderInv]
  exact Complex.exp_ne_zero _

/-- For `h ≥ 0`, `ξ_h` maps `ℂ_h` into the cylinder strip `ℂ^{Ω(h)}`. -/
theorem cylinder_mem_cylinderStrip {h : ℝ} (z : ℂ) :
    cylinder h z ∈ cylinderStrip h := by
  unfold cylinderStrip
  split_ifs with hh
  · rw [cylinder_of_ne_zero hh.ne']
    simp only [mem_ofPred_eq]
    have him : (Complex.log (1 + (h : ℂ) * z) / (h : ℂ)).im =
        (1 + (h : ℂ) * z).arg / h := by
      rw [Complex.div_ofReal_im, Complex.log_im]
    rw [him]
    exact ⟨by simpa only [neg_div] using div_lt_div_of_pos_right (Complex.neg_pi_lt_arg _) hh,
      div_le_div_of_nonneg_right (Complex.arg_le_pi _) hh.le⟩
  · trivial

/-- Left inverse: `ξ_h⁻¹(ξ_h(z)) = z` for all `z ∈ ℂ_h`. -/
theorem cylinderInv_cylinder {h : ℝ} {z : ℂ} (hz : z ∈ hilgerPlane h) :
    cylinderInv h (cylinder h z) = z := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [cylinderInv_of_ne_zero hh, TimeScale.exp_mul_cylinder hz, add_sub_cancel_left]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    exact mul_div_cancel_left₀ z hhC

/-- Right inverse: `ξ_h(ξ_h⁻¹(w)) = w` for all `h ≥ 0` and `w ∈ ℂ^{Ω(h)}`. -/
theorem cylinder_cylinderInv {h : ℝ} (hh : 0 ≤ h) {w : ℂ} (hw : w ∈ cylinderStrip h) :
    cylinder h (cylinderInv h w) = w := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp
  · rw [cylinder_of_ne_zero hpos.ne', one_add_mul_cylinderInv]
    unfold cylinderStrip at hw
    simp only [hpos, ↓reduceIte, mem_ofPred_eq] at hw
    have him1 : -Real.pi < ((h : ℂ) * w).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h1 := (mul_lt_mul_iff_right₀ hpos).mpr hw.1
      rwa [mul_neg, mul_div_cancel₀ _ hpos.ne'] at h1
    have him2 : ((h : ℂ) * w).im ≤ Real.pi := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h2 := (mul_le_mul_iff_right₀ hpos).mpr hw.2
      rwa [mul_div_cancel₀ _ hpos.ne'] at h2
    rw [Complex.log_exp him1 him2]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    exact mul_div_cancel_left₀ w hhC

/-- The bijection `ξ_h : ℂ_h ≃ ℂ^{Ω(h)}` for `h ≥ 0` (Definition 1.1). -/
noncomputable def cylinderEquiv (h : ℝ) (hh : 0 ≤ h) :
    hilgerPlane h ≃ cylinderStrip h where
  toFun z := ⟨cylinder h z.1, cylinder_mem_cylinderStrip z.1⟩
  invFun w := ⟨cylinderInv h w.1, cylinderInv_mem_hilgerPlane h w.1⟩
  left_inv z := Subtype.ext (cylinderInv_cylinder z.2)
  right_inv w := Subtype.ext (cylinder_cylinderInv hh w.2)

/-! ### Pointwise circle-plus `⊕_h` and circle-minus `⊖_h` -/

/-- Pointwise circle-plus operation `a ⊕_h b = a + b + h * a * b`. -/
def hilgerAdd (h : ℝ) (a b : ℂ) : ℂ :=
  a + b + (h : ℂ) * a * b

/-- Pointwise circle-minus inverse `⊖_h a = -a / (1 + h * a)`. -/
noncomputable def hilgerNeg (h : ℝ) (a : ℂ) : ℂ :=
  -a / (1 + (h : ℂ) * a)

theorem one_add_mul_hilgerAdd (h : ℝ) (a b : ℂ) :
    1 + (h : ℂ) * hilgerAdd h a b = (1 + (h : ℂ) * a) * (1 + (h : ℂ) * b) := by
  unfold hilgerAdd
  ring

theorem hilgerAdd_mem_hilgerPlane {h : ℝ} {a b : ℂ}
    (ha : a ∈ hilgerPlane h) (hb : b ∈ hilgerPlane h) :
    hilgerAdd h a b ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * hilgerAdd h a b ≠ 0
  rw [one_add_mul_hilgerAdd]
  exact mul_ne_zero ha hb

/-- **Equation (1.3)** (Bohner & Peterson, Theorem 2.24):
`ξ_h⁻¹(ξ_h(z) + ξ_h(w)) = z ⊕_h w` for all `z, w ∈ ℂ_h`, and
`ξ_h(z ⊕_h w)` agrees with `ξ_h(z) + ξ_h(w)` modulo `2πi / h`. -/
theorem cylinderInv_add_cylinder {h : ℝ} {z w : ℂ}
    (hz : z ∈ hilgerPlane h) (hw : w ∈ hilgerPlane h) :
    cylinderInv h (cylinder h z + cylinder h w) = hilgerAdd h z w := by
  by_cases hh : h = 0
  · simp [hh, hilgerAdd]
  · rw [cylinderInv_of_ne_zero hh, mul_add, Complex.exp_add,
      TimeScale.exp_mul_cylinder hz, TimeScale.exp_mul_cylinder hw]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    unfold hilgerAdd
    field_simp [hhC]
    ring

theorem cylinder_hilgerAdd_mod {h : ℝ} (hh : 0 < h) {z w : ℂ}
    (hz : z ∈ hilgerPlane h) (hw : w ∈ hilgerPlane h) :
    ∃ k : ℤ, cylinder h (hilgerAdd h z w) =
      cylinder h z + cylinder h w + (k : ℂ) * (2 * Real.pi * Complex.I / (h : ℂ)) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hexp : Complex.exp ((h : ℂ) * cylinder h (hilgerAdd h z w)) =
      Complex.exp ((h : ℂ) * (cylinder h z + cylinder h w)) := by
    rw [TimeScale.exp_mul_cylinder (hilgerAdd_mem_hilgerPlane hz hw), one_add_mul_hilgerAdd,
      mul_add (h : ℂ), Complex.exp_add, TimeScale.exp_mul_cylinder hz,
      TimeScale.exp_mul_cylinder hw]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨k, ?_⟩
  have hdiv := congrArg (· / (h : ℂ)) hk
  simp only [mul_div_cancel_left₀ _ hhC] at hdiv
  rw [hdiv, add_div, mul_div_cancel_left₀ _ hhC, mul_div_assoc]

/-! ### Hilger real/imaginary parts, Hilger disk, and Proposition 1.2 -/

/-- Local exponential growth rate (Lyapunov exponent) `γ_h(z) = Re(ξ_h(z))` (Remark 1.3). -/
noncomputable def localGrowthRate (h : ℝ) (z : ℂ) : ℝ :=
  (cylinder h z).re

/-- Local frequency `ω_h(z) = Im(ξ_h(z))` (Remark 1.3). -/
noncomputable def localFreq (h : ℝ) (z : ℂ) : ℝ :=
  (cylinder h z).im

/-- The Hilger real part `Re_h(z) = ξ_h⁻¹(Re(ξ_h(z)))` (Definition 1.1). -/
noncomputable def hilgerRe (h : ℝ) (z : ℂ) : ℝ :=
  (cylinderInv h (localGrowthRate h z : ℂ)).re

/-- The Hilger imaginary part `Im_h(z) = Im(ξ_h(z))` (Definition 1.1). -/
noncomputable def hilgerIm (h : ℝ) (z : ℂ) : ℝ :=
  localFreq h z

/-- The Hilger pure imaginary part `ι̊ Im_h(z) = ξ_h⁻¹(i Im(ξ_h(z)))` (Definition 1.1). -/
noncomputable def hilgerPureIm (h : ℝ) (z : ℂ) : ℂ :=
  cylinderInv h (Complex.I * (hilgerIm h z : ℂ))

/-- The Hilger disk `ℋ_h = {z ∈ ℂ_h | Re_h(z) < 0}`. -/
def hilgerDisk (h : ℝ) : Set ℂ :=
  {z ∈ hilgerPlane h | hilgerRe h z < 0}

/-- The Hilger circle `𝕀_h = {z ∈ ℂ_h | Re_h(z) = 0}`. -/
def hilgerCircle (h : ℝ) : Set ℂ :=
  {z ∈ hilgerPlane h | hilgerRe h z = 0}

theorem localGrowthRate_zero (z : ℂ) : localGrowthRate 0 z = z.re := by
  simp [localGrowthRate]

theorem localFreq_zero (z : ℂ) : localFreq 0 z = z.im := by
  simp [localFreq]

/-- Explicit formula (1.5): for `h > 0`, `γ_h(z) = log ‖1 + h * z‖ / h`. -/
theorem localGrowthRate_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    localGrowthRate h z = Real.log ‖1 + (h : ℂ) * z‖ / h := by
  unfold localGrowthRate
  rw [cylinder_of_ne_zero hh, Complex.div_ofReal_re, Complex.log_re]

/-- Explicit formula (1.4): for `h ≠ 0`, `ω_h(z) = Arg(1 + h * z) / h`. -/
theorem localFreq_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    localFreq h z = (1 + (h : ℂ) * z).arg / h := by
  unfold localFreq
  rw [cylinder_of_ne_zero hh, Complex.div_ofReal_im, Complex.log_im]

/-- Explicit formula for `Re_h(z)`: equals `z.re` when `h = 0` and `(‖1 + h * z‖ - 1) / h`
when `h ≠ 0` and `z ∈ ℂ_h`. -/
theorem hilgerRe_eq_zero (z : ℂ) : hilgerRe 0 z = z.re := by
  simp [hilgerRe, localGrowthRate]

theorem hilgerRe_of_ne_zero {h : ℝ} (hh : h ≠ 0) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    hilgerRe h z = (‖1 + (h : ℂ) * z‖ - 1) / h := by
  unfold hilgerRe
  rw [localGrowthRate_of_ne_zero hh, cylinderInv_of_ne_zero hh]
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hmul : (h : ℂ) * ((Real.log ‖1 + (h : ℂ) * z‖ / h : ℝ) : ℂ) =
      (Real.log ‖1 + (h : ℂ) * z‖ : ℂ) := by
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hhC]
  rw [hmul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

theorem ofReal_hilgerRe (h : ℝ) (z : ℂ) :
    (hilgerRe h z : ℂ) = cylinderInv h (localGrowthRate h z : ℂ) := by
  unfold hilgerRe
  by_cases hh : h = 0
  · simp [hh]
  · rw [cylinderInv_of_ne_zero hh, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

theorem hilgerRe_mem_hilgerPlane (h : ℝ) (z : ℂ) : (hilgerRe h z : ℂ) ∈ hilgerPlane h := by
  rw [ofReal_hilgerRe]
  exact cylinderInv_mem_hilgerPlane h _

theorem hilgerPureIm_mem_hilgerPlane (h : ℝ) (z : ℂ) : hilgerPureIm h z ∈ hilgerPlane h :=
  cylinderInv_mem_hilgerPlane h _

/-- **Hilger Decomposition** (§1, p. 2): For every `h ≥ 0` and `z ∈ ℂ_h`,
`z = Re_h(z) ⊕_h ι̊ Im_h(z)`. -/
theorem hilger_decomp {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    z = hilgerAdd h (hilgerRe h z : ℂ) (hilgerPureIm h z) := by
  rw [ofReal_hilgerRe, hilgerPureIm]
  have h1 : (localGrowthRate h z : ℂ) ∈ cylinderStrip h := by
    unfold cylinderStrip
    split_ifs with hpos
    · simp only [mem_ofPred_eq, Complex.ofReal_im]
      exact ⟨neg_lt_zero.mpr (div_pos Real.pi_pos hpos), (div_pos Real.pi_pos hpos).le⟩
    · trivial
  have h2 : Complex.I * (hilgerIm h z : ℂ) ∈ cylinderStrip h := by
    have hmem := cylinder_mem_cylinderStrip (h := h) z
    unfold cylinderStrip at hmem ⊢
    split_ifs with hpos
    · simp only [hpos, ↓reduceIte, mem_ofPred_eq, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add] at hmem ⊢
      exact hmem
    · trivial
  rw [← cylinderInv_add_cylinder (cylinderInv_mem_hilgerPlane h _)
      (cylinderInv_mem_hilgerPlane h _),
    cylinder_cylinderInv hh h1, cylinder_cylinderInv hh h2]
  have hsum : (localGrowthRate h z : ℂ) + Complex.I * (hilgerIm h z : ℂ) = cylinder h z := by
    apply Complex.ext <;> simp [localGrowthRate, hilgerIm, localFreq]
  rw [hsum, cylinderInv_cylinder hz]

/-- Characterization of the Hilger disk `ℋ_h` as the preimage of the open left half-plane under
`ξ_h` (§1, p. 2). -/
theorem mem_hilgerDisk_iff {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    z ∈ hilgerDisk h ↔ localGrowthRate h z < 0 := by
  simp only [hilgerDisk, mem_ofPred_eq, hz, true_and]
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerRe_eq_zero, localGrowthRate_zero]
  · rw [hilgerRe_of_ne_zero hpos.ne' hz, localGrowthRate_of_ne_zero hpos.ne',
      div_lt_iff₀ hpos, zero_mul, div_lt_iff₀ hpos, zero_mul, sub_lt_zero,
      Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz), Real.exp_zero]

/-- Characterization of the Hilger circle `𝕀_h` as the preimage of the imaginary axis under
`ξ_h` (§1, p. 2). -/
theorem mem_hilgerCircle_iff {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    z ∈ hilgerCircle h ↔ localGrowthRate h z = 0 := by
  simp only [hilgerCircle, mem_ofPred_eq, hz, true_and]
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerRe_eq_zero, localGrowthRate_zero]
  · rw [hilgerRe_of_ne_zero hpos.ne' hz, localGrowthRate_of_ne_zero hpos.ne',
      div_eq_zero_iff, div_eq_zero_iff, or_iff_left hpos.ne', or_iff_left hpos.ne',
      sub_eq_zero, Real.log_eq_zero]
    have hpos_norm : 0 < ‖1 + (h : ℂ) * z‖ := norm_pos_iff.mpr hz
    constructor
    · intro h1; exact Or.inr (Or.inl h1)
    · rintro (h0 | h1 | hm1)
      · exact absurd h0 hpos_norm.ne'
      · exact h1
      · linarith

/-! ### Proposition 1.2: Right-hand limit characterizations -/

/-- Auxiliary right-hand limit at `0`: `(‖1 + τ * z‖ - 1) / τ → z.re` as `τ ↘ 0`. -/
private theorem tendsto_norm_one_add_sub_one_div_zero (z : ℂ) :
    Tendsto (fun τ : ℝ ↦ (‖1 + (τ : ℂ) * z‖ - 1) / τ) (𝓝[>] 0) (𝓝 z.re) := by
  have hsq : ∀ τ : ℝ, ‖1 + (τ : ℂ) * z‖ ^ 2 - 1 = τ * (2 * z.re + ‖z‖ ^ 2 * τ) := by
    intro τ
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    ring
  have hlim : Tendsto (fun τ : ℝ ↦ (2 * z.re + ‖z‖ ^ 2 * τ) / (‖1 + (τ : ℂ) * z‖ + 1))
      (𝓝[>] 0) (𝓝 z.re) := by
    have hcont_num : ContinuousAt (fun τ : ℝ ↦ 2 * z.re + ‖z‖ ^ 2 * τ) 0 := by fun_prop
    have hcont_den : ContinuousAt (fun τ : ℝ ↦ ‖1 + (τ : ℂ) * z‖ + 1) 0 := by fun_prop
    have hdiv := hcont_num.div hcont_den (by norm_num : ‖1 + ((0 : ℝ) : ℂ) * z‖ + 1 ≠ 0)
    have hval : (2 * z.re + ‖z‖ ^ 2 * 0) / (‖1 + ((0 : ℝ) : ℂ) * z‖ + 1) = z.re := by
      norm_num
    have htend : Tendsto (fun τ : ℝ ↦ (2 * z.re + ‖z‖ ^ 2 * τ) / (‖1 + (τ : ℂ) * z‖ + 1))
        (𝓝 0) (𝓝 ((2 * z.re + ‖z‖ ^ 2 * 0) / (‖1 + ((0 : ℝ) : ℂ) * z‖ + 1))) := hdiv.tendsto
    rw [hval] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hden : ‖1 + (τ : ℂ) * z‖ + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hτ.ne']
  have hdiff : (‖1 + (τ : ℂ) * z‖ - 1) * (‖1 + (τ : ℂ) * z‖ + 1) = ‖1 + (τ : ℂ) * z‖ ^ 2 - 1 := by
    ring
  rw [hdiff, hsq τ]
  ring

/-- **Proposition 1.2(i)**: For any `h ≥ 0` and `z ∈ ℂ_h`,
`Re_h(z) = lim_{τ ↘ h} (|1 + τ * z| - 1) / τ`. -/
theorem tendsto_hilgerRe {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    Tendsto (fun τ : ℝ ↦ (‖1 + (τ : ℂ) * z‖ - 1) / τ) (𝓝[>] h) (𝓝 (hilgerRe h z)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerRe_eq_zero]
    exact tendsto_norm_one_add_sub_one_div_zero z
  · rw [hilgerRe_of_ne_zero hpos.ne' hz]
    have hcont : ContinuousAt (fun τ : ℝ ↦ (‖1 + (τ : ℂ) * z‖ - 1) / τ) h :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.sub
        continuous_const).continuousAt.div continuousAt_id hpos.ne'
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Auxiliary right-hand limit at `0`: `Arg(1 + τ * z) / τ → z.im` as `τ ↘ 0`. -/
private theorem tendsto_arg_one_add_div_zero (z : ℂ) :
    Tendsto (fun τ : ℝ ↦ (1 + (τ : ℂ) * z).arg / τ) (𝓝[>] 0) (𝓝 z.im) := by
  -- Use `Im(cylinder τ z) = Arg(1 + τ z) / τ` for `τ > 0` and `tendsto_cylinder`!
  have hcyl : Tendsto (fun τ : ℝ ↦ cylinder τ z) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    tendsto_cylinder (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  have him : Tendsto (fun τ : ℝ ↦ (cylinder τ z).im) (𝓝[>] (0 : ℝ)) (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp hcyl
  refine him.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [cylinder_of_ne_zero hτ.ne', Complex.div_ofReal_im, Complex.log_im]

/-- **Proposition 1.2(ii)**: For any `h ≥ 0` and `z ∈ ℂ_h`,
`Im_h(z) = lim_{τ ↘ h} Arg(1 + τ * z) / τ`. -/
theorem tendsto_hilgerIm {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    Tendsto (fun τ : ℝ ↦ (1 + (τ : ℂ) * z).arg / τ) (𝓝[>] h) (𝓝 (hilgerIm h z)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerIm, localFreq_zero]
    exact tendsto_arg_one_add_div_zero z
  · rw [hilgerIm, localFreq_of_ne_zero hpos.ne']
    by_cases hslit : 1 + (h : ℂ) * z ∈ Complex.slitPlane
    · have hcont_lin : Continuous (fun τ : ℝ ↦ (1 : ℂ) + (τ : ℂ) * z) := by fun_prop
      have hcont_arg : ContinuousAt (fun τ : ℝ ↦ (1 + (τ : ℂ) * z).arg) h :=
        ContinuousAt.comp (g := Complex.arg) (f := fun τ : ℝ ↦ (1 : ℂ) + (τ : ℂ) * z)
          (Complex.continuousAt_arg hslit) hcont_lin.continuousAt
      exact (hcont_arg.div continuousAt_id hpos.ne').tendsto.mono_left nhdsWithin_le_nhds
    · -- `1 + h * z` lies on the negative real axis `(-∞, 0)`. Since `h > 0`, `z` is real and
      -- `1 + τ * z < 0` for all `τ` near `h`, so `Arg(1 + τ * z) = π` eventually!
      rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      have hre_le : (1 + (h : ℂ) * z).re ≤ 0 := hslit.1
      have him_eq : (1 + (h : ℂ) * z).im = 0 := hslit.2
      have hz_im : z.im = 0 := by
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_add] at him_eq
        exact (mul_eq_zero.mp him_eq).resolve_left hpos.ne'
      have hre_lt : (1 + (h : ℂ) * z).re < 0 := by
        refine lt_of_le_of_ne hre_le fun h0 ↦ hz ?_
        exact Complex.ext h0 him_eq
      have hlt_h : 1 + h * z.re < 0 := by simpa [hz_im] using hre_lt
      have harg_h : (1 + (h : ℂ) * z).arg = Real.pi := by
        have hneg : 1 + (h : ℂ) * z = (((1 + h * z.re : ℝ)) : ℂ) := by
          apply Complex.ext <;> simp [hz_im]
        rw [hneg, Complex.arg_ofReal_of_neg hlt_h]
      rw [harg_h]
      have hev : ∀ᶠ τ : ℝ in 𝓝[>] h, (1 + (τ : ℂ) * z).arg / τ = Real.pi / τ := by
        have hcont_re : ContinuousAt (fun τ : ℝ ↦ 1 + τ * z.re) h :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        filter_upwards [nhdsWithin_le_nhds (hcont_re.eventually (Iio_mem_nhds hlt_h))] with τ hτ
        have hneg : 1 + (τ : ℂ) * z = (((1 + τ * z.re : ℝ)) : ℂ) := by
          apply Complex.ext <;> simp [hz_im]
        rw [hneg, Complex.arg_ofReal_of_neg hτ]
      have hlim : Tendsto (fun τ : ℝ ↦ Real.pi / τ) (𝓝[>] h) (𝓝 (Real.pi / h)) :=
        (continuousAt_const.div continuousAt_id hpos.ne').tendsto.mono_left nhdsWithin_le_nhds
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Proposition 1.2(iii)**: For any `h ≥ 0` and `z ∈ ℂ_h`,
`ι̊ Im_h(z) = lim_{τ ↘ h} (exp(i * Im_h(z) * τ) - 1) / τ`. -/
theorem tendsto_hilgerPureIm {h : ℝ} (hh : 0 ≤ h) (z : ℂ) :
    Tendsto (fun τ : ℝ ↦ (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) / (τ : ℂ))
      (𝓝[>] h) (𝓝 (hilgerPureIm h z)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerPureIm, cylinderInv_zero]
    have hderiv : HasDerivAt
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (hilgerIm 0 z : ℂ) * (τ : ℂ)))
        (Complex.I * (hilgerIm 0 z : ℂ)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (hilgerIm 0 z : ℂ) * (τ : ℂ))
          (Complex.I * (hilgerIm 0 z : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          (Complex.I * (hilgerIm 0 z : ℂ))
      simpa using h1.cexp
    have hsl := hderiv.tendsto_slope_zero_right
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  · rw [hilgerPureIm, cylinderInv_of_ne_zero hpos.ne']
    have hcont : ContinuousAt
        (fun τ : ℝ ↦ (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) / (τ : ℂ)) h := by
      have hnum : ContinuousAt
          (fun τ : ℝ ↦ Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) h :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt.sub continuousAt_const
      exact hnum.div Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hcomm : (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (h : ℂ)) - 1) / (h : ℂ) =
        (Complex.exp ((h : ℂ) * (Complex.I * (hilgerIm h z : ℂ))) - 1) / (h : ℂ) := by
      rw [mul_comm (h : ℂ)]
    rw [← hcomm]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end ErgodicPlane
