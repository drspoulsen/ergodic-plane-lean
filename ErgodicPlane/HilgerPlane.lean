/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.HilgerPlane

/-!
# Hilger Disk, Hilger Circle, and Right-Hand Limits (Section 1)

This file supplements `TimeScales.HilgerPlane` (which provides `hilgerPlane`,
`hilgerCylinderStrip`, `hilgerCylinderInv`, `hilgerCylinderEquiv`, `hilgerAdd`, `hilgerNeg`,
`hilgerGrowthRate`, `hilgerFrequency`, `hilgerRe`, `hilgerIm`, `hilgerPureIm`, `hilger_decomp`,
`cylinder_hilgerAdd_mod`, and the `h → 0⁺` limits) with the remaining Section 1 results from
John M. Davis, Billy J. Jackson, and Dylan Poulsen,
*Ergodic Complex Plane and Cylinder Transformation on a Periodic Time Scale*
(Electronic Journal of Differential Equations, Vol. 2026, No. 04, pp. 1–20):

## Main definitions

* `ErgodicPlane.hilgerDisk h` (`ℋ_h`): `{z ∈ ℂ_h | Re_h(z) < 0}`.

## Main results

* `ErgodicPlane.mem_hilgerDisk_iff`, `ErgodicPlane.mem_hilgerImaginaryCircle_iff_growthRate_zero`:
  preimage characterizations of `ℋ_h` and `𝕀_h` under `ξ_h`.
* `ErgodicPlane.tendsto_hilgerRe`, `ErgodicPlane.tendsto_hilgerIm`,
  `ErgodicPlane.tendsto_hilgerPureIm` (**Proposition 1.2**): right-hand limit formulas as `τ ↘ h`
  for every `h ≥ 0` (delegating `h = 0` directly to `TimeScale.tendsto_hilger*_zero`).
-/

@[expose] public section

open Set Filter Topology Real Complex TimeScale

namespace ErgodicPlane

/-! ### Hilger disk and preimage characterizations under `ξ_h` -/

/-- The Hilger disk `ℋ_h = {z ∈ ℂ_h | Re_h(z) < 0}`. -/
def hilgerDisk (h : ℝ) : Set ℂ :=
  {z ∈ hilgerPlane h | hilgerRe h z < 0}

/-- Characterization of the Hilger disk `ℋ_h` as the preimage of the open left half-plane under
`ξ_h` (§1, p. 2). -/
theorem mem_hilgerDisk_iff {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    z ∈ hilgerDisk h ↔ hilgerGrowthRate h z < 0 := by
  simp only [hilgerDisk, mem_ofPred_eq, hz, true_and]
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerRe_zero, hilgerGrowthRate_zero]
  · rw [hilgerRe_of_ne_zero hpos.ne', hilgerGrowthRate_of_ne_zero hpos.ne',
      show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring,
      div_lt_iff₀ hpos, zero_mul, div_lt_iff₀ hpos, zero_mul, sub_lt_zero,
      Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz), Real.exp_zero]

/-- Characterization of the Hilger imaginary circle `𝕀_h` as the preimage of the imaginary axis
under `ξ_h` (§1, p. 2). -/
theorem mem_hilgerImaginaryCircle_iff_growthRate_zero {h : ℝ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    z ∈ hilgerImaginaryCircle h ↔ hilgerGrowthRate h z = 0 := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp [hilgerImaginaryCircle_zero, hilgerGrowthRate_zero]
  · rw [hilgerGrowthRate_of_ne_zero hpos.ne', div_eq_zero_iff, or_iff_left hpos.ne',
      Real.log_eq_zero]
    have hpos_norm : 0 < ‖1 + (h : ℂ) * z‖ := norm_pos_iff.mpr hz
    have hnorm_iff : ‖1 + (h : ℂ) * z‖ = 1 ↔ ‖z + 1 / (h : ℂ)‖ = 1 / h := by
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hfactor : 1 + (h : ℂ) * z = (h : ℂ) * (z + 1 / (h : ℂ)) := by
        field_simp [hhC]
        ring
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      constructor
      · intro h1
        exact (eq_div_iff hpos.ne').mpr (by linarith)
      · intro h2
        rw [h2, mul_one_div_cancel hpos.ne']
    have hmem_iff : z ∈ hilgerImaginaryCircle h ↔ ‖z + 1 / (h : ℂ)‖ = 1 / h := by
      simp [hilgerImaginaryCircle, hz, hpos.ne']
    rw [hmem_iff, ← hnorm_iff]
    constructor
    · intro h1; exact Or.inr (Or.inl h1)
    · rintro (h0 | h1 | hm1)
      · exact absurd h0 hpos_norm.ne'
      · exact h1
      · linarith

/-! ### Proposition 1.2: Right-hand limit characterizations -/

/-- **Proposition 1.2(i)**: For any `h ≥ 0` and `z ∈ ℂ_h`,
`Re_h(z) = lim_{τ ↘ h} (|1 + τ * z| - 1) / τ`. -/
theorem tendsto_hilgerRe {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (_hz : z ∈ hilgerPlane h) :
    Tendsto (fun τ : ℝ ↦ (‖1 + (τ : ℂ) * z‖ - 1) / τ) (𝓝[>] h) (𝓝 (hilgerRe h z)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerRe_zero]
    refine (tendsto_hilgerRe_zero z).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [hilgerRe_of_ne_zero hτ.ne', show z * (τ : ℂ) + 1 = 1 + (τ : ℂ) * z by ring]
  · rw [hilgerRe_of_ne_zero hpos.ne', show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring]
    have hcont : ContinuousAt (fun τ : ℝ ↦ (‖1 + (τ : ℂ) * z‖ - 1) / τ) h :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.sub
        continuous_const).continuousAt.div continuousAt_id hpos.ne'
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Proposition 1.2(ii)**: For any `h ≥ 0` and `z ∈ ℂ_h`,
`Im_h(z) = lim_{τ ↘ h} Arg(1 + τ * z) / τ`. -/
theorem tendsto_hilgerIm {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    Tendsto (fun τ : ℝ ↦ (1 + (τ : ℂ) * z).arg / τ) (𝓝[>] h) (𝓝 (hilgerIm h z)) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerIm_zero]
    refine (tendsto_hilgerIm_zero z).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [hilgerIm_of_ne_zero hτ.ne', show z * (τ : ℂ) + 1 = 1 + (τ : ℂ) * z by ring]
  · rw [hilgerIm_of_ne_zero hpos.ne', show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring]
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

/-- **Proposition 1.2(iii)**: For any `h ≥ 0` and `z : ℂ`,
`ι̊ Im_h(z) = lim_{τ ↘ h} (exp(i * Im_h(z) * τ) - 1) / τ`. -/
theorem tendsto_hilgerPureIm {h : ℝ} (hh : 0 ≤ h) (z : ℂ) :
    Tendsto (fun τ : ℝ ↦ (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) / (τ : ℂ))
      (𝓝[>] h) (𝓝 (hilgerPureIm h (hilgerIm h z))) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · rw [hilgerPureIm_zero]
    refine (tendsto_hilgerPureIm_zero (hilgerIm 0 z)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp [hilgerPureIm, hτ.ne']
  · have hval : hilgerPureIm h (hilgerIm h z) =
        (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (h : ℂ)) - 1) / (h : ℂ) := by
      simp [hilgerPureIm, hpos.ne']
    rw [hval]
    have hcont : ContinuousAt
        (fun τ : ℝ ↦ (Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) / (τ : ℂ)) h := by
      have hnum : ContinuousAt
          (fun τ : ℝ ↦ Complex.exp (Complex.I * (hilgerIm h z : ℂ) * (τ : ℂ)) - 1) h :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt.sub continuousAt_const
      exact hnum.div Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hpos.ne')
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end ErgodicPlane
