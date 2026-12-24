-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.PlatesGapFlow

/-! # Two plates: conduction and the flow term in one half of the gap -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {k b sg : ℝ} {u : ℝ → E3 → E3} {delta : E3 → ℝ}

/-- The gradient of `cc + aa f`; it also holds where `f` has no derivative. -/
theorem gradient_affine (f : E3 → ℝ) (cc aa : ℝ) (x : E3) :
    gradient (fun y ↦ cc + aa * f y) x = aa • gradient f x := by
  have h1 : fderiv ℝ (fun y ↦ cc + aa * f y) x = aa • fderiv ℝ f x := by
    rw [fderiv_const_add]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) aa) x
  unfold gradient
  rw [h1]
  simp

/-- A function that is continuous in the fluid and has its boundary value as limit along the normal. -/
theorem Faces.continuousOn_normal {rho h : ℝ} (W : Faces D rho h) {f : E3 → ℝ} (hf : ContinuousOn f D.Om) {y : D.Bd}
    (hy : y ∈ D.G) (hlim : Tendsto (fun s : ℝ ↦ f (D.pos y - s • D.normal y)) (𝓝[>] 0) (𝓝 (f (D.pos y)))) :
    ContinuousOn (fun s : ℝ ↦ f (D.pos y - s • D.normal y)) (Ico 0 (W.len y)) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · have h1 : ContinuousWithinAt (fun s : ℝ ↦ f (D.pos y - s • D.normal y)) (Ioi 0) 0 := by
      have h2 : f (D.pos y - (0 : ℝ) • D.normal y) = f (D.pos y) := by rw [zero_smul, sub_zero]
      rw [ContinuousWithinAt, h2]
      exact hlim
    exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Ico_subset_Ici_self
  · have hx : D.pos y - s • D.normal y ∈ D.Om := W.near_subset (W.mem_near y hy s ⟨hpos, hs.2⟩)
    have h1 : ContinuousAt f (D.pos y - s • D.normal y) := hf.continuousAt (D.isOpen_Om.mem_nhds hx)
    have h2 : ContinuousAt (fun r : ℝ ↦ D.pos y - r • D.normal y) s := by fun_prop
    exact (ContinuousAt.comp (f := fun r : ℝ ↦ D.pos y - r • D.normal y) (g := f) h1 h2).continuousWithinAt

private theorem sg_sq (hsg : sg = 1 ∨ sg = -1) : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num

/-- Conduction and the flow term on one half of the gap. There the weight is `1/2 + (sg/2) phi` with the trial function
`phi` of this plate, `sg = 1` at the hot plate and `sg = -1` at the cold plate. -/
theorem Faces.half_estimate (W : Faces D 0 b) (hHF : IsFlow D u) (hsg : sg = 1 ∨ sg = -1) (hk : 0 < k) (hb : 0 < b)
    {temp ww : E3 → ℝ} (hsm : ContDiffOn ℝ 2 temp D.Om)
    (hct : ∀ y ∈ D.G, ContinuousOn (fun s : ℝ ↦ temp (D.pos y - s • D.normal y)) (Ico 0 (W.len y)))
    (hone : ∀ y ∈ D.G, temp (D.pos y) = 1 / 2 + sg / 2)
    (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y))
    (hw : ∀ x ∈ W.near, ww x = 1 / 2 + sg / 2 * trial k 0 b delta x)
    (hgw : ∀ x ∈ W.near, gradient ww x = (sg / 2) • gradient (trial k 0 b delta) x)
    {t : ℝ} (ht : 0 < t)
    (h1 : IntegrableOn (fun x ↦ ‖gradient temp x - gradient ww x‖ ^ 2) W.near)
    (h2 : IntegrableOn (fun x ↦ ‖gradient ww x‖ ^ 2) W.near)
    (h3 : IntegrableOn (fun x ↦ (temp x - ww x) * ⟪u t x, gradient ww x⟫) W.near)
    (h4 : IntegrableOn (fun x ↦ 2 / 3 * strainSq (u t) x) W.near) :
    ∫ x in W.near, ‖gradient ww x‖ ^ 2
        ≤ D.area * (k * (tanh (k * b) - tanh (k * b) ^ 3 / 3)) / (4 * tanh (k * b) ^ 2) ∧
    -∫ x in W.near, (temp x - ww x) * ⟪u t x, gradient ww x⟫
        ≤ 1 / (4 * k * tanh (k * b)) * √(∫ x in W.near, ‖gradient temp x - gradient ww x‖ ^ 2)
          * √(∫ x in W.near, 2 / 3 * strainSq (u t) x) := by
  have htt : 0 < tanh (k * b) := tanh_pos' (by positivity)
  have htt1 : tanh (k * b) < 1 := Real.tanh_lt_one _
  have hcub : 0 ≤ tanh (k * b) - tanh (k * b) ^ 3 / 3 := by
    nlinarith [mul_pos htt (by nlinarith : 0 < 1 - tanh (k * b) ^ 2 / 3)]
  have hA : 0 ≤ D.area := (area_pos D).le
  have hsq := sg_sq hsg
  have hq : (sg / 2) ^ 2 = 1 / 4 := by rw [div_pow, hsq]; norm_num
  set phi := trial k 0 b delta with hphi
  set tt := tanh (k * b) with htt_def
  have hrpow : ∀ f : E3 → ℝ, IntegrableOn f W.near → (∀ x, 0 ≤ f x) →
      (∫⁻ x in W.near, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) = ENNReal.ofReal √(∫ x in W.near, f x) := by
    intro f hint hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (by norm_num), Real.sqrt_eq_rpow]
  constructor
  · refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x ↦ by positivity)]
    have e1 : ∫⁻ x in W.near, ENNReal.ofReal (‖gradient ww x‖ ^ 2)
        = ENNReal.ofReal (1 / 4) * ∫⁻ x in W.near, ENNReal.ofReal (‖gradient phi x‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
      rw [hgw x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hq, ENNReal.ofReal_mul (by norm_num)]
    have e2 := W.conduction_term (k := k) hk le_rfl hb hdelta hnear hle
    rw [Gam_flat, ← htt_def] at e2
    have e3 : ∫⁻ s in Ioo 0 b, ENNReal.ofReal (prof k 0 s ^ 2 * (1 + 0 * s) ^ 2)
        = ENNReal.ofReal (k * (tt - tt ^ 3 / 3)) := by
      rw [htt_def, ← lintegral_prof_sq_flat k b hk hb]
      simp
    rw [e3] at e2
    rw [e1]
    refine (mul_le_mul_right e2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
  · set temp2 : E3 → ℝ := fun x ↦ -sg + 2 * sg * temp x with htemp2
    have hsm2 : ContDiffOn ℝ 2 temp2 D.Om := contDiffOn_const.add (contDiffOn_const.mul hsm)
    have hct2 : ∀ y ∈ D.G, ContinuousOn (fun s : ℝ ↦ temp2 (D.pos y - s • D.normal y)) (Ico 0 (W.len y)) :=
      fun y hy ↦ continuousOn_const.add (continuousOn_const.mul (hct y hy))
    have hone2 : ∀ y ∈ D.G, temp2 (D.pos y) = 1 := by
      intro y hy
      simp only [htemp2, hone y hy]
      linear_combination hsq
    have hest := W.flow_term_of_normal (k := k) hHF hsm2 hct2 hone2 hk le_rfl hb hdelta hnear hle ht
    rw [Gam_flat, ← htt_def, ← hphi] at hest
    have hneg : -∫ x in W.near, (temp x - ww x) * ⟪u t x, gradient ww x⟫
        ≤ ∫ x in W.near, |(temp x - ww x) * ⟪u t x, gradient ww x⟫| :=
      (neg_le_abs _).trans abs_integral_le_integral_abs
    refine hneg.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_integral_eq_lintegral_ofReal h3.abs (Eventually.of_forall fun x ↦ abs_nonneg _)]
    have e1 : ∫⁻ x in W.near, ENNReal.ofReal |(temp x - ww x) * ⟪u t x, gradient ww x⟫|
        = ENNReal.ofReal (1 / 4) * ∫⁻ x in W.near, ENNReal.ofReal |(temp2 x - phi x) * ⟪u t x, gradient phi x⟫| := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by norm_num), hgw x hx, hw x hx, real_inner_smul_right]
      congr 1
      rw [show (1 / 4 : ℝ) = |1 / 4| by rw [abs_of_pos]; norm_num, ← abs_mul]
      congr 1
      simp only [htemp2]
      linear_combination (-(1 / 4) * phi x * ⟪u t x, gradient phi x⟫) * hsq
    have e2 : ∫⁻ x in W.near, ENNReal.ofReal (‖gradient temp2 x - gradient phi x‖ ^ 2)
        = ENNReal.ofReal 4 * ∫⁻ x in W.near, ENNReal.ofReal (‖gradient temp x - gradient ww x‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by norm_num), hgw x hx, htemp2, gradient_affine]
      congr 1
      have e4 : (2 * sg) • gradient temp x - gradient phi x
          = (2 * sg) • (gradient temp x - (sg / 2) • gradient phi x) := by
        rw [smul_sub, smul_smul]
        congr 1
        rw [show 2 * sg * (sg / 2) = 1 by linear_combination hsq, one_smul]
      rw [e4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
      norm_num
    rw [e1]
    refine (mul_le_mul_right hest _).trans (le_of_eq ?_)
    rw [e2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hrpow _ h1 fun x ↦ by positivity,
      hrpow _ h4 fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg _ _),
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp

end HeatLimit
