-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs
public import HeatLimit.ProfileBounds
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The trial function (Theorem 3.2, step 1, and Theorem 5.2, step 1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- The trial function `max {0, 1 - Γ(δ) / S₀}`. -/
noncomputable def trial (k rho h : ℝ) (delta : E3 → ℝ) (x : E3) : ℝ :=
  max 0 (1 - Gam k rho (max 0 (delta x)) / Gam k rho h)

variable {k rho h : ℝ} {delta : E3 → ℝ}

private lemma prof_le (hk : 0 < k) (hrho : 0 ≤ rho) {s : ℝ} (hs : 0 ≤ s) :
    prof k rho s ≤ k := by
  unfold prof
  have h1 : 1 ≤ cosh (k * xi rho s) ^ 2 := by
    have := one_le_cosh (k * xi rho s)
    nlinarith
  have h2 : 1 ≤ (1 + rho * s) ^ 4 := by
    have : 1 ≤ 1 + rho * s := by nlinarith
    have : 1 ^ 4 ≤ (1 + rho * s) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
    simpa using this
  have h3 : k / cosh (k * xi rho s) ^ 2 ≤ k := div_le_self hk.le h1
  exact le_trans (div_le_self (div_nonneg hk.le (by positivity)) h2) h3

private lemma prof_intervalIntegrable (k : ℝ) {rho : ℝ} (hrho : 0 ≤ rho) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (prof k rho) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (prof_continuousOn k rho hrho).mono
  intro x hx
  rw [uIcc] at hx
  exact le_trans (le_inf ha hb) hx.1

private lemma Gam_zero : Gam k rho 0 = 0 := by
  simp [Gam]

private lemma Gam_nonneg (hk : 0 < k) (hrho : 0 ≤ rho) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Gam k rho s := by
  unfold Gam
  apply intervalIntegral.integral_nonneg hs
  intro r hr
  exact (prof_pos k rho r hk hrho hr.1).le

private lemma Gam_mono (hk : 0 < k) (hrho : 0 ≤ rho) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Gam k rho a ≤ Gam k rho b := by
  have hb : 0 ≤ b := le_trans ha hab
  unfold Gam
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (prof_intervalIntegrable k hrho le_rfl ha) (prof_intervalIntegrable k hrho ha hb)
  rw [← hadd]
  have hpos : 0 ≤ ∫ r in a..b, prof k rho r := by
    apply intervalIntegral.integral_nonneg hab
    intro r hr
    exact (prof_pos k rho r hk hrho (le_trans ha hr.1)).le
  linarith

private lemma Gam_sub_le (hk : 0 < k) (hrho : 0 ≤ rho) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |Gam k rho b - Gam k rho a| ≤ k * (b - a) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hadd : Gam k rho a + ∫ r in a..b, prof k rho r = Gam k rho b :=
    intervalIntegral.integral_add_adjacent_intervals
      (prof_intervalIntegrable k hrho le_rfl ha) (prof_intervalIntegrable k hrho ha hb)
  have hdiff : Gam k rho b - Gam k rho a = ∫ r in a..b, prof k rho r := by linarith
  have hnonneg : 0 ≤ Gam k rho b - Gam k rho a := by
    have := Gam_mono hk hrho ha hab
    linarith
  rw [abs_of_nonneg hnonneg, hdiff]
  calc ∫ r in a..b, prof k rho r
      ≤ ∫ _ in a..b, k := by
        apply intervalIntegral.integral_mono_on hab (prof_intervalIntegrable k hrho ha hb)
          intervalIntegrable_const
        intro r hr
        exact prof_le hk hrho (le_trans ha hr.1)
    _ = k * (b - a) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma abs_max_zero_sub (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
    have h1 : u ≤ u - v := by linarith
    exact le_trans h1 (le_abs_self _)
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_sub_comm]
    have h1 : v ≤ v - u := by linarith
    exact le_trans h1 (le_abs_self _)
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma lipschitzWith_max_zero {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f : α → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ max 0 (f x)) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢
  intro x y
  rw [Real.dist_eq]
  exact le_trans (abs_max_zero_sub (f x) (f y)) (by simpa [Real.dist_eq] using hf x y)

private lemma Gam_max_lipschitz (hk : 0 < k) (hrho : 0 ≤ rho) :
    LipschitzWith (Real.toNNReal k) (fun s : ℝ ↦ Gam k rho (max 0 s)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal k hk.le, Real.dist_eq, Real.dist_eq]
  set a := max 0 x
  set b := max 0 y
  have ha : 0 ≤ a := le_max_left 0 x
  have hb : 0 ≤ b := le_max_left 0 y
  have hab_dist : |a - b| ≤ |x - y| := abs_max_zero_sub x y
  rcases le_total a b with hab | hba
  · calc |Gam k rho a - Gam k rho b|
        = |Gam k rho b - Gam k rho a| := abs_sub_comm _ _
      _ ≤ k * (b - a) := Gam_sub_le hk hrho ha hab
      _ ≤ k * |a - b| := by
          apply mul_le_mul_of_nonneg_left _ hk.le
          rw [← abs_sub_comm]
          exact le_abs_self _
      _ ≤ k * |x - y| := mul_le_mul_of_nonneg_left hab_dist hk.le
  · calc |Gam k rho a - Gam k rho b|
        ≤ k * (a - b) := Gam_sub_le hk hrho hb hba
      _ ≤ k * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) hk.le
      _ ≤ k * |x - y| := mul_le_mul_of_nonneg_left hab_dist hk.le

private lemma Gam_hasDerivAt (k : ℝ) {rho : ℝ} (hrho : 0 ≤ rho) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Gam k rho) (prof k rho s) s := by
  let g : ℝ → ℝ := fun r ↦ prof k rho (max 0 r)
  have hg : Continuous g :=
    (prof_continuousOn k rho hrho).comp_continuous (continuous_const.max continuous_id)
      (fun r ↦ le_max_left 0 r)
  have hderiv : HasDerivAt (fun t ↦ ∫ r in (0 : ℝ)..t, g r) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have heq : Gam k rho =ᶠ[𝓝 s] fun t ↦ ∫ r in (0 : ℝ)..t, g r := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    unfold Gam
    apply intervalIntegral.integral_congr
    intro r hr
    have hr0 : 0 ≤ r := by
      rw [uIcc] at hr
      exact le_trans (le_inf le_rfl (le_of_lt ht)) hr.1
    simp only [g, max_eq_right hr0]
  have hgs : g s = prof k rho s := by simp only [g, max_eq_right hs.le]
  rw [hgs] at hderiv
  exact hderiv.congr_of_eventuallyEq heq

private lemma hasFDerivAt_of_eq {f : E3 → ℝ} {L1 L2 : E3 →L[ℝ] ℝ} {x : E3}
    (h : HasFDerivAt f L1 x) (heq : ∀ z, L1 z = L2 z) : HasFDerivAt f L2 x := by
  have hL : L1 = L2 := ContinuousLinearMap.ext heq
  rwa [← hL]

theorem trial_nonneg (x : E3) : 0 ≤ trial k rho h delta x :=
  le_max_left 0 _

theorem trial_le_one (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (x : E3) : trial k rho h delta x ≤ 1 := by
  unfold trial
  apply max_le zero_le_one
  have hnum : 0 ≤ Gam k rho (max 0 (delta x)) := Gam_nonneg hk hrho (le_max_left 0 _)
  have hden : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  have hdiv : 0 ≤ Gam k rho (max 0 (delta x)) / Gam k rho h := div_nonneg hnum hden.le
  linarith

theorem trial_isWeight (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (hdelta : ∃ C, LipschitzWith C delta) :
    IsWeight (trial k rho h delta) := by
  rcases hdelta with ⟨Cd, hCd⟩
  refine ⟨?_, ⟨1, fun x ↦ ?_⟩⟩
  · have hGam : LipschitzWith (Real.toNNReal k) (fun s : ℝ ↦ Gam k rho (max 0 s)) :=
      Gam_max_lipschitz hk hrho
    have hcomp1 := hGam.comp hCd
    have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
    have hlin : LipschitzWith (Real.toNNReal (1 / Gam k rho h)) (fun y : ℝ ↦ 1 - y / Gam k rho h) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have : |(1 - a / Gam k rho h) - (1 - b / Gam k rho h)| = (1 / Gam k rho h) * |a - b| := by
        have : (1 - a / Gam k rho h) - (1 - b / Gam k rho h) = -(a - b) / Gam k rho h := by ring
        rw [this, abs_div, abs_neg, abs_of_pos hS0, one_div, inv_mul_eq_div]
      rw [this]
    have hcomp2 := hlin.comp hcomp1
    exact ⟨_, lipschitzWith_max_zero hcomp2⟩
  · rw [abs_of_nonneg (trial_nonneg x)]
    exact trial_le_one hk hrho hh x

theorem trial_of_le (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {x : E3} (hx : h ≤ delta x) :
    trial k rho h delta x = 0 := by
  unfold trial
  rw [max_eq_left]
  have hmax : max 0 (delta x) = delta x := max_eq_right (le_trans hh.le hx)
  rw [hmax]
  have hmono : Gam k rho h ≤ Gam k rho (delta x) := Gam_mono hk hrho hh.le hx
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  have hdiv : 1 ≤ Gam k rho (delta x) / Gam k rho h := (one_le_div hS0).mpr hmono
  linarith

theorem trial_of_mem (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {x : E3} (h0 : 0 ≤ delta x) (hx : delta x ≤ h) :
    trial k rho h delta x = 1 - Gam k rho (delta x) / Gam k rho h := by
  unfold trial
  have hmax : max 0 (delta x) = delta x := max_eq_right h0
  rw [hmax, max_eq_right]
  have hmono : Gam k rho (delta x) ≤ Gam k rho h := Gam_mono hk hrho h0 hx
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  have hdiv : Gam k rho (delta x) / Gam k rho h ≤ 1 := (div_le_one hS0).mpr hmono
  linarith

private lemma trial_of_nonpos {x : E3} (hx : delta x ≤ 0) :
    trial k rho h delta x = 1 := by
  unfold trial
  have hmax : max 0 (delta x) = 0 := max_eq_left hx
  rw [hmax, Gam_zero, zero_div, sub_zero]
  exact max_eq_right zero_le_one

/-- Where the trial function is 0 or 1 its gradient vanishes. -/
theorem trial_gradient_eq_zero (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {x : E3}
    (hx : h ≤ delta x ∨ delta x ≤ 0) : gradient (trial k rho h delta) x = 0 := by
  rw [gradient]
  suffices hf : fderiv ℝ (trial k rho h delta) x = 0 by
    simp [hf]
  rcases hx with hge | hle
  · have hmin : IsLocalMin (trial k rho h delta) x := by
      apply Filter.Eventually.of_forall
      intro y
      rw [trial_of_le hk hrho hh hge]
      exact trial_nonneg y
    exact hmin.fderiv_eq_zero
  · have hmax : IsLocalMax (trial k rho h delta) x := by
      apply Filter.Eventually.of_forall
      intro y
      rw [trial_of_nonpos hle]
      exact trial_le_one hk hrho hh y
    exact hmax.fderiv_eq_zero

theorem trial_hasGradientAt (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {x vv : E3} (h0 : 0 < delta x)
    (hx : delta x < h) (hvv : HasGradientAt delta vv x) :
    HasGradientAt (trial k rho h delta) (-(prof k rho (delta x) / Gam k rho h) • vv) x := by
  have hcont : ContinuousAt delta x := hvv.continuousAt
  have hev0 : ∀ᶠ y in 𝓝 x, 0 < delta y := hcont.eventually (Ioi_mem_nhds h0)
  have hevh : ∀ᶠ y in 𝓝 x, delta y < h := hcont.eventually (Iio_mem_nhds hx)
  have heveq : trial k rho h delta =ᶠ[𝓝 x] fun y ↦ 1 - Gam k rho (delta y) / Gam k rho h := by
    filter_upwards [hev0, hevh] with y hy0 hyh
    exact trial_of_mem hk hrho hh hy0.le hyh.le
  have houter := ((Gam_hasDerivAt k hrho h0).div_const (Gam k rho h)).const_sub (1 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt] at hvv ⊢
  have hcomp : HasFDerivAt (fun y ↦ 1 - Gam k rho (delta y) / Gam k rho h)
      (InnerProductSpace.toDual ℝ E3 (-(prof k rho (delta x) / Gam k rho h) • vv)) x := by
    apply hasFDerivAt_of_eq (houter.comp_hasFDerivAt x hvv)
    intro z
    simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  exact hcomp.congr_of_eventuallyEq heveq

private lemma hasGradientAt_dist (y x0 : E3) (hne : x0 ≠ y) :
    HasGradientAt (fun x ↦ dist x y) ((‖x0 - y‖)⁻¹ • (x0 - y)) x0 := by
  have hnorm_ne : ‖x0 - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_pos : 0 < ‖x0 - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : HasFDerivAt (fun x : E3 ↦ ‖x - y‖ ^ 2)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ E3 (x0 - y))) x0 := by
    have hid : HasFDerivAt (fun x : E3 ↦ x - y) (ContinuousLinearMap.id ℝ E3) x0 :=
      (hasFDerivAt_id x0).sub_const y
    have hinn := hid.inner ℝ hid
    have hfun : (fun x : E3 ↦ ⟪x - y, x - y⟫) = (fun x : E3 ↦ ‖x - y‖ ^ 2) := by
      ext x
      exact real_inner_self_eq_norm_sq (x - y)
    rw [hfun] at hinn
    apply hasFDerivAt_of_eq hinn
    intro z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [real_inner_comm z (x0 - y)]
    ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x0 - y‖ ^ 2))) (‖x0 - y‖ ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne'
  have heq : (fun x : E3 ↦ dist x y) = (fun x : E3 ↦ Real.sqrt (‖x - y‖ ^ 2)) := by
    ext x
    rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  apply hasFDerivAt_of_eq (hsqrt.comp_hasFDerivAt x0 hsq)
  intro z
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.toDual_apply_apply, Real.sqrt_sq (norm_nonneg (x0 - y)), smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [hnorm_ne]

/-- On the normals the gradient of `delta` is the unit vector along the normal, for almost all points. -/
theorem Faces.gradient_delta {D : Device} (W : Faces D rho h) (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y)) :
    ∀ᵐ y ∂D.surf.restrict D.G, ∀ᵐ s ∂volume.restrict (Ioo 0 (W.len y)),
      HasGradientAt delta (-D.normal y) (D.pos y - s • D.normal y) := by
  rcases hdelta with ⟨C, hC⟩
  have hae_diff : ∀ᵐ x ∂(volume : Measure E3), DifferentiableAt ℝ delta x :=
    hC.ae_differentiableAt
  let B : Set E3 := {x | ¬ DifferentiableAt ℝ delta x}
  have hB_null : volume B = 0 := ae_iff.mp hae_diff
  let N : Set E3 := toMeasurable volume B
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume B
  have hB_sub : B ⊆ N := subset_toMeasurable volume B
  have hN_null : volume N = 0 := by rw [measure_toMeasurable, hB_null]
  let F : E3 → ℝ≥0∞ := N.indicator (fun _ ↦ 1)
  have hF_meas : Measurable F := measurable_const.indicator hN_meas
  have hlhs_zero : ∫⁻ x in W.near, F x = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc ∫⁻ x in W.near, F x
        ≤ ∫⁻ x, F x := setLIntegral_le_lintegral W.near F
      _ = volume N := lintegral_indicator_one hN_meas
      _ = 0 := hN_null
  have htube := W.tube F hF_meas
  rw [hlhs_zero] at htube
  let S : Set (D.Bd × ℝ) := {p | 0 < p.2 ∧ p.2 < W.len p.1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : D.Bd × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : D.Bd × ℝ | p.2 < W.len p.1} :=
      measurableSet_lt measurable_snd (W.measurable_len.comp measurable_fst)
    exact h1.inter h2
  let g : D.Bd × ℝ → ℝ≥0∞ := fun p ↦
    S.indicator (fun q ↦ F (D.pos q.1 - q.2 • D.normal q.1) *
      ENNReal.ofReal ((1 - W.kap1 q.1 * q.2) * (1 - W.kap2 q.1 * q.2))) p
  have hg_meas : Measurable g := by
    apply Measurable.indicator _ hS_meas
    have hpt : Measurable (fun q : D.Bd × ℝ ↦ D.pos q.1 - q.2 • D.normal q.1) :=
      (D.measurable_pos.comp measurable_fst).sub
        (measurable_snd.smul (D.measurable_normal.comp measurable_fst))
    have hvol : Measurable (fun q : D.Bd × ℝ ↦
        ENNReal.ofReal ((1 - W.kap1 q.1 * q.2) * (1 - W.kap2 q.1 * q.2))) := by
      apply ENNReal.measurable_ofReal.comp
      exact ((measurable_const.sub ((W.measurable_kap1.comp measurable_fst).mul measurable_snd)).mul
        (measurable_const.sub ((W.measurable_kap2.comp measurable_fst).mul measurable_snd)))
    exact (hF_meas.comp hpt).mul hvol
  let J : D.Bd → ℝ≥0∞ := fun y ↦ ∫⁻ s, g (y, s)
  have hJ_meas : Measurable J := hg_meas.lintegral_prod_right'
  have hJ_eq : ∀ y, J y = ∫⁻ s in Ioo 0 (W.len y),
      F (D.pos y - s • D.normal y) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) := by
    intro y
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioo 0 (W.len y)
    · have hp : (y, s) ∈ S := hs
      simp [g, hs, hp]
    · have hp : (y, s) ∉ S := hs
      simp [g, hs, hp]
  have hint_J : ∫⁻ y in D.G, J y ∂D.surf = 0 := by
    rw [lintegral_congr hJ_eq, ← htube]
  have hae_J : J =ᵐ[D.surf.restrict D.G] 0 :=
    (lintegral_eq_zero_iff hJ_meas).mp hint_J
  filter_upwards [hae_J, ae_restrict_mem D.measurable_G] with y hy_zero hyG
  have hJy0 : J y = 0 := hy_zero
  rw [hJ_eq] at hJy0
  have hmeas_y : Measurable (fun s : ℝ ↦
      F (D.pos y - s • D.normal y) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) := by
    have h1 : Measurable (fun s : ℝ ↦ D.pos y - s • D.normal y) :=
      measurable_const.sub (measurable_id.smul measurable_const)
    have h2 : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) := by
      apply ENNReal.measurable_ofReal.comp
      exact (measurable_const.sub (measurable_const.mul measurable_id)).mul
        (measurable_const.sub (measurable_const.mul measurable_id))
    exact (hF_meas.comp h1).mul h2
  have hae_s : (fun s : ℝ ↦ F (D.pos y - s • D.normal y) *
      ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) =ᵐ[volume.restrict (Ioo 0 (W.len y))] 0 :=
    (lintegral_eq_zero_iff hmeas_y).mp hJy0
  filter_upwards [hae_s, ae_restrict_mem measurableSet_Ioo] with s hs_zero hs_mem
  have hprod0 : F (D.pos y - s • D.normal y) *
      ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) = 0 := hs_zero
  have hvol_pos := W.volume_pos y hyG s hs_mem
  have hofReal_ne : ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hvol_pos.1 hvol_pos.2
  have hF0 : F (D.pos y - s • D.normal y) = 0 := by
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact h1
    · exact absurd h2 hofReal_ne
  let x0 := D.pos y - s • D.normal y
  have hx0_not_N : x0 ∉ N := by
    intro hmem
    have : F x0 = 1 := Set.indicator_of_mem hmem _
    exact one_ne_zero (this.symm.trans hF0)
  have hx0_diff : DifferentiableAt ℝ delta x0 := by
    by_contra hnd
    exact hx0_not_N (hB_sub hnd)
  have hgrad_delta : HasGradientAt delta (gradient delta x0) x0 := by
    rw [hasGradientAt_iff_hasFDerivAt, gradient, (InnerProductSpace.toDual ℝ E3).apply_symm_apply]
    exact hx0_diff.hasFDerivAt
  have hx0_sub : x0 - D.pos y = -(s • D.normal y) := by
    dsimp [x0]
    abel
  have hnorm_sub : ‖x0 - D.pos y‖ = s := by
    rw [hx0_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_mem.1, D.norm_normal y, mul_one]
  have hx0_ne : x0 ≠ D.pos y := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_sub
    exact hs_mem.1.ne hnorm_sub
  have hgrad_dist : HasGradientAt (fun x ↦ dist x (D.pos y)) (-D.normal y) x0 := by
    have hd := hasGradientAt_dist (D.pos y) x0 hx0_ne
    have hvec : (‖x0 - D.pos y‖)⁻¹ • (x0 - D.pos y) = -D.normal y := by
      rw [hnorm_sub, hx0_sub, smul_neg, smul_smul, inv_mul_cancel₀ hs_mem.1.ne', one_smul]
    rwa [hvec] at hd
  have hmin : IsLocalMin (fun x ↦ dist x (D.pos y) - delta x) x0 := by
    have hval0 : dist x0 (D.pos y) - delta x0 = 0 := by
      rw [dist_eq_norm, hnorm_sub, hnear y hyG s hs_mem, sub_self]
    filter_upwards [hle y hyG s hs_mem] with x hx
    rw [hval0]
    exact sub_nonneg.mpr hx
  have hdiff_fderiv : HasFDerivAt (fun x ↦ dist x (D.pos y) - delta x)
      (InnerProductSpace.toDual ℝ E3 (-D.normal y - gradient delta x0)) x0 := by
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad_dist hgrad_delta
    have hsub := hgrad_dist.sub hgrad_delta
    rwa [← map_sub] at hsub
  have hfderiv_zero : InnerProductSpace.toDual ℝ E3 (-D.normal y - gradient delta x0) = 0 :=
    hdiff_fderiv.fderiv.symm.trans hmin.fderiv_eq_zero
  have hsub_zero : -D.normal y - gradient delta x0 = 0 :=
    (InnerProductSpace.toDual ℝ E3).injective (hfderiv_zero.trans (map_zero _).symm)
  have hgrad_eq : gradient delta x0 = -D.normal y := (sub_eq_zero.mp hsub_zero).symm
  rw [hasGradientAt_iff_hasFDerivAt]
  rwa [hgrad_eq] at hgrad_delta

/-- On the heated wall `delta` vanishes. -/
theorem Faces.delta_wall {D : Device} (W : Faces D rho h) (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s) :
    ∀ y ∈ D.G, delta (D.pos y) = 0 := by
  rcases hdelta with ⟨C, hC⟩
  intro y hy
  have hpos : 0 < W.len y := W.len_pos y hy
  have htend_pt : Tendsto (fun s : ℝ ↦ D.pos y - s • D.normal y) (𝓝[>] 0) (𝓝 (D.pos y)) := by
    have hc : Continuous (fun s : ℝ ↦ D.pos y - s • D.normal y) := by fun_prop
    have := hc.tendsto 0
    rw [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have htend_delta : Tendsto (fun s : ℝ ↦ delta (D.pos y - s • D.normal y)) (𝓝[>] 0) (𝓝 (delta (D.pos y))) :=
    (hC.continuous.tendsto (D.pos y)).comp htend_pt
  have hev : (fun s : ℝ ↦ delta (D.pos y - s • D.normal y)) =ᶠ[𝓝[>] 0] id := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    exact hnear y hy s hs
  have htend_id : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (htend_delta.congr' hev) htend_id

end HeatLimit
