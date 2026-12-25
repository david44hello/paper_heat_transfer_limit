-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems

/-! # Proposition 3.3: the share of the heat taken up -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {h k : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P V : ℝ}

private lemma s_opening (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) : ∀ᵐ z ∂D.surf.restrict D.Op, z ∈ D.Op ∧
    ((⟪u t (D.pos z), D.normal z⟫ ≤ 0 ∧ T t (D.pos z) = 0) ∨ 0 ≤ ⟪u t (D.pos z), D.normal z⟫) := by
  obtain ⟨In, hW⟩ := hF
  filter_upwards [ae_restrict_mem D.measurable_Op, ae_restrict_of_ae (hW.outlet t ht)] with z hz hout
  refine ⟨hz, ?_⟩
  by_cases hI : z ∈ In t
  · left
    have h1 := hW.inlet t ht z hz hI
    have h2 : z ∉ D.G := fun hG ↦ Set.disjoint_left.mp D.disjoint_G_Op hG hz
    refine ⟨h1.1, ?_⟩
    rw [h1.2]
    simp [unitTemp, h2]
  · right
    exact (hout hz hI).1

private lemma s_weight_one : IsWeight (fun _ : E3 ↦ (1 : ℝ)) := by
  first | exact ⟨⟨0, LipschitzWith.const 1⟩, 1, fun x ↦ by simp⟩

private lemma s_int_flow (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ⟪u t (D.pos z), D.normal z⟫) D.surf := by
  first
  | obtain ⟨In, hW⟩ := hF
    obtain ⟨_, h1, _⟩ := hW.regular.div_flow t ht _ s_weight_one
    simpa only [one_mul] using h1

private lemma s_int_carried (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫) D.surf := by
  first
  | obtain ⟨In, hW⟩ := hF
    obtain ⟨_, h1, _⟩ := hW.regular.div_carried t ht _ s_weight_one
    simpa only [one_mul] using h1

private lemma s_int_sq (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫) D.surf := by
  first
  | obtain ⟨In, hW⟩ := hF
    obtain ⟨_, h1, _⟩ := hW.regular.div_carried_self t ht
    exact h1

private lemma s_int_pos (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ max ⟪u t (D.pos z), D.normal z⟫ 0) D.surf := by
  first | exact (s_int_flow hF ht).pos_part

private lemma s_alg_sq (a v e : ℝ) (hv : (v ≤ 0 ∧ a = 0) ∨ 0 ≤ v) :
    0 ≤ a ^ 2 * v - 2 * e * (a * v) + e ^ 2 * max v 0 := by
  first
  | rcases hv with ⟨_, h2⟩ | h1
    · have h3 : 0 ≤ e ^ 2 * max v 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
      have h4 : a ^ 2 * v - 2 * e * (a * v) + e ^ 2 * max v 0 = e ^ 2 * max v 0 := by
        rw [h2]; ring
      rw [h4]
      exact h3
    · have h3 : 0 ≤ (a - e) ^ 2 * v := mul_nonneg (sq_nonneg _) h1
      have h4 : a ^ 2 * v - 2 * e * (a * v) + e ^ 2 * max v 0 = (a - e) ^ 2 * v := by
        rw [max_eq_left h1]; ring
      rw [h4]
      exact h3

/-- The temperature is 0 or the fluid leaves: `T u · n = T max (u · n, 0)`, and with `T² ≥ 2 e T - e²`
the integral `∮ T² u · n` is at least `2 e ∮ T u · n - e² ∮ max (u · n, 0)`. -/
theorem carriedOutSq_ge (hF : IsHeatFlow D alpha u T) (ee : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * ee * carriedOut D u T t - ee ^ 2 * outflow D u t ≤ carriedOutSq D u T t := by
  first
  | have a2 : Integrable (fun z ↦ 2 * ee * (T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫)) (D.surf.restrict D.Op) :=
      (s_int_carried hF ht).restrict.const_mul (2 * ee)
    have a3 : Integrable (fun z ↦ T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫) (D.surf.restrict D.Op) :=
      (s_int_sq hF ht).restrict
    have a4 : Integrable (fun z ↦ ee ^ 2 * max ⟪u t (D.pos z), D.normal z⟫ 0) (D.surf.restrict D.Op) :=
      (s_int_pos hF ht).restrict.const_mul (ee ^ 2)
    have a5 : Integrable (fun z ↦ T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫
        - 2 * ee * (T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫)) (D.surf.restrict D.Op) := a3.sub a2
    have key : 0 ≤ ∫ z in D.Op, (T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫
        - 2 * ee * (T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫)
        + ee ^ 2 * max ⟪u t (D.pos z), D.normal z⟫ 0) ∂D.surf :=
      integral_nonneg_of_ae ((s_opening hF ht).mono fun z hz ↦ s_alg_sq _ _ _ hz.2)
    rw [integral_add a5 a4, integral_sub a3 a2, integral_const_mul, integral_const_mul] at key
    unfold carriedOut carriedOutSq outflow
    linarith

theorem carriedOut_nonneg (hF : IsHeatFlow D alpha u T) (hT : ∀ t > 0, ∀ z ∈ D.Op, 0 ≤ T t (D.pos z)) {t : ℝ}
    (ht : 0 < t) : 0 ≤ carriedOut D u T t := by
  first
  | unfold carriedOut
    refine integral_nonneg_of_ae ((s_opening hF ht).mono fun z hz' ↦ ?_)
    obtain ⟨hz, h1 | h1⟩ := hz'
    · simp only [Pi.zero_apply]; rw [h1.2, zero_mul]
    · exact mul_nonneg (hT t ht z hz) h1

theorem carriedOut_le (hF : IsHeatFlow D alpha u T) (hT : ∀ t > 0, ∀ z ∈ D.Op, T t (D.pos z) ≤ 1) {t : ℝ}
    (ht : 0 < t) : carriedOut D u T t ≤ outflow D u t := by
  first
  | unfold carriedOut outflow
    refine integral_mono_ae (s_int_carried hF ht).integrableOn (s_int_pos hF ht).integrableOn
      ((s_opening hF ht).mono fun z hz' ↦ ?_)
    obtain ⟨hz, h1 | h1⟩ := hz'
    all_goals simp only
    · rw [h1.2, zero_mul]
      exact le_max_right _ _
    · rw [max_eq_left h1]
      exact mul_le_of_le_one_left h1 (hT t ht z hz)

/-- The weight `(1 - c) φ + c`. -/
theorem weight_affine {phi : E3 → ℝ} (hphi : IsWeight phi) (c : ℝ) : IsWeight fun x ↦ (1 - c) * phi x + c := by
  obtain ⟨⟨C, hC⟩, B, hB⟩ := hphi
  refine ⟨⟨‖1 - c‖₊ * C, ?_⟩, |1 - c| * B + |c|, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hC.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    have h2 : (1 - c) * phi x + c - ((1 - c) * phi y + c) = (1 - c) * (phi x - phi y) := by ring
    rw [h2, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
    exact hB x

private noncomputable def sD (D : Device) (x : E3) : ℝ := Metric.infDist x D.heatedPlace

private noncomputable def sW (D : Device) (k h c : ℝ) (x : E3) : ℝ := (1 - c) * trial k 0 h (sD D) x + c

private lemma s_lip (D : Device) : ∃ C, LipschitzWith C (sD D) := by
  first | exact ⟨1, Metric.lipschitz_infDist_pt _⟩

private lemma s_delta_le (W : Walls D 0 h) : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y),
    ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), sD D x ≤ dist x (D.pos y) := by
  first | exact fun y hy _ _ ↦ .of_forall fun _ ↦ Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)

private lemma s_delta_eq (W : Walls D 0 h) : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y),
    sD D (D.pos y - s • D.normal y) = s := by
  first | exact fun y hy s hs ↦ W.dist_eq y hy s hs

private lemma s_phi_weight (D : Device) (hk : 0 < k) (hh : 0 < h) : IsWeight (trial k 0 h (sD D)) := by
  first | exact trial_isWeight hk le_rfl hh (s_lip D)

private lemma s_weight (D : Device) (hk : 0 < k) (hh : 0 < h) (c : ℝ) : IsWeight (sW D k h c) := by
  first | exact weight_affine (s_phi_weight D hk hh) c

private lemma s_fderiv (phi : E3 → ℝ) {c : ℝ} (hc : c < 1) (x : E3) :
    fderiv ℝ (fun y ↦ (1 - c) * phi y + c) x = (1 - c) • fderiv ℝ phi x := by
  first
  | by_cases hd : DifferentiableAt ℝ phi x
    · exact ((hd.hasFDerivAt.const_mul (1 - c)).add_const c).fderiv
    · have hne : (1 - c) ≠ 0 := (sub_pos.mpr hc).ne'
      have h2 : ¬ DifferentiableAt ℝ (fun y ↦ (1 - c) * phi y + c) x := by
        intro h3
        apply hd
        have h4 : DifferentiableAt ℝ (fun y ↦ (1 - c)⁻¹ * ((1 - c) * phi y + c - c)) x :=
          (h3.sub_const c).const_mul _
        have h5 : (fun y ↦ (1 - c)⁻¹ * ((1 - c) * phi y + c - c)) = phi := by
          funext y
          rw [add_sub_cancel_right, inv_mul_cancel_left₀ hne]
        rwa [h5] at h4
      rw [fderiv_zero_of_not_differentiableAt h2, fderiv_zero_of_not_differentiableAt hd, smul_zero]

private lemma s_inner_grad (f : E3 → ℝ) (x v : E3) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  first
  | unfold gradient
    exact InnerProductSpace.toDual_symm_apply

private lemma s_gradient (D : Device) (k h : ℝ) {c : ℝ} (hc : c < 1) (x : E3) :
    gradient (sW D k h c) x = (1 - c) • gradient (trial k 0 h (sD D)) x := by
  first
  | refine ext_inner_right ℝ fun v ↦ ?_
    have h1 : fderiv ℝ (sW D k h c) x = (1 - c) • fderiv ℝ (trial k 0 h (sD D)) x :=
      s_fderiv (trial k 0 h (sD D)) hc x
    rw [real_inner_smul_left, s_inner_grad, s_inner_grad]
    exact congrArg (fun L : E3 →L[ℝ] ℝ ↦ L v) h1

private lemma s_gradient_far (D : Device) (hk : 0 < k) (hh : 0 < h) {c : ℝ} (hc : c < 1) {x : E3}
    (hx : h ≤ sD D x) : gradient (sW D k h c) x = 0 := by
  first
  | have h1 : gradient (trial k 0 h (sD D)) x = 0 := trial_gradient_eq_zero hk le_rfl hh (Or.inl hx)
    rw [s_gradient D k h hc x, h1, smul_zero]

private lemma s_weight_G (hk : 0 < k) (hh : 0 < h) (c : ℝ) {z : D.Bd} (hz : z ∈ D.G) :
    sW D k h c (D.pos z) = 1 := by
  first
  | have h1 : sD D (D.pos z) = 0 := Metric.infDist_zero_of_mem (mem_image_of_mem _ hz)
    have h2 : trial k 0 h (sD D) (D.pos z) = 1 := by
      rw [trial_of_mem hk le_rfl hh (le_of_eq h1.symm) (by rw [h1]; exact hh.le), h1, Gam_flat, mul_zero,
        Real.tanh_zero, zero_div, sub_zero]
    unfold sW
    rw [h2]
    ring

private lemma s_weight_Op (W : Walls D 0 h) (hk : 0 < k) (hh : 0 < h) (c : ℝ) {z : D.Bd} (hz : z ∈ D.Op) :
    sW D k h c (D.pos z) = c := by
  first
  | have h1 : h ≤ sD D (D.pos z) := W.apart z (Or.inr hz)
    have h2 : trial k 0 h (sD D) (D.pos z) = 0 := trial_of_le hk le_rfl hh h1
    unfold sW
    rw [h2]
    ring

private lemma s_split (W : Walls D 0 h) (F : E3 → ℝ≥0∞) (hF : ∀ x, h ≤ sD D x → F x = 0) :
    ∫⁻ x in D.Om, F x ≤ ∫⁻ x in W.near, F x := by
  have step1 : ∫⁻ x in D.Om, F x ≤ ∫⁻ x in D.Om, W.near.indicator F x := by
    refine lintegral_mono_ae ?_
    filter_upwards [W.covered] with x hx
    by_cases hlt : sD D x < h
    · rw [indicator_of_mem (hx hlt)]
    · rw [hF x (not_lt.1 hlt)]; exact zero_le
  exact step1.trans ((setLIntegral_le_lintegral _ _).trans (lintegral_indicator_le _ _))

private lemma s_tanh_sq (z : ℝ) : tanh z ^ 2 ≤ 1 := by
  first
  | rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (pow_pos (Real.cosh_pos z) 2)]
    linarith [Real.cosh_sq z]

private lemma s_alg_cond {A kk S : ℝ} (hS : 0 < S) :
    A / S ^ 2 * (kk * (S - S ^ 3 / 3)) = A * kk * ((1 - S ^ 2 / 3) / S) := by
  first
  | have h1 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
    first
    | linear_combination (A * kk * S⁻¹ * (1 - S ^ 2 / 3)) * h1
    | (field_simp; done)
    | (field_simp; ring)

private lemma s_conduction (W : Walls D 0 h) (hk : 0 < k) (hh : 0 < h) :
    ∫⁻ x in D.Om, ENNReal.ofReal (‖gradient (trial k 0 h (sD D)) x‖ ^ 2)
      ≤ ENNReal.ofReal (D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))) := by
  first
  | have hc := W.toFaces.conduction_term hk le_rfl hh (s_lip D) (s_delta_eq W) (s_delta_le W)
    have e : (∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k 0 s ^ 2 * (1 + 0 * s) ^ 2))
        = ENNReal.ofReal (k * (tanh (k * h) - tanh (k * h) ^ 3 / 3)) := by
      rw [← lintegral_prof_sq_flat k h hk hh]
      refine lintegral_congr fun s ↦ ?_
      have e1 : prof k 0 s ^ 2 * (1 + 0 * s) ^ 2 = prof k 0 s ^ 2 := by ring
      rw [e1]
    have hS : 0 < tanh (k * h) := tanh_pos' (mul_pos hk hh)
    rw [e, Gam_flat, ← ENNReal.ofReal_mul (div_nonneg (area_pos D).le (sq_nonneg _)), s_alg_cond hS] at hc
    refine (s_split W _ ?_).trans hc
    intro x hx
    have hg : gradient (trial k 0 h (sD D)) x = 0 := trial_gradient_eq_zero hk le_rfl hh (Or.inl hx)
    simp [hg]

private lemma s_conduction_real (W : Walls D 0 h) (hF : IsHeatFlow D alpha u T) (hk : 0 < k) (hh : 0 < h)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, ‖gradient (trial k 0 h (sD D)) x‖ ^ 2
      ≤ D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h)) := by
  first
  | have hi := (integrable_terms hF (s_phi_weight D hk hh) ht).2.1
    have h1 := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ sq_nonneg _)
    have h2 := s_conduction W hk hh
    rw [← h1] at h2
    have hS : 0 < tanh (k * h) := tanh_pos' (mul_pos hk hh)
    have hB : 0 ≤ D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h)) := by
      refine mul_nonneg (mul_nonneg (area_pos D).le hk.le) (div_nonneg ?_ hS.le)
      linarith [s_tanh_sq (k * h)]
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 h2

private lemma s_flow (W : Walls D 0 h) (hh : 0 < h) (hk : 0 < k) {In : ℝ → Set D.Bd}
    (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {c : ℝ} (hc : c < 1) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in W.near, ENNReal.ofReal |(T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫|
      ≤ ENNReal.ofReal ((1 - c) / (2 * k * tanh (k * h))) *
        (∫⁻ x in W.near, ENNReal.ofReal (‖gradient (T t) x - gradient (sW D k h c) x‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ x in W.near, ENNReal.ofReal (2 / 3 * strainSq (u t) x)) ^ (1 / 2 : ℝ) := by
  have hc0 : 0 < 1 - c := sub_pos.2 hc
  set temp : E3 → ℝ := fun x ↦ (1 - c)⁻¹ * (T t x - c) with htemp
  have hsm : ContDiffOn ℝ 2 temp D.Om := contDiffOn_const.mul ((hW.temp_smooth t ht).sub contDiffOn_const)
  have hct : ContinuousOn temp (D.Om ∪ D.heatedPlace) :=
    continuousOn_const.mul ((hW.temp_cont t ht).sub continuousOn_const)
  have hone : ∀ y ∈ D.G, temp (D.pos y) = 1 := fun y hy ↦ by
    have h1 : T t (D.pos y) = 1 := by rw [hW.heated t ht y hy]; simp [unitTemp, hy]
    simp only [htemp, h1]; exact inv_mul_cancel₀ hc0.ne'
  have hmain := W.toFaces.flow_term_of_eq_one hW.toIsFlow hsm hct hone hk le_rfl hh (s_lip D) (s_delta_eq W)
    (s_delta_le W) ht
  have hgrad : ∀ x ∈ D.Om, gradient (T t) x = (1 - c) • gradient temp x := by
    intro x hx
    have hd : DifferentiableAt ℝ (T t) x :=
      ((hW.temp_smooth t ht).differentiableOn (by norm_num)).differentiableAt (D.isOpen_Om.mem_nhds hx)
    have h1 : fderiv ℝ temp x = (1 - c)⁻¹ • fderiv ℝ (T t) x :=
      ((hd.hasFDerivAt.sub_const c).const_mul (1 - c)⁻¹).fderiv
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [real_inner_smul_left, s_inner_grad, s_inner_grad, h1]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hc0.ne']
  have e1 : ∫⁻ x in W.near, ENNReal.ofReal |(T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫|
      = ENNReal.ofReal ((1 - c) ^ 2) * ∫⁻ x in W.near,
        ENNReal.ofReal |(temp x - trial k 0 h (sD D) x) * ⟪u t x, gradient (trial k 0 h (sD D)) x⟫| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun W.measurable_near fun x _ ↦ ?_
    have h1 : T t x - sW D k h c x = (1 - c) * (temp x - trial k 0 h (sD D) x) := by
      simp only [htemp, sW]; field_simp; ring
    rw [h1, s_gradient D k h hc x, real_inner_smul_right, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← abs_of_nonneg (sq_nonneg (1 - c)), ← abs_mul]
    congr 1; ring
  have e2 : ∫⁻ x in W.near, ENNReal.ofReal (‖gradient (T t) x - gradient (sW D k h c) x‖ ^ 2)
      = ENNReal.ofReal ((1 - c) ^ 2) * ∫⁻ x in W.near,
        ENNReal.ofReal (‖gradient temp x - gradient (trial k 0 h (sD D)) x‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
    rw [hgrad x (W.near_subset hx), s_gradient D k h hc x, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ENNReal.ofReal_mul (by positivity)]
  have e3 : (ENNReal.ofReal ((1 - c) ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (1 - c) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hc0.le]
  rw [e1, e2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), e3]
  rw [Gam_flat] at hmain
  refine (mul_le_mul_right hmain _).trans (le_of_eq ?_)
  have e4 : ENNReal.ofReal ((1 - c) ^ 2) * ENNReal.ofReal (1 / (2 * k * tanh (k * h)))
      = ENNReal.ofReal ((1 - c) / (2 * k * tanh (k * h))) * ENNReal.ofReal (1 - c) := by
    have ht0 : 0 < tanh (k * h) := tanh_pos' (by positivity)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [← mul_assoc, ← mul_assoc, e4]
  ring

private lemma s_flow_real (W : Walls D 0 h) (hh : 0 < h) (hk : 0 < k) (hF : IsHeatFlow D alpha u T) {c : ℝ}
    (hc : c < 1) {t : ℝ} (ht : 0 < t) :
    |∫ x in D.Om, (T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫|
      ≤ (1 - c) / (2 * k * tanh (k * h)) *
        √(∫ x in D.Om, ‖gradient (T t) x - gradient (sW D k h c) x‖ ^ 2) *
        √(2 / 3 * ∫ x in D.Om, strainSq (u t) x) := by
  first
  | have hi := integrable_terms hF (s_weight D hk hh c) ht
    obtain ⟨In, hW⟩ := hF
    have hS : 0 < tanh (k * h) := tanh_pos' (mul_pos hk hh)
    have h0 : 0 ≤ (1 - c) / (2 * k * tanh (k * h)) :=
      div_nonneg (sub_pos.mpr hc).le (mul_nonneg (mul_nonneg zero_le_two hk.le) hS.le)
    have habs : Integrable (fun x ↦ |(T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫|)
        (volume.restrict D.Om) := Integrable.abs hi.2.2
    have hsi : Integrable (strainSq (u t)) (volume.restrict D.Om) := hW.regular.strain_sq t ht
    have hsi' : IntegrableOn (fun x ↦ 2 / 3 * strainSq (u t) x) D.Om := hsi.const_mul (2 / 3)
    have e := ofReal_integral_eq_lintegral_ofReal habs (.of_forall fun x ↦ abs_nonneg _)
    have r1 := rpow_half_setLIntegral_le hi.1 (fun x ↦ sq_nonneg _) W.near_subset
    have r2 := rpow_half_setLIntegral_le hsi'
      (fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg (u t) x)) W.near_subset
    rw [integral_const_mul] at r2
    have hfar : ∀ x, h ≤ sD D x →
        ENNReal.ofReal |(T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫| = 0 := by
      intro x hx
      rw [s_gradient_far D hk hh hc hx, inner_zero_right, mul_zero, abs_zero, ENNReal.ofReal_zero]
    have h1 : ENNReal.ofReal (∫ x in D.Om, |(T t x - sW D k h c x) * ⟪u t x, gradient (sW D k h c) x⟫|)
        ≤ ENNReal.ofReal ((1 - c) / (2 * k * tanh (k * h)) *
            √(∫ x in D.Om, ‖gradient (T t) x - gradient (sW D k h c) x‖ ^ 2) *
            √(2 / 3 * ∫ x in D.Om, strainSq (u t) x)) := by
      rw [e, ENNReal.ofReal_mul (mul_nonneg h0 (Real.sqrt_nonneg _)), ENNReal.ofReal_mul h0]
      exact (s_split W _ hfar).trans ((s_flow W hh hk hW hc ht).trans
        (mul_le_mul' (mul_le_mul' le_rfl r1) r2))
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg h0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 h1
    exact abs_integral_le_integral_abs.trans h2

private lemma s_young {al r x y : ℝ} (hal : 0 < al) :
    r * x * y ≤ al * x ^ 2 + r ^ 2 * y ^ 2 / (4 * al) := by
  first
  | have h1 : al * x ^ 2 + r ^ 2 * y ^ 2 / (4 * al) - r * x * y = (2 * al * x - r * y) ^ 2 / (4 * al) := by
      have hne : al ≠ 0 := hal.ne'
      field_simp
      ring
    have h2 : 0 ≤ (2 * al * x - r * y) ^ 2 / (4 * al) := div_nonneg (sq_nonneg _) (by linarith)
    linarith

private lemma s_alg_power {al mu' kk S c s2 : ℝ} (hal : 0 < al) (hmu' : 0 < mu') (hkk : 0 < kk) (hS : 0 < S) :
    ((1 - c) / (kk * S)) ^ 2 * (2 / 3 * s2) / (4 * al)
      = (1 - c) ^ 2 * (2 * mu' * s2 / (12 * mu' * al * kk ^ 2 * S ^ 2)) := by
  first
  | have hm : mu' * mu'⁻¹ = 1 := mul_inv_cancel₀ hmu'.ne'
    first
    | linear_combination (-((1 - c) ^ 2 * s2 / 6 * al⁻¹ * kk⁻¹ ^ 2 * S⁻¹ ^ 2)) * hm
    | (field_simp; done)
    | (field_simp; ring)
    | (field_simp; norm_num)

private lemma s_arith {al mu' kk S c a2 s2 A1 B i3 L0 st : ℝ} (hal : 0 < al) (hmu' : 0 < mu') (hkk : 0 < kk)
    (hS : 0 < S) (ha2 : 0 ≤ a2) (hs2 : 0 ≤ s2)
    (hbal : L0 + al * a2 = al * ((1 - c) ^ 2 * A1) - 2 * i3 + st) (hA : A1 ≤ B)
    (hi3 : |i3| ≤ (1 - c) / (2 * kk * S) * √a2 * √(2 / 3 * s2)) :
    L0 ≤ (1 - c) ^ 2 * (al * B + 2 * mu' * s2 / (12 * mu' * al * kk ^ 2 * S ^ 2)) + st := by
  first
  | have y1 := s_young (r := (1 - c) / (kk * S)) (x := √a2) (y := √(2 / 3 * s2)) hal
    rw [Real.sq_sqrt ha2, Real.sq_sqrt (mul_nonneg (by norm_num) hs2), s_alg_power hal hmu' hkk hS] at y1
    have e1 : (1 - c) / (kk * S) * √a2 * √(2 / 3 * s2) = 2 * ((1 - c) / (2 * kk * S) * √a2 * √(2 / 3 * s2)) := by ring
    rw [e1] at y1
    have h1 := neg_abs_le i3
    have h2 : al * ((1 - c) ^ 2 * A1) ≤ (1 - c) ^ 2 * (al * B) := by
      have h3 := mul_le_mul_of_nonneg_left hA (mul_nonneg hal.le (sq_nonneg (1 - c)))
      calc al * ((1 - c) ^ 2 * A1) = al * (1 - c) ^ 2 * A1 := by ring
        _ ≤ al * (1 - c) ^ 2 * B := h3
        _ = (1 - c) ^ 2 * (al * B) := by ring
    rw [mul_add]
    generalize (1 - c) ^ 2 * (2 * mu' * s2 / (12 * mu' * al * kk ^ 2 * S ^ 2)) = Z at y1 ⊢
    generalize (1 - c) / (2 * kk * S) * √a2 * √(2 / 3 * s2) = Y at y1 hi3
    generalize (1 - c) ^ 2 * (al * B) = X1 at h2 ⊢
    generalize al * ((1 - c) ^ 2 * A1) = X2 at h2 hbal
    linarith

/-- Steps 2 to 8 with the weight `(1 - c) φ + c`, at one moment. `X t` is the right side of (3.2) at this moment. -/
theorem Walls.instant_share (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅) (hk : 0 < k) (c : ℝ) (hc1 : c < 1) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t + 2 * c * conductedIn D alpha T t - 2 * c * carriedOut D u T t
        + 1 / 2 * carriedOutSq D u T t
      ≤ (1 - c) ^ 2 * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
          + powerRate D mu u t / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2))
        + storage D T (fun x ↦ (1 - c) * trial k 0 h (fun x ↦ Metric.infDist x D.heatedPlace) x + c) t := by
  first
  | have hw := s_weight D hk hh c
    have hb := balance hF hw c (fun z hz ↦ s_weight_G hk hh c hz)
      (fun z hz ↦ by rw [hCold] at hz; exact False.elim hz) (fun z hz ↦ s_weight_Op W hk hh c hz) ht
    have eg : ∫ x in D.Om, ‖gradient (sW D k h c) x‖ ^ 2
        = (1 - c) ^ 2 * ∫ x in D.Om, ‖gradient (trial k 0 h (sD D)) x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      show ‖gradient (sW D k h c) x‖ ^ 2 = (1 - c) ^ 2 * ‖gradient (trial k 0 h (sD D)) x‖ ^ 2
      rw [s_gradient D k h hc1 x, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [eg] at hb
    have n1 : 0 ≤ ∫ x in D.Om, ‖gradient (T t) x - gradient (sW D k h c) x‖ ^ 2 :=
      integral_nonneg fun x ↦ sq_nonneg _
    have n2 : 0 ≤ ∫ x in D.Om, strainSq (u t) x := integral_nonneg fun x ↦ strainSq_nonneg (u t) x
    have h1 := s_arith halpha hmu hk (tanh_pos' (mul_pos hk hh)) n1 n2 hb
      (s_conduction_real W hF hk hh ht) (s_flow_real W hh hk hF hc1 ht)
    have e2 : alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        = alpha * (D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))) := by ring
    rw [e2]
    exact h1

private lemma s_arith_inst {hr ci co sq out cont st X0 d p c ee r : ℝ}
    (h1 : hr + 2 * c * ci - 2 * c * co + 1 / 2 * sq ≤ (1 - c) ^ 2 * (X0 + p / d) + st)
    (h2 : 2 * ee * co - ee ^ 2 * out ≤ sq) (h3 : hr + ci = co + cont) :
    (1 - 2 * c) * hr + (ee * co + -(ee ^ 2 / 2) * out)
      ≤ (1 - c) ^ 2 * X0 + (1 - c) ^ 2 / d * p + 0 * r + (st + -(2 * c) * cont) := by
  first
  | have h5 : (1 - c) ^ 2 * (X0 + p / d) = (1 - c) ^ 2 * X0 + (1 - c) ^ 2 / d * p := by ring
    have h4 : ci = co + cont - hr := by linarith
    rw [h5, h4] at h1
    generalize (1 - c) ^ 2 * X0 = Y1 at h1 ⊢
    generalize (1 - c) ^ 2 / d * p = Y2 at h1 ⊢
    first
    | linarith
    | nlinarith

private lemma s_core (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    {E : ℝ} (hE : IsMean (carriedOut D u T) E) (hk : 0 < k) (ee : ℝ) {c : ℝ} (hc : c < 1) :
    (1 - 2 * c) * q + (ee * E + -(ee ^ 2 / 2) * V)
      ≤ (1 - c) ^ 2 * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) := by
  first
  | have hL : IsMean (fun t ↦ (1 - 2 * c) * heatRate D alpha T t
          + (ee * carriedOut D u T t + -(ee ^ 2 / 2) * outflow D u t))
        ((1 - 2 * c) * q + (ee * E + -(ee ^ 2 / 2) * V)) :=
      (hq.const_mul _).add ((hE.const_mul _).add (hV.const_mul _))
    have hS0 := (storage_mean hF (s_weight D hk hh c)).add ((content_mean hF).const_mul (-(2 * c)))
    have hS : IsMean (fun t ↦ storage D T (sW D k h c) t
        + -(2 * c) * ∫ x in D.Om, deriv (fun r ↦ T r x) t) 0 := by
      rw [mul_zero, add_zero] at hS0
      exact hS0
    have hm : (1 - 2 * c) * q + (ee * E + -(ee ^ 2 / 2) * V)
        ≤ (1 - c) ^ 2 * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h)))
          + (1 - c) ^ 2 / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2) * P + 0 * √P := by
      refine mean_le hL hP hS le_rfl (fun t _ ↦ powerRate_nonneg hmu t) fun t ht ↦ ?_
      have h1 := W.instant_share hh halpha hmu hF hCold hk c hc ht
      exact s_arith_inst h1 (carriedOutSq_ge hF ee ht) (heat_balance hF hCold ht)
    refine hm.trans (le_of_eq ?_)
    ring

private lemma s_finite (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    {E : ℝ} (hE : IsMean (carriedOut D u T) E) {ee eta : ℝ} (heta : eta ≤ 1) (h1 : ee * E = eta * q)
    (h2 : ee ^ 2 * V = eta * q) (hk : 0 < k) :
    q ≤ (1 - eta / 2) * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) := by
  first
  | have hpos : 0 < 1 - eta / 2 := by linarith
    have hcore := s_core W hh halpha hmu hF hCold hq hP hV hE hk ee (c := eta / 2) (by linarith)
    have e1 : (1 - 2 * (eta / 2)) * q + (ee * E + -(ee ^ 2 / 2) * V) = (1 - eta / 2) * q := by
      linear_combination h1 - h2 / 2
    rw [e1] at hcore
    refine le_of_mul_le_mul_left (hcore.trans (le_of_eq ?_)) hpos
    ring

private lemma s_opt {al A mu' P' s S kk : ℝ} (hal : 0 < al) (hA : 0 < A) (hmu' : 0 < mu') (hs : 0 < s)
    (hs3 : s ^ 3 = al * A ^ 2 * P' / (4 * mu')) (hkk : kk = s / (al * A)) (hS : 0 < S) :
    al * A * kk * ((1 - S ^ 2 / 3) / S) + P' / (12 * mu' * al * kk ^ 2 * S ^ 2) ≤ s * (1 / S) ^ 2 := by
  first
  | have hkpos : 0 < kk := by rw [hkk]; positivity
    have h4 : (4 * mu') ≠ 0 := by positivity
    have h5 : al * A ≠ 0 := by positivity
    have h3 : s ^ 3 * (4 * mu') = al * A ^ 2 * P' := (eq_div_iff h4).1 hs3
    have e0 : kk * (al * A) = s := (eq_div_iff h5).1 hkk
    have e1 : al * A * kk = s := (mul_comm _ _).trans e0
    have e2 : P' / (12 * mu' * al * kk ^ 2 * S ^ 2) = s / (3 * S ^ 2) := by
      have hne : al * A ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff (by positivity) (by positivity)]
      refine mul_left_cancel₀ hne ?_
      linear_combination (-(3 * S ^ 2)) * h3 - 12 * mu' * s * S ^ 2 * (s + al * A * kk) * e1
    have hi : S * S⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
    have e3 : s * ((1 - S ^ 2 / 3) / S) + s / (3 * S ^ 2) = s * (S - S ^ 3 / 3 + 1 / 3) * (1 / S) ^ 2 := by
      first
      | linear_combination (-(s * S⁻¹ * (1 - S ^ 2 / 3))) * hi
      | (field_simp; done)
      | (field_simp; ring)
    rw [e1, e2, e3]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_right hs.le (by linarith [sub_cube_le hS.le])

private lemma s_star (D : Device) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu) (hPpos : 0 < P) :
    alpha * D.area * (qStar alpha mu D.area P / (alpha * D.area)) *
        ((1 - tanh (qStar alpha mu D.area P / (alpha * D.area) * h) ^ 2 / 3) /
          tanh (qStar alpha mu D.area P / (alpha * D.area) * h))
      + P / (12 * mu * alpha * (qStar alpha mu D.area P / (alpha * D.area)) ^ 2 *
          tanh (qStar alpha mu D.area P / (alpha * D.area) * h) ^ 2)
      ≤ qStar alpha mu D.area P *
        (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
          sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2 := by
  first
  | have hA := area_pos D
    have hs := qStar_pos halpha hmu hA hPpos
    have hcube := qStar_cube halpha hmu hA hPpos.le
    have hk' : 0 < qStar alpha mu D.area P / (alpha * D.area) := div_pos hs (mul_pos halpha hA)
    have hz : h / (alpha * D.area / qStar alpha mu D.area P) = qStar alpha mu D.area P / (alpha * D.area) * h := by
      rw [div_div_eq_mul_div]
      ring
    have hct : ∀ z : ℝ, cosh z / sinh z = 1 / tanh z := by
      intro z
      rw [Real.tanh_eq_sinh_div_cosh, one_div_div]
    rw [hz, hct]
    exact s_opt halpha hA hmu hs hcube rfl (tanh_pos' (mul_pos hk' hh))

/-- Proposition 3.3: with the mean volume `V` of fluid that leaves per time and `ε = q / V`, the mean temperature of
the leaving fluid, the limits (3.2) and (3.3) hold with the factor `1 - ε / 2`. Conduction out through the inlets is
neglected, and there are no cold walls. -/
theorem proposition_3_3 (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hT : ∀ t > 0, ∀ z ∈ D.Op, 0 ≤ T t (D.pos z) ∧ T t (D.pos z) ≤ 1)
    (hinlet : ∀ t > 0, conductedIn D alpha T t = 0)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    (hVpos : 0 < V) :
    IsMean (carriedOut D u T) q ∧ (0 ≤ q / V ∧ q / V ≤ 1) ∧
    (∀ k > 0, q ≤ (1 - q / V / 2) * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2))) ∧
    (0 < P → q ≤ (1 - q / V / 2) * (qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2)) := by
  first
  | have hcar : IsMean (carriedOut D u T) q := by
      have h1 := hq.add ((content_mean hF).const_mul (-1))
      rw [mul_zero, add_zero] at h1
      refine h1.congr fun t ht ↦ ?_
      have h2 := heat_balance hF hCold ht
      have h3 := hinlet t ht
      show heatRate D alpha T t + -1 * (∫ x in D.Om, deriv (fun r ↦ T r x) t) = carriedOut D u T t
      linarith
    have hq0 : 0 ≤ q := IsMean.nonneg hcar fun t ht ↦ carriedOut_nonneg hF (fun r hr z hz ↦ (hT r hr z hz).1) ht
    have hqV : q ≤ V := hcar.mono hV fun t ht ↦ carriedOut_le hF (fun r hr z hz ↦ (hT r hr z hz).2) ht
    have h1 : q / V ≤ 1 := (div_le_one hVpos).2 hqV
    have h2 : (q / V) ^ 2 * V = q / V * q := by
      have h3 : q / V * V = q := by field_simp
      calc (q / V) ^ 2 * V = q / V * (q / V * V) := by ring
        _ = q / V * q := by rw [h3]
    have hfin : ∀ k > 0, q ≤ (1 - q / V / 2) * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) := fun k hk ↦
      s_finite W hh halpha hmu hF hCold hq hP hV hcar h1 rfl h2 hk
    refine ⟨hcar, ⟨div_nonneg hq0 hVpos.le, h1⟩, hfin, fun hPpos ↦ ?_⟩
    have hA := area_pos D
    refine (hfin _ (div_pos (qStar_pos halpha hmu hA hPpos) (mul_pos halpha hA))).trans ?_
    exact mul_le_mul_of_nonneg_left (s_star D hh halpha hmu hPpos) (by linarith)

/-- The remark after Proposition 3.3: conduction through the inlets is not neglected. With the mean heat `E` that
leaves with the fluid, `ε = E / V` and `η = ε² V / q`, the factor is `1 - η / 2`, and `η ≤ 1`. -/
theorem proposition_3_3_remark (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hT : ∀ t > 0, ∀ z ∈ D.Op, 0 ≤ T t (D.pos z) ∧ T t (D.pos z) ≤ 1)
    (hinlet : ∀ t > 0, conductedIn D alpha T t ≤ 0)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    (hVpos : 0 < V) {E : ℝ} (hE : IsMean (carriedOut D u T) E) :
    E ≤ q ∧ (∀ O, IsMean (carriedOutSq D u T) O → (E / V) ^ 2 * V ≤ O) ∧
    (0 < q → (E / V) ^ 2 * V / q ≤ 1 ∧
    (∀ k > 0, q ≤ (1 - (E / V) ^ 2 * V / q / 2) *
      (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2))) ∧
    (0 < P → q ≤ (1 - (E / V) ^ 2 * V / q / 2) * (qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2))) := by
  first
  | have hE0 : 0 ≤ E := IsMean.nonneg hE fun t ht ↦ carriedOut_nonneg hF (fun r hr z hz ↦ (hT r hr z hz).1) ht
    have hEV : E ≤ V := hE.mono hV fun t ht ↦ carriedOut_le hF (fun r hr z hz ↦ (hT r hr z hz).2) ht
    have hEq : E ≤ q := by
      have h1 := hq.add ((content_mean hF).const_mul (-1))
      rw [mul_zero, add_zero] at h1
      refine hE.mono h1 fun t ht ↦ ?_
      have h2 := heat_balance hF hCold ht
      have h3 := hinlet t ht
      show carriedOut D u T t ≤ heatRate D alpha T t + -1 * (∫ x in D.Om, deriv (fun r ↦ T r x) t)
      linarith
    have hEV1 : E / V ≤ 1 := (div_le_one hVpos).2 hEV
    have h2 : (E / V) ^ 2 * V = E / V * E := by
      have h3 : E / V * V = E := by field_simp
      calc (E / V) ^ 2 * V = E / V * (E / V * V) := by ring
        _ = E / V * E := by rw [h3]
    have h4 : (E / V) ^ 2 * V ≤ q := by
      rw [h2]
      exact (mul_le_of_le_one_left hE0 hEV1).trans hEq
    refine ⟨hEq, fun O hO ↦ ?_, fun hqpos ↦ ?_⟩
    · have h7 := ((hE.const_mul (2 * (E / V))).add (hV.const_mul (-(E / V) ^ 2))).mono hO fun t ht ↦ by
        have h8 := carriedOutSq_ge hF (E / V) ht
        linarith
      have h9 : 2 * (E / V) * E + -(E / V) ^ 2 * V = (E / V) ^ 2 * V := by linear_combination (-2) * h2
      exact h9.symm.le.trans h7
    have h5 : (E / V) ^ 2 * V / q ≤ 1 := (div_le_one hqpos).2 h4
    have h6 : (E / V) ^ 2 * V = (E / V) ^ 2 * V / q * q := by
      field_simp
    have hfin : ∀ k > 0, q ≤ (1 - (E / V) ^ 2 * V / q / 2) *
        (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
          + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) := fun k hk ↦
      s_finite W hh halpha hmu hF hCold hq hP hV hE h5 (h2.symm.trans h6) h6 hk
    refine ⟨h5, hfin, fun hPpos ↦ ?_⟩
    have hA := area_pos D
    refine (hfin _ (div_pos (qStar_pos halpha hmu hA hPpos) (mul_pos halpha hA))).trans ?_
    exact mul_le_mul_of_nonneg_left (s_star D hh halpha hmu hPpos) (by linarith)

end HeatLimit
