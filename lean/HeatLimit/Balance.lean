-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The two balances (Theorem 3.2, steps 2 to 4) and the average over a long time -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- The rate of change of `2 ∫ w T - (1/2) ∫ T²`. -/
noncomputable def storage (D : Device) (T : ℝ → E3 → ℝ) (ww : E3 → ℝ) (t : ℝ) : ℝ :=
  2 * (∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t) - ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t

variable {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ}

/-! ### Averages: private helpers -/

private theorem mean_congr {ff gg : ℝ → ℝ} {m1 : ℝ} (h1 : IsMean ff m1) (heq : ∀ t > 0, ff t = gg t) :
    IsMean gg m1 := by
  have hint : ∀ tau ≥ 0, EqOn ff gg (Set.uIoc 0 tau) := by
    intro tau htau x hx
    rw [uIoc_of_le htau] at hx
    exact heq x hx.1
  refine ⟨fun tau htau ↦ (intervalIntegrable_congr (hint tau htau)).mp (h1.1 tau htau), ?_⟩
  refine h1.2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with tau htau
  congr 1
  exact intervalIntegral.integral_congr_ae (ae_of_all _ (hint tau htau))

private theorem mean_add {ff gg : ℝ → ℝ} {m1 m2 : ℝ} (h1 : IsMean ff m1) (h2 : IsMean gg m2) :
    IsMean (fun t ↦ ff t + gg t) (m1 + m2) := by
  refine ⟨fun tau htau ↦ (h1.1 tau htau).add (h2.1 tau htau), ?_⟩
  refine (h1.2.add h2.2).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with tau htau
  rw [intervalIntegral.integral_add (h1.1 tau htau) (h2.1 tau htau), add_div]

private theorem mean_const_mul {ff : ℝ → ℝ} {m1 : ℝ} (cc : ℝ) (h1 : IsMean ff m1) :
    IsMean (fun t ↦ cc * ff t) (cc * m1) := by
  refine ⟨fun tau htau ↦ (h1.1 tau htau).const_mul cc, ?_⟩
  refine (h1.2.const_mul cc).congr fun tau ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem mean_const (cc : ℝ) : IsMean (fun _ ↦ cc) cc := by
  refine ⟨fun tau _ ↦ intervalIntegrable_const, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau htau
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel_left₀ _ htau.ne']

private theorem mean_mono {ff gg : ℝ → ℝ} {m1 m2 : ℝ} (h1 : IsMean ff m1) (h2 : IsMean gg m2)
    (hle : ∀ t > 0, ff t ≤ gg t) : m1 ≤ m2 := by
  refine le_of_tendsto_of_tendsto h1.2 h2.2 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with tau htau
  refine div_le_div_of_nonneg_right ?_ htau
  exact intervalIntegral.integral_mono_on_of_le_Ioo htau (h1.1 tau htau) (h2.1 tau htau) fun x hx ↦ hle x hx.1

/-- A function whose integrals stay bounded has the average 0. -/
private theorem mean_zero_of_bounded {ff : ℝ → ℝ} (hint : ∀ tau ≥ 0, IntervalIntegrable ff volume 0 tau) (K : ℝ)
    (hK : ∀ tau ≥ 0, |∫ t in (0 : ℝ)..tau, ff t| ≤ K) : IsMean ff 0 := by
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun tau : ℝ ↦ K / tau) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau htau
  rw [Real.norm_eq_abs, abs_div, abs_of_pos htau]
  exact div_le_div_of_nonneg_right (hK tau htau.le) htau.le

/-! ### Product rules: private helpers -/

private theorem divergence_smul {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y ↦ f y • F y) x = f x * divergence F x + ⟪gradient f x, F x⟫ := by
  have h1 : fderiv ℝ (fun y ↦ f y • F y) x = f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x) :=
    fderiv_fun_smul hf hF
  have hsum : F x = ∑ i : Fin 3, F x i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext j
    simp [Fin.sum_univ_three]
    fin_cases j <;> simp
  have h2 : ⟪gradient f x, F x⟫ = ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i 1) * F x i := by
    rw [inner_gradient_left]
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [h2]
  simp only [divergence, h1]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem inner_gradient_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E3) :
    ⟪gradient (fun y ↦ f y * g y) x, v⟫ = f x * ⟪gradient g x, v⟫ + g x * ⟪gradient f x, v⟫ := by
  rw [inner_gradient_left, inner_gradient_left, inner_gradient_left, fderiv_fun_mul hf hg]
  simp

private theorem gradient_differentiableAt {f : E3 → ℝ} {s : Set E3} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    {x : E3} (hx : x ∈ s) : DifferentiableAt ℝ (gradient f) x := by
  have h1 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hs.mem_nhds hx)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) x := h1.fderiv_right (by norm_num)
  have h3 : DifferentiableAt ℝ (fderiv ℝ f) x := h2.differentiableAt (by norm_num)
  exact ((InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).differentiableAt.comp x h3

private theorem weight_one : IsWeight fun _ ↦ 1 :=
  ⟨⟨0, LipschitzWith.const 1⟩, 1, fun _ ↦ by simp⟩

private theorem weight_sq {ww : E3 → ℝ} (hww : IsWeight ww) : IsWeight fun x ↦ ww x * ww x := by
  obtain ⟨⟨L, hL⟩, C, hC⟩ := hww
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨⟨Real.toNNReal (2 * C * L), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩, C * C, fun x ↦ ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    have h1 : ww x * ww x - ww y * ww y = (ww x + ww y) * (ww x - ww y) := by ring
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h2
    have h3 : |ww x + ww y| ≤ 2 * C := (abs_add_le _ _).trans (by linarith [hC x, hC y])
    rw [h1, abs_mul, mul_assoc]
    exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul (hC x) (hC x) (abs_nonneg _) hC0

private theorem weight_ae_differentiableAt (D : Device) {ww : E3 → ℝ} (hww : IsWeight ww) :
    ∀ᵐ x ∂volume.restrict D.Om, x ∈ D.Om ∧ DifferentiableAt ℝ ww x := by
  obtain ⟨⟨L, hL⟩, -⟩ := hww
  filter_upwards [ae_restrict_mem D.isOpen_Om.measurableSet, ae_restrict_of_ae hL.ae_differentiableAt] with x h1 h2
  exact ⟨h1, h2⟩

private theorem finite_Om (D : Device) : IsFiniteMeasure (volume.restrict D.Om) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.volume_Om.lt_top⟩

private theorem weight_memLp (D : Device) {ww : E3 → ℝ} (hww : IsWeight ww) :
    MemLp ww ⊤ (volume.restrict D.Om) := by
  obtain ⟨⟨L, hL⟩, C, hC⟩ := hww
  exact memLp_top_of_bound hL.continuous.aestronglyMeasurable C (ae_of_all _ hC)

private theorem gradient_memLp (D : Device) {ww : E3 → ℝ} (hww : IsWeight ww) :
    MemLp (gradient ww) ⊤ (volume.restrict D.Om) := by
  obtain ⟨⟨L, hL⟩, -⟩ := hww
  have hmeas : Measurable (gradient ww) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.measurable.comp (measurable_fderiv ℝ ww)
  refine memLp_top_of_bound hmeas.aestronglyMeasurable L (ae_of_all _ fun x ↦ ?_)
  have h1 : ‖gradient ww x‖ = ‖fderiv ℝ ww x‖ := (InnerProductSpace.toDual ℝ E3).symm.norm_map _
  rw [h1]
  exact norm_fderiv_le_of_lipschitz ℝ hL

private theorem integrable_inner_of_sq {mu : Measure E3} {F1 F2 : E3 → E3} (h1 : MemLp F1 2 mu) (h2 : MemLp F2 2 mu) :
    Integrable (fun x ↦ ⟪F1 x, F2 x⟫) mu := by
  rw [← memLp_one_iff_integrable]
  exact h1.of_bilin (fun v1 v2 ↦ ⟪v1, v2⟫) 1 h2 continuous_inner
    (ae_of_all _ fun x ↦ by simpa using nnnorm_inner_le_nnnorm (𝕜 := ℝ) (F1 x) (F2 x))

/-- The products of the temperature or the weight, the flow and the gradient of the weight have integrals. -/
private theorem integrable_products (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ ‖gradient (T t) x‖ ^ 2) D.Om ∧
    IntegrableOn (fun x ↦ ‖gradient ww x‖ ^ 2) D.Om ∧
    IntegrableOn (fun x ↦ ⟪gradient ww x, gradient (T t) x⟫) D.Om ∧
    IntegrableOn (fun x ↦ T t x * ⟪u t x, gradient ww x⟫) D.Om ∧
    IntegrableOn (fun x ↦ ww x * ⟪u t x, gradient ww x⟫) D.Om := by
  have := finite_Om D
  have hT := hR.temp_sq t ht.le
  have hu := hR.flow_sq t ht
  have hg := hR.grad_sq t ht
  have hw := weight_memLp D hww
  have hgw := gradient_memLp D hww
  have hgw2 : MemLp (gradient ww) 2 (volume.restrict D.Om) := hgw.mono_exponent le_top
  have hTg : MemLp (T t • gradient ww) 2 (volume.restrict D.Om) := hT.smul hgw
  have hwg : MemLp (ww • gradient ww) 2 (volume.restrict D.Om) := hw.smul hgw2
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg,
    (memLp_two_iff_integrable_sq_norm hgw2.aestronglyMeasurable).mp hgw2, integrable_inner_of_sq hgw2 hg, ?_, ?_⟩
  · refine (integrable_inner_of_sq hu hTg).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.smul_apply', real_inner_smul_right]
  · refine (integrable_inner_of_sq hu hwg).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.smul_apply', real_inner_smul_right]

private theorem integral_comb {mu : Measure E3} {f1 f2 f3 f4 : E3 → ℝ} (h1 : Integrable f1 mu) (h2 : Integrable f2 mu)
    (h3 : Integrable f3 mu) (h4 : Integrable f4 mu) (k1 k2 : ℝ) :
    ∫ x, (k1 * (f1 x - f2 x) - (k2 * f3 x - f4 x)) ∂mu
      = k1 * ((∫ x, f1 x ∂mu) - ∫ x, f2 x ∂mu) - (k2 * (∫ x, f3 x ∂mu) - ∫ x, f4 x ∂mu) := by
  have h12 : Integrable (fun x ↦ k1 * (f1 x - f2 x)) mu := (h1.sub h2).const_mul k1
  have h34 : Integrable (fun x ↦ k2 * f3 x - f4 x) mu := (h3.const_mul k2).sub h4
  rw [integral_sub h12 h34, integral_const_mul, integral_sub h1 h2,
    integral_sub (h3.const_mul k2) h4, integral_const_mul]

/-- The heat equation times a weight, integrated. -/
private theorem weight_identity {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {ww : E3 → ℝ}
    (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t
      = alpha * ((∫ z, ww (D.pos z) * D.normalDeriv (T t) z ∂D.surf)
          - ∫ x in D.Om, ⟪gradient ww x, gradient (T t) x⟫)
        - (1 * (∫ z, ww (D.pos z) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf)
          - ∫ x in D.Om, T t x * ⟪u t x, gradient ww x⟫) := by
  have hR := hW.regular
  obtain ⟨i1, -, e1⟩ := hR.div_grad t ht ww hww
  obtain ⟨i2, -, e2⟩ := hR.div_carried t ht ww hww
  obtain ⟨-, -, j1, j2, -⟩ := integrable_products hR hww ht
  rw [← e1, ← e2, ← integral_comb i1 j1 i2 j2]
  refine integral_congr_ae ?_
  filter_upwards [weight_ae_differentiableAt D hww] with x ⟨hx, hwx⟩
  have hTx : DifferentiableAt ℝ (T t) x :=
    ((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
  have hux : DifferentiableAt ℝ (u t) x :=
    ((hW.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
  have hgx : DifferentiableAt ℝ (gradient (T t)) x := gradient_differentiableAt D.isOpen_Om (hW.temp_smooth t ht) hx
  have hheat := hW.heat t ht x hx
  have d1 := divergence_smul hwx hgx
  have d2 := divergence_smul (hwx.fun_mul hTx) hux
  rw [hW.flow_div t ht x hx, inner_gradient_mul hwx hTx] at d2
  simp only [d1, d2]
  rw [real_inner_comm (gradient (T t) x) (u t x), real_inner_comm (gradient ww x) (u t x)] at *
  linear_combination ww x * hheat

/-- The heat equation times the temperature, integrated. -/
private theorem self_identity {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t
      = alpha * ((∫ z, T t (D.pos z) * D.normalDeriv (T t) z ∂D.surf) - ∫ x in D.Om, ‖gradient (T t) x‖ ^ 2)
        - (1 / 2 * (∫ z, T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf) - ∫ _ in D.Om, (0 : ℝ)) := by
  have hR := hW.regular
  obtain ⟨i1, -, e1⟩ := hR.div_grad_self t ht
  obtain ⟨i2, -, e2⟩ := hR.div_carried_self t ht
  obtain ⟨j1, -⟩ := integrable_products hR weight_one ht
  rw [← e1, ← e2, ← integral_comb (f4 := fun _ ↦ 0) i1 j1 i2 (integrable_zero _ _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem D.isOpen_Om.measurableSet] with x hx
  have hTx : DifferentiableAt ℝ (T t) x :=
    ((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
  have hux : DifferentiableAt ℝ (u t) x :=
    ((hW.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
  have hgx : DifferentiableAt ℝ (gradient (T t)) x := gradient_differentiableAt D.isOpen_Om (hW.temp_smooth t ht) hx
  have hheat := hW.heat t ht x hx
  have d1 := divergence_smul hTx hgx
  have d2 := divergence_smul (hTx.fun_mul hTx) hux
  rw [hW.flow_div t ht x hx, inner_gradient_mul hTx hTx] at d2
  rw [real_inner_self_eq_norm_sq] at d1
  simp only [pow_two (T t _)]
  simp only [d1, d2]
  rw [real_inner_comm (gradient (T t) x) (u t x)] at *
  linear_combination T t x * hheat

/-- The flow through the openings, weighted with the square of a weight. -/
private theorem flow_identity {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {ww : E3 → ℝ}
    (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    2 * ∫ x in D.Om, ww x * ⟪u t x, gradient ww x⟫
      = ∫ z, ww (D.pos z) * ww (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := by
  obtain ⟨-, -, e1⟩ := hW.regular.div_flow t ht _ (weight_sq hww)
  rw [← e1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [weight_ae_differentiableAt D hww] with x ⟨hx, hwx⟩
  have hux : DifferentiableAt ℝ (u t) x :=
    ((hW.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
  have d2 := divergence_smul (hwx.fun_mul hwx) hux
  rw [hW.flow_div t ht x hx, inner_gradient_mul hwx hwx] at d2
  simp only [d2]
  rw [real_inner_comm (gradient ww x) (u t x)]
  ring

/-! ### Boundary integrals: private helpers -/

/-- What the boundary conditions say at almost every point of the boundary. -/
private theorem boundary_cases {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ}
    (ht : 0 < t) : ∀ᵐ z ∂D.surf,
      (z ∈ D.G ∧ z ∉ D.Op ∧ T t (D.pos z) = 1 ∧ u t (D.pos z) = 0) ∨
      (z ∉ D.G ∧ z ∈ D.Ins ∧ D.normalDeriv (T t) z = 0 ∧ u t (D.pos z) = 0) ∨
      (z ∉ D.G ∧ z ∈ D.Cold ∧ T t (D.pos z) = 0 ∧ u t (D.pos z) = 0) ∨
      (z ∉ D.G ∧ z ∈ D.Op ∧ (T t (D.pos z) = 0 ∨ D.normalDeriv (T t) z = 0)) := by
  filter_upwards [D.covers, hW.insulated t ht, hW.outlet t ht] with z hz hins hout
  by_cases hG : z ∈ D.G
  · refine Or.inl ⟨hG, disjoint_left.mp D.disjoint_G_Op hG, ?_, hW.flow_wall t ht z (Or.inl (Or.inl hG))⟩
    rw [hW.heated t ht z hG, unitTemp, indicator_of_mem hG]
  · have hunit : unitTemp D t z = 0 := by rw [unitTemp, indicator_of_notMem hG]
    rcases hz with ((h | h) | h) | h
    · exact absurd h hG
    · exact Or.inr (Or.inl ⟨hG, h, hins h, hW.flow_wall t ht z (Or.inl (Or.inr h))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hG, h, by rw [hW.cold t ht z h, hunit], hW.flow_wall t ht z (Or.inr h)⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨hG, h, ?_⟩))
      by_cases hin : z ∈ In t
      · exact Or.inl (by rw [(hW.inlet t ht z h hin).2, hunit])
      · exact Or.inr (hout h hin).2

private theorem integrable_normalDeriv (hR : IsRegular D u T) {t : ℝ} (ht : 0 < t) :
    Integrable (D.normalDeriv (T t)) D.surf := by
  obtain ⟨-, i1, -⟩ := hR.div_grad t ht _ weight_one
  simpa only [one_mul] using i1

private theorem boundary_weight {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {ww : E3 → ℝ}
    (c : ℝ) (hG : ∀ z ∈ D.G, ww (D.pos z) = 1) (hCold : ∀ z ∈ D.Cold, ww (D.pos z) = 0)
    (hOp : ∀ z ∈ D.Op, ww (D.pos z) = c) {t : ℝ} (ht : 0 < t) :
    ∫ z, ww (D.pos z) * D.normalDeriv (T t) z ∂D.surf
      = (∫ z in D.G, D.normalDeriv (T t) z ∂D.surf) + c * ∫ z in D.Op, D.normalDeriv (T t) z ∂D.surf := by
  have hint := integrable_normalDeriv hW.regular ht
  rw [← integral_indicator D.measurable_G, ← integral_indicator D.measurable_Op, ← integral_const_mul,
    ← integral_add (hint.indicator D.measurable_G) ((hint.indicator D.measurable_Op).const_mul c)]
  refine integral_congr_ae ?_
  filter_upwards [boundary_cases hW ht] with z hz
  rcases hz with ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · rw [indicator_of_mem h1, indicator_of_notMem h2, hG z h1, one_mul, mul_zero, add_zero]
  · rw [indicator_of_notMem h1, h3, mul_zero, zero_add]
    by_cases h4 : z ∈ D.Op
    · rw [indicator_of_mem h4, h3, mul_zero]
    · rw [indicator_of_notMem h4, mul_zero]
  · rw [indicator_of_notMem h1, hCold z h2, zero_mul, zero_add]
    by_cases h4 : z ∈ D.Op
    · rw [← hOp z h4, hCold z h2, zero_mul]
    · rw [indicator_of_notMem h4, mul_zero]
  · rw [indicator_of_notMem h1, indicator_of_mem h2, hOp z h2, zero_add]

private theorem boundary_self {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ}
    (ht : 0 < t) :
    ∫ z, T t (D.pos z) * D.normalDeriv (T t) z ∂D.surf = ∫ z in D.G, D.normalDeriv (T t) z ∂D.surf := by
  rw [← integral_indicator D.measurable_G]
  refine integral_congr_ae ?_
  filter_upwards [boundary_cases hW ht] with z hz
  rcases hz with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩ | ⟨h1, -, h3 | h3⟩
  · rw [indicator_of_mem h1, h3, one_mul]
  all_goals rw [indicator_of_notMem h1, h3]; simp

/-- An integral over the boundary with the flow through it is an integral over the openings. -/
private theorem boundary_flow {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ}
    (ht : 0 < t) {f1 f2 : D.Bd → ℝ} (hf : ∀ z ∈ D.Op, f1 z = f2 z) :
    ∫ z, f1 z * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = ∫ z in D.Op, f2 z * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := by
  rw [← integral_indicator D.measurable_Op]
  refine integral_congr_ae ?_
  filter_upwards [boundary_cases hW ht] with z hz
  by_cases h4 : z ∈ D.Op
  · rw [indicator_of_mem h4, hf z h4]
  · have hu0 : u t (D.pos z) = 0 := by
      rcases hz with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
      · exact h
      · exact h
      · exact h
      · exact absurd h h4
    rw [indicator_of_notMem h4, hu0, inner_zero_left, mul_zero]

/-- As much fluid enters as leaves. -/
private theorem flow_balance {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ}
    (ht : 0 < t) : ∫ z in D.Op, ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = 0 := by
  have h1 := flow_identity hW weight_one ht
  have h2 : ∀ x : E3, gradient (fun _ : E3 ↦ (1 : ℝ)) x = 0 := fun x ↦ gradient_fun_const x 1
  rw [boundary_flow hW ht (f2 := fun _ ↦ 1) fun z _ ↦ one_mul 1] at h1
  simpa [h2] using h1.symm

/-- The weight does no work against the flow. -/
private theorem weight_flow {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {ww : E3 → ℝ}
    (hww : IsWeight ww) (c : ℝ) (hOp : ∀ z ∈ D.Op, ww (D.pos z) = c) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, ww x * ⟪u t x, gradient ww x⟫ = 0 := by
  have h1 := flow_identity hW hww ht
  rw [boundary_flow hW ht (f2 := fun _ ↦ c * c) fun z hz ↦ by rw [hOp z hz], integral_const_mul,
    flow_balance hW ht, mul_zero] at h1
  linarith

/-- The balance with a weight, (B) in the plan of the proof. -/
private theorem weight_balance {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {ww : E3 → ℝ}
    (hww : IsWeight ww) (c : ℝ) (hG : ∀ z ∈ D.G, ww (D.pos z) = 1) (hCold : ∀ z ∈ D.Cold, ww (D.pos z) = 0)
    (hOp : ∀ z ∈ D.Op, ww (D.pos z) = c) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t
      = heatRate D alpha T t + c * conductedIn D alpha T t
        - alpha * (∫ x in D.Om, ⟪gradient ww x, gradient (T t) x⟫) - c * carriedOut D u T t
        + ∫ x in D.Om, T t x * ⟪u t x, gradient ww x⟫ := by
  have h1 : ∫ z, ww (D.pos z) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = c * carriedOut D u T t := by
    rw [boundary_flow hW ht (f2 := fun z ↦ c * T t (D.pos z)) fun z hz ↦ by rw [hOp z hz], carriedOut,
      ← integral_const_mul]
    simp only [mul_assoc]
  rw [weight_identity hW hww ht, boundary_weight hW c hG hCold hOp ht, h1, heatRate, conductedIn]
  ring

/-- The weighted content of heat stays bounded, because `∫ T²` does. -/
private theorem weight_content_bounded (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ tau ≥ 0, |∫ x in D.Om, ww x * T tau x| ≤ K := by
  have := finite_Om D
  obtain ⟨-, C, hC⟩ := hww
  obtain ⟨C2, hC2⟩ := hR.bounded
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hbound : ∀ tau ≥ 0, |∫ x in D.Om, ww x * T tau x| ≤ C * ((volume.restrict D.Om).real univ + C2) := by
    intro tau htau
    have hsq : Integrable (fun x ↦ T tau x ^ 2) (volume.restrict D.Om) := (hR.temp_sq tau htau).integrable_sq
    have hdom : Integrable (fun x ↦ C * (1 + T tau x ^ 2)) (volume.restrict D.Om) :=
      ((integrable_const 1).add hsq).const_mul C
    have h1 : ‖∫ x in D.Om, ww x * T tau x‖ ≤ ∫ x in D.Om, C * (1 + T tau x ^ 2) := by
      refine norm_integral_le_of_norm_le hdom (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hC x) ?_ (abs_nonneg _) hC0
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (T tau x - 1), sq_nonneg (T tau x + 1)]
    rw [Real.norm_eq_abs, integral_const_mul, integral_add (integrable_const 1) hsq, integral_const, smul_eq_mul,
      mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hC2 tau htau]) hC0)
  exact ⟨_, (abs_nonneg _).trans (hbound 0 le_rfl), hbound⟩


theorem carriedOutSq_nonneg (hF : IsHeatFlow D alpha u T) {t : ℝ} (ht : 0 < t) : 0 ≤ carriedOutSq D u T t := by
  obtain ⟨In, hW⟩ := hF
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_mem D.measurable_Op, ae_restrict_of_ae (hW.outlet t ht)] with z hz hout
  by_cases hin : z ∈ In t
  · have hG : z ∉ D.G := fun h ↦ disjoint_left.mp D.disjoint_G_Op h hz
    have h0 : T t (D.pos z) = 0 := by rw [(hW.inlet t ht z hz hin).2, unitTemp, indicator_of_notMem hG]
    rw [h0]
    simp
  · exact mul_nonneg (sq_nonneg _) (hout hz hin).1

/-- The integrals over the region in the balances converge. -/
theorem integrable_terms (hF : IsHeatFlow D alpha u T) {ww : E3 → ℝ} (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ ‖gradient (T t) x - gradient ww x‖ ^ 2) D.Om ∧
    IntegrableOn (fun x ↦ ‖gradient ww x‖ ^ 2) D.Om ∧
    IntegrableOn (fun x ↦ (T t x - ww x) * ⟪u t x, gradient ww x⟫) D.Om := by
  obtain ⟨In, hW⟩ := hF
  obtain ⟨j1, j2, j3, j4, j5⟩ := integrable_products hW.regular hww ht
  refine ⟨?_, j2, ?_⟩
  · refine ((j1.sub (j3.const_mul 2)).add j2).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [norm_sub_sq_real, real_inner_comm]
  · refine (j4.sub j5).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring

/-- Steps 2 to 4 at one moment. The weight is 1 on `G`, 0 on the cold walls and the constant `c` at the openings.
For `c = 0` this is the identity in step 4 of the proof of Theorem 3.2. -/
theorem balance (hF : IsHeatFlow D alpha u T) {ww : E3 → ℝ} (hww : IsWeight ww) (c : ℝ)
    (hG : ∀ z ∈ D.G, ww (D.pos z) = 1) (hCold : ∀ z ∈ D.Cold, ww (D.pos z) = 0)
    (hOp : ∀ z ∈ D.Op, ww (D.pos z) = c) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t + 2 * c * conductedIn D alpha T t - 2 * c * carriedOut D u T t
        + 1 / 2 * carriedOutSq D u T t + alpha * ∫ x in D.Om, ‖gradient (T t) x - gradient ww x‖ ^ 2
      = alpha * (∫ x in D.Om, ‖gradient ww x‖ ^ 2)
        - 2 * (∫ x in D.Om, (T t x - ww x) * ⟪u t x, gradient ww x⟫) + storage D T ww t := by
  obtain ⟨In, hW⟩ := hF
  obtain ⟨j1, j2, j3, j4, j5⟩ := integrable_products hW.regular hww ht
  have hsq : ∫ x in D.Om, ‖gradient (T t) x - gradient ww x‖ ^ 2
      = (∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) - 2 * (∫ x in D.Om, ⟪gradient ww x, gradient (T t) x⟫)
        + ∫ x in D.Om, ‖gradient ww x‖ ^ 2 := by
    have j13 : IntegrableOn (fun x ↦ ‖gradient (T t) x‖ ^ 2 - 2 * ⟪gradient ww x, gradient (T t) x⟫) D.Om :=
      j1.sub (j3.const_mul 2)
    rw [← integral_const_mul, ← integral_sub j1 (j3.const_mul 2), ← integral_add j13 j2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [norm_sub_sq_real, real_inner_comm]
  have hflow : ∫ x in D.Om, (T t x - ww x) * ⟪u t x, gradient ww x⟫
      = ∫ x in D.Om, T t x * ⟪u t x, gradient ww x⟫ := by
    have h1 := weight_flow hW hww c hOp ht
    have h2 := integral_sub j4 j5
    rw [h1, sub_zero] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  have hB := weight_balance hW hww c hG hCold hOp ht
  have hA := self_identity hW ht
  rw [boundary_self hW ht, boundary_flow hW ht (f2 := fun z ↦ T t (D.pos z) ^ 2) fun z _ ↦ rfl,
    integral_zero, sub_zero] at hA
  rw [storage, hB, hA, hsq, hflow, carriedOutSq, heatRate]
  ring

/-- The balance of heat, without cold walls. -/
theorem heat_balance (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t + conductedIn D alpha T t
      = carriedOut D u T t + ∫ x in D.Om, deriv (fun r ↦ T r x) t := by
  obtain ⟨In, hW⟩ := hF
  have hB := weight_balance hW weight_one 1 (fun _ _ ↦ rfl) (fun z hz ↦ by simp [hCold] at hz) (fun _ _ ↦ rfl) ht
  have h2 : ∀ x : E3, gradient (fun _ : E3 ↦ (1 : ℝ)) x = 0 := fun x ↦ gradient_fun_const x 1
  simp only [h2, inner_zero_left, inner_zero_right, mul_zero, integral_zero, one_mul, sub_zero, add_zero] at hB
  rw [hB]
  ring

/-- The storage has the average 0, because `∫ T²` stays bounded. -/
theorem storage_mean (hF : IsHeatFlow D alpha u T) {ww : E3 → ℝ} (hww : IsWeight ww) :
    IsMean (storage D T ww) 0 := by
  obtain ⟨In, hW⟩ := hF
  have hR := hW.regular
  obtain ⟨K, hK0, hK⟩ := weight_content_bounded hR hww
  obtain ⟨C, hC⟩ := hR.bounded
  have hC0 : 0 ≤ C := (integral_nonneg fun x ↦ sq_nonneg _).trans (hC 0 le_rfl)
  have hsplit : ∀ tau ≥ 0, ∫ t in (0 : ℝ)..tau, storage D T ww t
      = 2 * ((∫ x in D.Om, ww x * T tau x) - ∫ x in D.Om, ww x * T 0 x)
        - ((∫ x in D.Om, T tau x ^ 2) - ∫ x in D.Om, T 0 x ^ 2) / 2 := by
    intro tau htau
    obtain ⟨i1, e1⟩ := hR.time_weight ww hww tau htau
    obtain ⟨i2, e2⟩ := hR.time_self tau htau
    simp only [storage]
    rw [intervalIntegral.integral_sub (i1.const_mul 2) i2, intervalIntegral.integral_const_mul, e1, e2]
  refine mean_zero_of_bounded (fun tau htau ↦ ?_) (4 * K + C) fun tau htau ↦ ?_
  · exact ((hR.time_weight ww hww tau htau).1.const_mul 2).sub (hR.time_self tau htau).1
  · rw [hsplit tau htau]
    have h1 := abs_le.mp (hK tau htau)
    have h2 := abs_le.mp (hK 0 le_rfl)
    have h3 := hC tau htau
    have h4 := hC 0 le_rfl
    have h5 : 0 ≤ ∫ x in D.Om, T tau x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    have h6 : 0 ≤ ∫ x in D.Om, T 0 x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem content_mean (hF : IsHeatFlow D alpha u T) :
    IsMean (fun t ↦ ∫ x in D.Om, deriv (fun r ↦ T r x) t) 0 := by
  obtain ⟨In, hW⟩ := hF
  have hR := hW.regular
  obtain ⟨K, hK0, hK⟩ := weight_content_bounded hR weight_one
  have hone := hR.time_weight _ weight_one
  simp only [one_mul] at hone hK
  refine mean_zero_of_bounded (fun tau htau ↦ (hone tau htau).1) (2 * K) fun tau htau ↦ ?_
  rw [(hone tau htau).2]
  have h1 := abs_le.mp (hK tau htau)
  have h2 := abs_le.mp (hK 0 le_rfl)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- From an inequality at each moment to the averages; the average of the root is at most the root of the average. -/
theorem mean_le {qq pp st : ℝ → ℝ} {q P aa bb cc : ℝ} (hq : IsMean qq q) (hP : IsMean pp P) (hst : IsMean st 0)
    (hcc : 0 ≤ cc) (hpp : ∀ t > 0, 0 ≤ pp t)
    (hle : ∀ t > 0, qq t ≤ aa + bb * pp t + cc * √(pp t) + st t) : q ≤ aa + bb * P + cc * √P := by
  have hP0 : 0 ≤ P := by
    have h0 := mean_mono (mean_const 0) hP hpp
    exact h0
  have key : ∀ r > 0, q ≤ aa + bb * P + cc * ((P / r + r) / 2) := by
    intro r hr
    have hmean : IsMean (fun t ↦ (aa + cc * r / 2) + (bb + cc / (2 * r)) * pp t + st t)
        ((aa + cc * r / 2) + (bb + cc / (2 * r)) * P + 0) :=
      mean_add (mean_add (mean_const _) (mean_const_mul _ hP)) hst
    have hbound : ∀ t > 0, qq t ≤ (aa + cc * r / 2) + (bb + cc / (2 * r)) * pp t + st t := by
      intro t ht
      have hroot : √(pp t) ≤ (pp t / r + r) / 2 := by
        have hsq : √(pp t) ^ 2 = pp t := Real.sq_sqrt (hpp t ht)
        have hdiv : pp t / r = √(pp t) ^ 2 / r := by rw [hsq]
        rw [hdiv, le_div_iff₀ two_pos, div_add' _ _ _ hr.ne', le_div_iff₀ hr]
        nlinarith [sq_nonneg (√(pp t) - r)]
      have hmul := mul_le_mul_of_nonneg_left hroot hcc
      have heq : cc * ((pp t / r + r) / 2) = cc * r / 2 + cc / (2 * r) * pp t := by
        field_simp
        ring
      have hle' := hle t ht
      rw [heq] at hmul
      linarith [add_mul bb (cc / (2 * r)) (pp t)]
    have hfin := mean_mono hq hmean hbound
    have heq : cc * ((P / r + r) / 2) = cc * r / 2 + cc / (2 * r) * P := by
      field_simp
      ring
    rw [heq]
    linarith [add_mul bb (cc / (2 * r)) P]
  rcases hP0.eq_or_lt with hzero | hpos
  · subst hzero
    rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero, add_zero]
    refine le_of_forall_pos_le_add fun eps heps ↦ ?_
    have hr : 0 < eps / (cc + 1) := by positivity
    have h1 := key _ hr
    have h2 : cc * (eps / (cc + 1)) ≤ eps := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [zero_div, zero_add, mul_zero, add_zero] at h1
    have h3 : 0 ≤ cc * (eps / (cc + 1)) := by positivity
    linarith
  · have hroot : 0 < √P := Real.sqrt_pos.mpr hpos
    have h1 := key _ hroot
    rwa [Real.div_sqrt, add_self_div_two] at h1

theorem IsMean.unique {ff : ℝ → ℝ} {m1 m2 : ℝ} (h1 : IsMean ff m1) (h2 : IsMean ff m2) : m1 = m2 := by
  exact tendsto_nhds_unique h1.2 h2.2

theorem IsMean.add {ff gg : ℝ → ℝ} {m1 m2 : ℝ} (h1 : IsMean ff m1) (h2 : IsMean gg m2) :
    IsMean (fun t ↦ ff t + gg t) (m1 + m2) := by
  exact mean_add h1 h2

theorem IsMean.const_mul {ff : ℝ → ℝ} {m1 : ℝ} (cc : ℝ) (h1 : IsMean ff m1) :
    IsMean (fun t ↦ cc * ff t) (cc * m1) := by
  exact mean_const_mul cc h1

theorem IsMean.mono {ff gg : ℝ → ℝ} {m1 m2 : ℝ} (h1 : IsMean ff m1) (h2 : IsMean gg m2)
    (hle : ∀ t > 0, ff t ≤ gg t) : m1 ≤ m2 := by
  exact mean_mono h1 h2 hle

theorem IsMean.congr {ff gg : ℝ → ℝ} {m1 : ℝ} (h1 : IsMean ff m1) (heq : ∀ t > 0, ff t = gg t) : IsMean gg m1 := by
  exact mean_congr h1 heq

end HeatLimit
