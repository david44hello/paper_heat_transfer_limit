-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
import all HeatLimit.Balance

/-! # "The start does not matter": the difference of two temperatures, its balances and averages -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ}
  {T T1 T2 : ℝ → E3 → ℝ}

/-! ### The difference of two temperatures -/

theorem gradient_sub_of_differentiableAt {ff gg : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ ff x)
    (hg : DifferentiableAt ℝ gg x) : gradient (fun y ↦ ff y - gg y) x = gradient ff x - gradient gg x := by
  unfold gradient
  rw [fderiv_fun_sub hf hg, map_sub]

theorem IsHeatFlowWith.differentiableAt (hW : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) {x : E3}
    (hx : x ∈ D.Om) : DifferentiableAt ℝ (T t) x :=
  ((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)

theorem gradient_diff (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2) {t : ℝ}
    (ht : 0 < t) {x : E3} (hx : x ∈ D.Om) :
    gradient (fun y ↦ T1 t y - T2 t y) x = gradient (T1 t) x - gradient (T2 t) x :=
  gradient_sub_of_differentiableAt (h1.differentiableAt ht hx) (h2.differentiableAt ht hx)

/-- The normal derivative of the difference. -/
theorem normalDeriv_diff (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2) {t : ℝ}
    (ht : 0 < t) : ∀ᵐ z ∂D.surf,
      D.normalDeriv (fun y ↦ T1 t y - T2 t y) z = D.normalDeriv (T1 t) z - D.normalDeriv (T2 t) z := by
  filter_upwards [D.inward, h1.regular.normal_limit t ht, h2.regular.normal_limit t ht] with z hin ⟨d1, hd1⟩ ⟨d2, hd2⟩
  have e1 : D.normalDeriv (T1 t) z = d1 := hd1.limUnder_eq
  have e2 : D.normalDeriv (T2 t) z = d2 := hd2.limUnder_eq
  rw [e1, e2]
  refine Tendsto.limUnder_eq ((hd1.sub hd2).congr' ?_)
  filter_upwards [hin] with s hs
  rw [gradient_diff h1 h2 ht hs, inner_sub_left]

/-- The difference of two temperatures for the same flow and the same boundary values is a temperature with the
boundary values 0. -/
theorem IsHeatFlowWith.diff (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2)
    (hreg : IsRegular D u fun t x ↦ T1 t x - T2 t x) :
    IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) fun t x ↦ T1 t x - T2 t x where
  toIsFlow := h1.toIsFlow
  temp_smooth t ht := (h1.temp_smooth t ht).sub (h2.temp_smooth t ht)
  temp_cont t ht := (h1.temp_cont t ht).sub (h2.temp_cont t ht)
  temp_time t ht x hx := (h1.temp_time t ht x hx).sub (h2.temp_time t ht x hx)
  heat t ht x hx := by
    have g1 := gradient_differentiableAt D.isOpen_Om (h1.temp_smooth t ht) hx
    have g2 := gradient_differentiableAt D.isOpen_Om (h2.temp_smooth t ht) hx
    have e1 : deriv (fun r ↦ T1 r x - T2 r x) t = deriv (fun r ↦ T1 r x) t - deriv (fun r ↦ T2 r x) t :=
      deriv_fun_sub (h1.temp_time t ht x hx) (h2.temp_time t ht x hx)
    have e2 : gradient (fun y ↦ T1 t y - T2 t y) =ᶠ[𝓝 x] fun y ↦ gradient (T1 t) y - gradient (T2 t) y := by
      filter_upwards [D.isOpen_Om.mem_nhds hx] with y hy using gradient_diff h1 h2 ht hy
    have e3 : divergence (gradient fun y ↦ T1 t y - T2 t y) x
        = divergence (gradient (T1 t)) x - divergence (gradient (T2 t)) x := by
      unfold divergence
      rw [e2.fderiv_eq, fderiv_fun_sub g1 g2, ← Finset.sum_sub_distrib]
      rfl
    rw [e1, e3, gradient_diff h1 h2 ht hx, inner_sub_right]
    linear_combination h1.heat t ht x hx - h2.heat t ht x hx
  heated t ht z hz := by simp only [h1.heated t ht z hz, h2.heated t ht z hz, sub_self]
  insulated t ht := by
    filter_upwards [normalDeriv_diff h1 h2 ht, h1.insulated t ht, h2.insulated t ht] with z e1 e2 e3 hz
    rw [e1, e2 hz, e3 hz, sub_zero]
  cold t ht z hz := by simp only [h1.cold t ht z hz, h2.cold t ht z hz, sub_self]
  inlet t ht z hz hin := ⟨(h1.inlet t ht z hz hin).1, by
    simp only [(h1.inlet t ht z hz hin).2, (h2.inlet t ht z hz hin).2, sub_self]⟩
  outlet t ht := by
    filter_upwards [normalDeriv_diff h1 h2 ht, h1.outlet t ht, h2.outlet t ht] with z e1 e2 e3 hz hin
    exact ⟨(e2 hz hin).1, by rw [e1, (e2 hz hin).2, (e3 hz hin).2, sub_zero]⟩
  regular := hreg

/-- The heat of the difference. -/
theorem heatRate_diff (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2) {t : ℝ}
    (ht : 0 < t) :
    heatRate D alpha (fun t x ↦ T1 t x - T2 t x) t = heatRate D alpha T1 t - heatRate D alpha T2 t := by
  unfold heatRate
  rw [← mul_sub, ← integral_sub (integrable_normalDeriv h1.regular ht).integrableOn
    (integrable_normalDeriv h2.regular ht).integrableOn]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (normalDeriv_diff h1 h2 ht))

/-! ### The balances of the difference -/

/-- The heat equation times a weight, integrated, for general temperatures at the boundary. -/
theorem weight_identity_with (hW : IsHeatFlowWith D alpha u In Tb T) {ww : E3 → ℝ} (hww : IsWeight ww) {t : ℝ}
    (ht : 0 < t) :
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
  have hTx : DifferentiableAt ℝ (T t) x := hW.differentiableAt ht hx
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

/-- The heat equation times the temperature, integrated, for general temperatures at the boundary. -/
theorem self_identity_with (hW : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) :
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
  have hTx : DifferentiableAt ℝ (T t) x := hW.differentiableAt ht hx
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

/-- What the boundary conditions say at almost every point of the boundary, if the boundary values are 0. -/
theorem boundary_cases_zero (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂D.surf,
      (z ∈ D.G ∧ T t (D.pos z) = 0 ∧ u t (D.pos z) = 0) ∨
      (z ∈ D.Ins ∧ D.normalDeriv (T t) z = 0 ∧ u t (D.pos z) = 0) ∨
      (z ∈ D.Cold ∧ T t (D.pos z) = 0 ∧ u t (D.pos z) = 0) ∨
      (z ∈ D.Op ∧ (T t (D.pos z) = 0 ∨ D.normalDeriv (T t) z = 0 ∧ 0 ≤ ⟪u t (D.pos z), D.normal z⟫)) := by
  filter_upwards [D.covers, hW.insulated t ht, hW.outlet t ht] with z hz hins hout
  rcases hz with ((h | h) | h) | h
  · exact Or.inl ⟨h, hW.heated t ht z h, hW.flow_wall t ht z (Or.inl (Or.inl h))⟩
  · exact Or.inr (Or.inl ⟨h, hins h, hW.flow_wall t ht z (Or.inl (Or.inr h))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, hW.cold t ht z h, hW.flow_wall t ht z (Or.inr h)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
    by_cases hin : z ∈ In t
    · exact Or.inl (hW.inlet t ht z h hin).2
    · exact Or.inr ⟨(hout h hin).2, (hout h hin).1⟩

/-- Step 1: the energy of the difference. -/
theorem self_le (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t ≤ -(alpha * ∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) := by
  have hb := boundary_cases_zero hW ht
  have e1 : ∫ z, T t (D.pos z) * D.normalDeriv (T t) z ∂D.surf = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb] with z hz
    rcases hz with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h | ⟨h, -⟩⟩ <;> simp [h]
  have e2 : 0 ≤ ∫ z, T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hb] with z hz
    rcases hz with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h | ⟨-, h⟩⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exact mul_nonneg (sq_nonneg _) h
  rw [self_identity_with hW ht, e1, integral_zero]
  linarith

/-- Step 2: the balance with a weight that is 1 on `G` and 0 on the cold walls and at the openings. -/
theorem weight_balance_zero (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) {ww : E3 → ℝ} (hww : IsWeight ww)
    (hG : ∀ z ∈ D.G, ww (D.pos z) = 1) (hCold : ∀ z ∈ D.Cold, ww (D.pos z) = 0)
    (hOp : ∀ z ∈ D.Op, ww (D.pos z) = 0) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t - ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t
      = alpha * (∫ x in D.Om, ⟪gradient ww x, gradient (T t) x⟫) - ∫ x in D.Om, T t x * ⟪u t x, gradient ww x⟫ := by
  have hb := boundary_cases_zero hW ht
  have e1 : ∫ z, ww (D.pos z) * D.normalDeriv (T t) z ∂D.surf = ∫ z in D.G, D.normalDeriv (T t) z ∂D.surf := by
    rw [← integral_indicator D.measurable_G]
    refine integral_congr_ae ?_
    filter_upwards [hb] with z hz
    by_cases h1 : z ∈ D.G
    · rw [indicator_of_mem h1, hG z h1, one_mul]
    · rw [indicator_of_notMem h1]
      rcases hz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h1
      · rw [h, mul_zero]
      · rw [hCold z h, zero_mul]
      · rw [hOp z h, zero_mul]
  have e2 : ∫ z, ww (D.pos z) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb] with z hz
    rcases hz with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [hOp z h]
  rw [weight_identity_with hW hww ht, e1, e2, heatRate]
  ring

/-- The products in the balance with a weight have integrals. -/
theorem integrable_flow_product (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ ‖gradient (T t) x‖ ^ 2) D.Om ∧ IntegrableOn (fun x ↦ T t x * ⟪u t x, gradient ww x⟫) D.Om :=
  ⟨(integrable_products hR hww ht).1, (integrable_products hR hww ht).2.2.2.1⟩

/-- The inequality of Cauchy and Schwarz for the conduction. -/
theorem conduction_le (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) {t : ℝ} (ht : 0 < t) :
    |∫ x in D.Om, ⟪gradient ww x, gradient (T t) x⟫|
      ≤ √(∫ x in D.Om, ‖gradient ww x‖ ^ 2) * √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) := by
  have := finite_Om D
  have hg := hR.grad_sq t ht
  have hw2 : MemLp (gradient ww) 2 (volume.restrict D.Om) := (gradient_memLp D hww).mono_exponent le_top
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict D.Om) hconj
    (f := fun x ↦ ‖gradient ww x‖) (g := fun x ↦ ‖gradient (T t) x‖)
    (ae_of_all _ fun x ↦ norm_nonneg _) (ae_of_all _ fun x ↦ norm_nonneg _)
    (by rw [h2]; exact hw2.norm) (by rw [h2]; exact hg.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at key
  refine le_trans ?_ key
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw2.norm.integrable_mul hg.norm) (ae_of_all _ fun x ↦ ?_)
  exact norm_inner_le_norm (𝕜 := ℝ) (gradient ww x) (gradient (T t) x)

/-! ### Averages -/

theorem weight_mean (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) :
    IsMean (fun t ↦ ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t) 0 := by
  obtain ⟨K, hK0, hK⟩ := weight_content_bounded hR hww
  refine mean_zero_of_bounded (fun tau htau ↦ (hR.time_weight ww hww tau htau).1) (2 * K) fun tau htau ↦ ?_
  rw [(hR.time_weight ww hww tau htau).2]
  have h1 := abs_le.mp (hK tau htau)
  have h2 := abs_le.mp (hK 0 le_rfl)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem self_mean (hR : IsRegular D u T) :
    IsMean (fun t ↦ ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t) 0 := by
  obtain ⟨C, hC⟩ := hR.bounded
  refine mean_zero_of_bounded (fun tau htau ↦ (hR.time_self tau htau).1) C fun tau htau ↦ ?_
  rw [(hR.time_self tau htau).2]
  have h3 := hC tau htau
  have h4 := hC 0 le_rfl
  have h5 : 0 ≤ ∫ x in D.Om, T tau x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have h6 : 0 ≤ ∫ x in D.Om, T 0 x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- The elementary inequality of step 4. -/
theorem roots_le {aa pp rr : ℝ} (haa : 0 ≤ aa) (hpp : 0 ≤ pp) (hrr : 0 < rr) :
    √aa + √aa * √pp ≤ aa / rr + rr / 2 * (1 + pp) := by
  have e1 := Real.sq_sqrt haa
  have e2 := Real.sq_sqrt hpp
  set xx := √aa
  set yy := √pp
  rw [← e1, ← e2]
  have h1 : 0 ≤ (xx - rr) ^ 2 / (2 * rr) := by positivity
  have h2 : 0 ≤ (xx - rr * yy) ^ 2 / (2 * rr) := by positivity
  have h3 : xx ^ 2 / rr + rr / 2 * (1 + yy ^ 2) - (xx + xx * yy)
      = (xx - rr) ^ 2 / (2 * rr) + (xx - rr * yy) ^ 2 / (2 * rr) := by
    field_simp
    ring
  linarith

/-- Step 4: if the flux of the difference is bounded by its gradient and the dissipation, its average is 0. -/
theorem mean_eq_zero_of_bound (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) (halpha : 0 < alpha) {mu P q : ℝ}
    (hmu : 0 < mu) {ww : E3 → ℝ} (hww : IsWeight ww) (hq : IsMean (heatRate D alpha T) q)
    (hP : IsMean (powerRate D mu u) P) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t > 0, |heatRate D alpha T t - ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t|
      ≤ C * (√(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2)
        + √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) * √(∫ x in D.Om, strainSq (u t) x))) : q = 0 := by
  have hS := weight_mean hW.regular hww
  have hR := self_mean hW.regular
  have hconst : ∀ cc : ℝ, IsMean (fun _ ↦ cc) cc := mean_const
  have key : ∀ rr > 0, |q| ≤ rr * (C / 2 * (1 + P / (2 * mu))) := by
    intro rr hrr
    have hbd : ∀ t > 0, |heatRate D alpha T t - ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t|
        ≤ -(C / (alpha * rr)) * (∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t)
          + (rr * C / 2 + rr * C / (4 * mu) * powerRate D mu u t) := by
      intro t ht
      refine (hbound t ht).trans ?_
      have haa : 0 ≤ ∫ x in D.Om, ‖gradient (T t) x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
      have hpp : 0 ≤ ∫ x in D.Om, strainSq (u t) x := integral_nonneg fun x ↦ strainSq_nonneg _ x
      have h1 := mul_le_mul_of_nonneg_left (roots_le haa hpp hrr) hC
      have h2 := mul_le_mul_of_nonneg_left (self_le hW ht) (show 0 ≤ C / (alpha * rr) by positivity)
      have h3 : C / (alpha * rr) * -(alpha * ∫ x in D.Om, ‖gradient (T t) x‖ ^ 2)
          = -(C * ((∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) / rr)) := by
        field_simp
      have h4 : rr * C / (4 * mu) * powerRate D mu u t = C * (rr / 2 * ∫ x in D.Om, strainSq (u t) x) := by
        rw [powerRate]
        field_simp
        ring
      rw [h3] at h2
      rw [h4]
      nlinarith
    have hright := (hR.const_mul (-(C / (alpha * rr)))).add ((hconst (rr * C / 2)).add
      (hP.const_mul (rr * C / (4 * mu))))
    have hval : -(C / (alpha * rr)) * 0 + (rr * C / 2 + rr * C / (4 * mu) * P)
        = rr * (C / 2 * (1 + P / (2 * mu))) := by
      field_simp
      ring
    rw [hval] at hright
    rw [abs_le]
    constructor
    · have h1 := (hq.const_mul (-1)).mono (hS.const_mul (-1) |>.add hright) fun t ht ↦ by
        have := (abs_le.mp (hbd t ht)).1
        linarith
      linarith
    · have h1 := hq.mono (hS.add hright) fun t ht ↦ by
        have := (abs_le.mp (hbd t ht)).2
        linarith
      linarith
  have hlim : Tendsto (fun rr : ℝ ↦ rr * (C / 2 * (1 + P / (2 * mu)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun rr : ℝ ↦ rr * (C / 2 * (1 + P / (2 * mu))) := by fun_prop
    have h0 := hc.tendsto 0
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h0 : |q| ≤ 0 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with rr hrr using key rr hrr)
  exact abs_nonpos_iff.mp h0

end HeatLimit
