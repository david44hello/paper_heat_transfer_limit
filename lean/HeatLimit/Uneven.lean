-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Compare
public import HeatLimit.Mass

/-! # Corollary 6.3: uneven temperatures, two fluids -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ}
  {T T' T'' : ℝ → E3 → ℝ} {q q' q'' P c1 c2 : ℝ}

private lemma not_mem_G_of_mem_Cold_union_Op (D : Device) {z : D.Bd} (hz : z ∈ D.Cold ∪ D.Op) :
    z ∉ D.G := by
  rcases hz with hc | ho
  · exact disjoint_right.mp D.disjoint_G_Cold hc
  · exact disjoint_right.mp D.disjoint_G_Op ho

private lemma unitTemp_of_mem_G (D : Device) (t : ℝ) {z : D.Bd} (hz : z ∈ D.G) :
    unitTemp D t z = 1 :=
  indicator_of_mem hz _

private lemma unitTemp_of_not_mem_G (D : Device) (t : ℝ) {z : D.Bd} (hz : z ∉ D.G) :
    unitTemp D t z = 0 :=
  indicator_of_notMem hz _

private lemma topTemp_of_mem_G (D : Device) (Tb : ℝ → D.Bd → ℝ) (t : ℝ) {z : D.Bd} (hz : z ∈ D.G) :
    topTemp D Tb t z = 1 := by
  simp [topTemp, hz]

private lemma topTemp_of_not_mem_G (D : Device) (Tb : ℝ → D.Bd → ℝ) (t : ℝ) {z : D.Bd} (hz : z ∉ D.G) :
    topTemp D Tb t z = Tb t z := by
  simp [topTemp, hz]

private lemma uneven_T_le_T' (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) :
    ∀ t > 0, ∀ x ∈ D.Om, T t x ≤ T' t x := by
  have hdiff : IsDifference D alpha u In (fun t x ↦ T' t x - T t x) := by
    refine H.flow.difference H.flow' H.regular' ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D hz
    rw [topTemp_of_not_mem_G D Tb t hnotG]
  have hnn := hdiff.nonneg H.flow.toIsFlow halpha
    (by
      intro t ht z hz
      rw [H.flow'.heated t ht z hz, H.flow.heated t ht z hz, topTemp_of_mem_G D Tb t hz]
      linarith [(H.range t ht z).2])
    (by
      intro x hx
      rw [H.start' x hx, sub_self])
  intro t ht x hx
  linarith [hnn t ht x hx]

private lemma uneven_T''_le_T' (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) :
    ∀ t > 0, ∀ x ∈ D.Om, T'' t x ≤ T' t x := by
  have hdiff : IsDifference D alpha u In (fun t x ↦ T' t x - T'' t x) := by
    refine H.flow''.difference H.flow' H.regular'' ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D hz
    rw [unitTemp_of_not_mem_G D t hnotG, topTemp_of_not_mem_G D Tb t hnotG]
    exact (H.range t ht z).1
  have hnn := hdiff.nonneg H.flow.toIsFlow halpha
    (by
      intro t ht z hz
      rw [H.flow'.heated t ht z hz, H.flow''.heated t ht z hz,
        topTemp_of_mem_G D Tb t hz, unitTemp_of_mem_G D t hz, sub_self])
    (by
      intro x hx
      rw [H.start' x hx, H.start'' x hx, sub_self])
  intro t ht x hx
  linarith [hnn t ht x hx]

private lemma weight_one_uneven : IsWeight (fun _ : E3 ↦ (1 : ℝ)) :=
  ⟨⟨0, LipschitzWith.const 1⟩, ⟨1, fun _ ↦ by norm_num⟩⟩

private lemma integrable_normalDeriv_of_regular {D : Device} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ}
    (hR : IsRegular D u T) {t : ℝ} (ht : 0 < t) :
    Integrable (D.normalDeriv (T t)) D.surf := by
  have hd := (hR.div_grad t ht _ weight_one_uneven).2.1
  simpa only [one_mul] using hd

private lemma uneven_q'_le_q'' (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha)
    (hq' : IsMean (heatRate D alpha T') q') (hq'' : IsMean (heatRate D alpha T'') q'') :
    q' ≤ q'' := by
  refine hq'.mono hq'' ?_
  intro t ht
  have hle := uneven_T''_le_T' H halpha t ht
  have hnd := H.flow''.normalDeriv_le H.flow' ht hle
  have hae : ∀ᵐ z ∂D.surf.restrict D.G, D.normalDeriv (T' t) z ≤ D.normalDeriv (T'' t) z := by
    rw [ae_restrict_iff' D.measurable_G]
    filter_upwards [hnd] with z hz hzG
    apply hz (Or.inl (Or.inl hzG))
    rw [H.flow''.heated t ht z hzG, H.flow'.heated t ht z hzG,
      unitTemp_of_mem_G D t hzG, topTemp_of_mem_G D Tb t hzG]
  have hint' : IntegrableOn (D.normalDeriv (T' t)) D.G D.surf :=
    (integrable_normalDeriv_of_regular H.flow'.regular ht).integrableOn
  have hint'' : IntegrableOn (D.normalDeriv (T'' t)) D.G D.surf :=
    (integrable_normalDeriv_of_regular H.flow''.regular ht).integrableOn
  have hint_le : ∫ z in D.G, D.normalDeriv (T' t) z ∂D.surf ≤ ∫ z in D.G, D.normalDeriv (T'' t) z ∂D.surf :=
    integral_mono_ae hint' hint'' hae
  exact mul_le_mul_of_nonneg_left hint_le halpha.le

private lemma divergence_smul_uneven {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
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

private lemma heat_balance_general {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd}
    {Tb : ℝ → D.Bd → ℝ} {T : ℝ → E3 → ℝ} (hW : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, deriv (fun r ↦ T r x) t =
      heatRate D alpha T t + alpha * (∫ z in D.Gᶜ, D.normalDeriv (T t) z ∂D.surf)
        - ∫ z, T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := by
  have hdg := hW.regular.div_grad t ht _ weight_one_uneven
  have hdc := hW.regular.div_carried t ht _ weight_one_uneven
  have hdg1 : (fun x : E3 ↦ (1 : ℝ) • gradient (T t) x) = gradient (T t) := by ext; simp
  have hdc1 : (fun x : E3 ↦ ((1 : ℝ) * T t x) • u t x) = fun x ↦ T t x • u t x := by ext; simp
  have hint_lap : IntegrableOn (divergence (gradient (T t))) D.Om := by
    simpa only [hdg1] using hdg.1
  have hint_conv_div : IntegrableOn (divergence (fun x ↦ T t x • u t x)) D.Om := by
    simpa only [hdc1] using hdc.1
  have hconv_eq : ∀ x ∈ D.Om, divergence (fun y ↦ T t y • u t y) x = ⟪u t x, gradient (T t) x⟫ := by
    intro x hx
    have hdT : DifferentiableAt ℝ (T t) x :=
      ((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
    have hdu : DifferentiableAt ℝ (u t) x :=
      ((hW.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num)
    rw [divergence_smul_uneven hdT hdu, hW.flow_div t ht x hx, mul_zero, zero_add, real_inner_comm]
  have hdt_eq : ∀ x ∈ D.Om, deriv (fun r ↦ T r x) t =
      alpha * divergence (gradient (T t)) x - divergence (fun y ↦ T t y • u t y) x := by
    intro x hx
    have hh := hW.heat t ht x hx
    rw [hconv_eq x hx]
    linarith
  have hint_sub : IntegrableOn (fun x ↦ alpha * divergence (gradient (T t)) x -
      divergence (fun y ↦ T t y • u t y) x) D.Om :=
    (hint_lap.const_mul alpha).sub hint_conv_div
  have hint_eq : ∫ x in D.Om, deriv (fun r ↦ T r x) t =
      alpha * (∫ x in D.Om, divergence (gradient (T t)) x) -
        ∫ x in D.Om, divergence (fun y ↦ T t y • u t y) x := by
    rw [setIntegral_congr_fun D.isOpen_Om.measurableSet hdt_eq,
      integral_sub (hint_lap.const_mul alpha) hint_conv_div, integral_const_mul]
  have hdg_int : ∫ x in D.Om, divergence (gradient (T t)) x = ∫ z, D.normalDeriv (T t) z ∂D.surf := by
    have := hdg.2.2
    simpa only [hdg1, one_mul] using this
  have hdc_int : ∫ x in D.Om, divergence (fun x ↦ T t x • u t x) x =
      ∫ z, T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := by
    have := hdc.2.2
    simpa only [hdc1, one_mul] using this
  have hint_nd := integrable_normalDeriv_of_regular hW.regular ht
  have hsplit := integral_add_compl D.measurable_G hint_nd
  rw [hint_eq, hdg_int, hdc_int, ← hsplit, heatRate]
  ring

private lemma content_mean_general {D : Device} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ}
    (hR : IsRegular D u T) :
    IsMean (fun t ↦ ∫ x in D.Om, deriv (fun r ↦ T r x) t) 0 := by
  have hfin : IsFiniteMeasure (volume.restrict D.Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.volume_Om.lt_top⟩
  obtain ⟨C, hC⟩ := hR.bounded
  have hbound : ∃ K : ℝ, ∀ tau ≥ 0, |∫ x in D.Om, T tau x| ≤ K := by
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t ≥ 0, ∫ x in D.Om, T t x ^ 2 ≤ C0 :=
      ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
    refine ⟨C0 + ∫ _ in D.Om, (1 : ℝ), fun tau htau ↦ ?_⟩
    have hT2 : IntegrableOn (fun x ↦ T tau x ^ 2) D.Om := (hR.temp_sq tau htau).integrable_sq
    have hT1 : IntegrableOn (T tau) D.Om := (hR.temp_sq tau htau).integrable one_le_two
    have h1_int : IntegrableOn (fun _ : E3 ↦ (1 : ℝ)) D.Om := integrableOn_const D.volume_Om
    have habs : |∫ x in D.Om, T tau x| ≤ ∫ x in D.Om, |T tau x| := abs_integral_le_integral_abs
    have hle_pt : ∀ x, |T tau x| ≤ T tau x ^ 2 + 1 := fun x ↦ by
      nlinarith [sq_abs (T tau x), sq_nonneg (|T tau x| - 1)]
    have hint_le : ∫ x in D.Om, |T tau x| ≤ ∫ x in D.Om, (T tau x ^ 2 + 1) :=
      integral_mono hT1.abs (hT2.add h1_int) hle_pt
    rw [integral_add hT2 h1_int] at hint_le
    linarith [hC0.2 tau htau]
  obtain ⟨K, hK⟩ := hbound
  have htw := hR.time_weight _ weight_one_uneven
  refine ⟨fun tau htau ↦ ?_, ?_⟩
  · simpa only [one_mul] using (htw tau htau).1
  · have hlim : Tendsto (fun tau : ℝ ↦ (2 * K) / tau) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau htau
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htau]
    refine div_le_div_of_nonneg_right ?_ htau.le
    have heq := (htw tau htau.le).2
    simp only [one_mul] at heq
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hK tau htau.le, hK 0 le_rfl])

private lemma uneven_q_le_q' (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha)
    (hq : IsMean (heatRate D alpha T) q) (hq' : IsMean (heatRate D alpha T') q') :
    q ≤ q' := by
  have hm := content_mean_general H.flow.regular
  have hm' := content_mean_general H.flow'.regular
  have hq_sub : IsMean (fun t ↦ heatRate D alpha T t - ∫ x in D.Om, deriv (fun r ↦ T r x) t) q := by
    have := hq.add (hm.const_mul (-1))
    simpa [sub_eq_add_neg] using this
  have hq'_sub : IsMean (fun t ↦ heatRate D alpha T' t - ∫ x in D.Om, deriv (fun r ↦ T' r x) t) q' := by
    have := hq'.add (hm'.const_mul (-1))
    simpa [sub_eq_add_neg] using this
  refine hq_sub.mono hq'_sub ?_
  intro t ht
  have hbal := heat_balance_general H.flow ht
  have hbal' := heat_balance_general H.flow' ht
  have hle_Om := uneven_T_le_T' H halpha t ht
  have hnd := H.flow.normalDeriv_le H.flow' ht hle_Om
  have hae_compl : ∀ᵐ z ∂D.surf.restrict D.Gᶜ, D.normalDeriv (T' t) z ≤ D.normalDeriv (T t) z := by
    rw [ae_restrict_iff' D.measurable_G.compl]
    filter_upwards [D.covers, hnd, H.flow.insulated t ht, H.flow'.insulated t ht,
      H.flow.outlet t ht, H.flow'.outlet t ht] with z hcov hz hins hins' hout hout' hznotG
    rcases hcov with ((hG | hIns) | hCold) | hOp
    · exact absurd hG hznotG
    · rw [hins' hIns, hins hIns]
    · apply hz (Or.inl (Or.inr hCold))
      rw [H.flow.cold t ht z hCold, H.flow'.cold t ht z hCold, topTemp_of_not_mem_G D Tb t hznotG]
    · by_cases hin : z ∈ In t
      · apply hz (Or.inr hOp)
        rw [(H.flow.inlet t ht z hOp hin).2, (H.flow'.inlet t ht z hOp hin).2,
          topTemp_of_not_mem_G D Tb t hznotG]
      · rw [(hout' hOp hin).2, (hout hOp hin).2]
  have hint_nd := integrable_normalDeriv_of_regular H.flow.regular ht
  have hint_nd' := integrable_normalDeriv_of_regular H.flow'.regular ht
  have hle_compl : ∫ z in D.Gᶜ, D.normalDeriv (T' t) z ∂D.surf ≤
      ∫ z in D.Gᶜ, D.normalDeriv (T t) z ∂D.surf :=
    integral_mono_ae hint_nd'.integrableOn hint_nd.integrableOn hae_compl
  have hint_fl : Integrable (fun z ↦ T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫) D.surf := by
    simpa only [one_mul] using (H.flow.regular.div_carried t ht _ weight_one_uneven).2.1
  have hint_fl' : Integrable (fun z ↦ T' t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫) D.surf := by
    simpa only [one_mul] using (H.flow'.regular.div_carried t ht _ weight_one_uneven).2.1
  have hae_fl : ∀ᵐ z ∂D.surf,
      T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ≤ T' t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ := by
    filter_upwards [D.covers, D.inward, H.flow.regular.trace t ht, H.flow'.regular.trace t ht,
      H.flow.outlet t ht] with z hcov hinw htr htr' hout
    rcases hcov with ((hG | hIns) | hCold) | hOp
    · rw [H.flow.flow_wall t ht z (Or.inl (Or.inl hG)), inner_zero_left, mul_zero, mul_zero]
    · rw [H.flow.flow_wall t ht z (Or.inl (Or.inr hIns)), inner_zero_left, mul_zero, mul_zero]
    · rw [H.flow.flow_wall t ht z (Or.inr hCold), inner_zero_left, mul_zero, mul_zero]
    · by_cases hin : z ∈ In t
      · have hznotG : z ∉ D.G := disjoint_right.mp D.disjoint_G_Op hOp
        rw [(H.flow.inlet t ht z hOp hin).2, (H.flow'.inlet t ht z hOp hin).2,
          topTemp_of_not_mem_G D Tb t hznotG]
      · have hu_nn := (hout hOp hin).1
        have hT_le : T t (D.pos z) ≤ T' t (D.pos z) := by
          refine le_of_tendsto_of_tendsto (htr (Or.inr hOp)) (htr' (Or.inr hOp)) ?_
          filter_upwards [hinw] with s hs
          exact hle_Om _ hs
        exact mul_le_mul_of_nonneg_right hT_le hu_nn
  have hle_fl : ∫ z, T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf ≤
      ∫ z, T' t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf :=
    integral_mono_ae hint_fl hint_fl' hae_fl
  have halpha_compl : alpha * (∫ z in D.Gᶜ, D.normalDeriv (T' t) z ∂D.surf) ≤
      alpha * (∫ z in D.Gᶜ, D.normalDeriv (T t) z ∂D.surf) :=
    mul_le_mul_of_nonneg_left hle_compl halpha.le
  linarith

/-- The heat that `G` gives off is the largest for `T''`. -/
theorem UnevenCase.heat_le (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha)
    (hq : IsMean (heatRate D alpha T) q) (hq' : IsMean (heatRate D alpha T') q')
    (hq'' : IsMean (heatRate D alpha T'') q'') : q ≤ q' ∧ q' ≤ q'' :=
  ⟨uneven_q_le_q' H halpha hq hq', uneven_q'_le_q'' H halpha hq' hq''⟩

theorem UnevenCase.range'' (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) :
    ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T'' t x ∧ T'' t x ≤ 1 := by
  have hd0 : IsDifference D alpha u In (fun t x ↦ 1 * T'' t x + 0) := by
    refine H.flow''.difference_const 1 0 H.regular0 ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D hz
    rw [unitTemp_of_not_mem_G D t hnotG]
    norm_num
  have hnn0 := hd0.nonneg H.flow''.toIsFlow halpha
    (by
      intro t ht z hz
      rw [H.flow''.heated t ht z hz, unitTemp_of_mem_G D t hz]
      norm_num)
    (by
      intro x hx
      rw [H.start'' x hx]
      linarith [(H.start x hx).1])
  have hd1 : IsDifference D alpha u In (fun t x ↦ (-1) * T'' t x + 1) := by
    refine H.flow''.difference_const (-1) 1 H.regular1 ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D hz
    rw [unitTemp_of_not_mem_G D t hnotG]
    norm_num
  have hnn1 := hd1.nonneg H.flow''.toIsFlow halpha
    (by
      intro t ht z hz
      rw [H.flow''.heated t ht z hz, unitTemp_of_mem_G D t hz]
      norm_num)
    (by
      intro x hx
      rw [H.start'' x hx]
      linarith [(H.start x hx).2])
  intro t ht x hx
  exact ⟨by linarith [hnn0 t ht x hx], by linarith [hnn1 t ht x hx]⟩

/-- Corollary 6.3 (a): the limits of Theorems 3.2, 4.1, 5.1 and 5.2 hold for uneven temperatures. -/
theorem corollary_6_3_a (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) (hmu : 0 < mu) (hh : 0 < h)
    (hq : IsMean (heatRate D alpha T) q) (hq' : IsMean (heatRate D alpha T') q')
    (hq'' : IsMean (heatRate D alpha T'') q'') (hP : IsMean (powerRate D mu u) P) : LimitsHold D alpha mu h q P := by
  have hle : q ≤ q'' := by
    have h12 := H.heat_le halpha hq hq' hq''
    exact h12.1.trans h12.2
  have hF'' : IsHeatFlow D alpha u T'' := ⟨In, H.flow''⟩
  have hT'' : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T'' t x ∧ T'' t x ≤ 1 := H.range'' halpha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W k hk
    exact hle.trans (theorem_3_2_finite W hh halpha hmu hF'' hq'' hP hk)
  · intro W hPpos
    exact hle.trans (theorem_3_2 W hh halpha hmu hF'' hq'' hP hPpos)
  · intro W c1 c2 hc1 hc2 hc1' hc2'
    refine ⟨?_, ?_⟩
    · intro k hk
      exact hle.trans (theorem_4_1_finite W hh halpha hmu hF'' hT'' hq'' hP hc1 hc2 hc1' hc2' hk)
    · intro hPpos
      exact hle.trans (theorem_4_1 W hh halpha hmu hF'' hT'' hq'' hP hc1 hc2 hc1' hc2' hPpos)
  · intro R hR W
    exact ⟨fun k hk hS ↦ hle.trans (theorem_5_1_finite hR W hh halpha hmu hF'' hq'' hP hk hS),
      fun hPpos lam hlam hS ↦ hle.trans (theorem_5_1 hR W hh halpha hmu hF'' hq'' hP hPpos hlam hS)⟩
  · intro rho hW hrho W hheight c1 c2 hc1 hc2 hc1' hc2'
    have H52 : JointCase D alpha mu rho h c1 c2 W u T'' q'' P :=
      ⟨halpha, hmu, hrho, hh, hheight, hF'', fun _ ↦ hT'', hq'', hP, hc1, hc2, hc1', hc2'⟩
    exact ⟨fun p hp ↦ hle.trans (H52.bound hp), fun hPpos ↦ hle.trans (theorem_5_2 H52 hPpos)⟩

private noncomputable def solBadSet (Sol : Device) : Set Sol.Bd :=
  toMeasurable Sol.surf {z : Sol.Bd | ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), Sol.pos z - s • Sol.normal z ∈ Sol.Om}

private lemma solBadSet_measure_zero (Sol : Device) : Sol.surf (solBadSet Sol) = 0 := by
  rw [solBadSet, measure_toMeasurable]
  exact ae_iff.mp Sol.inward

private lemma ae_not_mem_solBadSet (Sol : Device) : ∀ᵐ z ∂Sol.surf, z ∉ solBadSet Sol := by
  rw [ae_iff]
  have hset : {a : Sol.Bd | ¬a ∉ solBadSet Sol} = solBadSet Sol := by
    ext z; simp
  rw [hset]
  exact solBadSet_measure_zero Sol

/-- The solid device with both faces `G` and `Cold` joined into `G` (minus a null set where `inward` fails),
so that `IsDifference.energy` keeps the boundary terms on both faces. -/
private noncomputable def solBoth (Sol : Device) (hOp : Sol.Op = ∅) (hCold_fin : Sol.surf Sol.Cold ≠ ⊤) : Device :=
  { Sol with
    G := (Sol.G ∪ Sol.Cold) \ solBadSet Sol
    inward_heated := fun z hz ↦ by
      have hsub := subset_toMeasurable Sol.surf
        {z : Sol.Bd | ¬ ∀ᶠ s in 𝓝[>] (0 : ℝ), Sol.pos z - s • Sol.normal z ∈ Sol.Om}
      exact Classical.not_not.mp fun hnot ↦ hz.2 (hsub hnot)
    Ins := Sol.Ins \ Sol.Cold
    Cold := ∅
    Op := ∅
    measurable_G := (Sol.measurable_G.union Sol.measurable_Cold).diff (measurableSet_toMeasurable _ _)
    measurable_Ins := Sol.measurable_Ins.diff Sol.measurable_Cold
    measurable_Cold := MeasurableSet.empty
    measurable_Op := MeasurableSet.empty
    disjoint_G_Ins := by
      rw [Set.disjoint_left]
      intro z hzG hzIns
      rcases hzG.1 with hG | hC
      · exact Set.disjoint_left.mp Sol.disjoint_G_Ins hG hzIns.1
      · exact hzIns.2 hC
    disjoint_G_Cold := disjoint_empty _
    disjoint_G_Op := disjoint_empty _
    disjoint_Ins_Cold := disjoint_empty _
    disjoint_Ins_Op := disjoint_empty _
    disjoint_Cold_Op := disjoint_empty _
    covers := by
      filter_upwards [Sol.covers, ae_not_mem_solBadSet Sol] with z hcov hzN
      rcases hcov with ((hG | hIns) | hC) | hOpZ
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inl hG, hzN⟩))
      · by_cases hC : z ∈ Sol.Cold
        · exact Or.inl (Or.inl (Or.inl ⟨Or.inr hC, hzN⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hIns, hC⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inr hC, hzN⟩))
      · rw [hOp] at hOpZ; exact hOpZ.elim
    area_ne_top := by
      have hle : Sol.surf ((Sol.G ∪ Sol.Cold) \ solBadSet Sol) ≤ Sol.surf Sol.G + Sol.surf Sol.Cold :=
        (measure_mono diff_subset).trans (measure_union_le Sol.G Sol.Cold)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨Sol.area_ne_top, hCold_fin⟩) hle
    area_ne_zero := by
      intro hzero
      have hsub : Sol.G ⊆ ((Sol.G ∪ Sol.Cold) \ solBadSet Sol) ∪ solBadSet Sol := by
        intro z hz
        by_cases hbad : z ∈ solBadSet Sol
        · exact Or.inr hbad
        · exact Or.inl ⟨Or.inl hz, hbad⟩
      have hle : Sol.surf Sol.G ≤ Sol.surf ((Sol.G ∪ Sol.Cold) \ solBadSet Sol) + Sol.surf (solBadSet Sol) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      rw [hzero, solBadSet_measure_zero Sol, add_zero, nonpos_iff_eq_zero] at hle
      exact Sol.area_ne_zero hle }

private lemma solid_energy {Sol : Device} {alphaS : ℝ} {TS : ℝ → E3 → ℝ}
    (hSol : IsHeatFlowWith Sol alphaS (fun _ _ ↦ 0) (fun _ ↦ ∅) (fun t z ↦ TS t (Sol.pos z)) TS)
    (hOp : Sol.Op = ∅) (hCold_fin : Sol.surf Sol.Cold ≠ ⊤) (halphaS : 0 < alphaS) (aa bb : ℝ)
    (hreg : IsRegularNeg Sol (fun _ _ ↦ 0) (fun t x ↦ aa * TS t x + bb)) {t : ℝ} (ht : 0 < t) :
    ∫ x in Sol.Om, min (aa * TS t x + bb) 0 * deriv (fun r ↦ aa * TS r x + bb) t
      ≤ alphaS * ((∫ z in Sol.G, min (aa * TS t (Sol.pos z) + bb) 0 *
            Sol.normalDeriv (fun x ↦ aa * TS t x + bb) z ∂Sol.surf) +
          ∫ z in Sol.Cold, min (aa * TS t (Sol.pos z) + bb) 0 *
            Sol.normalDeriv (fun x ↦ aa * TS t x + bb) z ∂Sol.surf) := by
  let SB := solBoth Sol hOp hCold_fin
  let w : ℝ → E3 → ℝ := fun r x ↦ aa * TS r x + bb
  let Sset : Set Sol.Bd := (Sol.G ∪ Sol.Cold) \ solBadSet Sol
  have hSset_meas : MeasurableSet Sset :=
    (Sol.measurable_G.union Sol.measurable_Cold).diff (measurableSet_toMeasurable _ _)
  have hSol' := hSol.affine aa bb
  have huSB : IsFlow SB (fun _ _ ↦ 0) :=
    { flow_smooth := hSol.flow_smooth
      flow_cont := fun _ _ ↦ continuousOn_const
      flow_div := hSol.flow_div
      flow_wall := fun _ _ _ _ ↦ rfl }
  have hregSB : IsRegularNeg SB (fun _ _ ↦ 0) w :=
    { div_grad := hreg.div_grad
      div_flow := hreg.div_flow
      value_sq := hreg.value_sq
      grad_sq := hreg.grad_sq
      time := hreg.time }
  have hdSB : IsDifference SB alphaS (fun _ _ ↦ 0) (fun _ ↦ ∅) w :=
    { smooth := hSol'.temp_smooth
      heat := hSol'.heat
      insulated := fun t' ht' ↦ by
        have hins : ∀ᵐ z ∂Sol.surf, z ∈ Sol.Ins → Sol.normalDeriv (w t') z = 0 :=
          hSol'.insulated t' ht'
        have hins' : ∀ᵐ z ∂Sol.surf, z ∈ Sol.Ins \ Sol.Cold → Sol.normalDeriv (w t') z = 0 := by
          filter_upwards [hins] with z hz hmem
          exact hz hmem.1
        exact hins'
      cold := fun _ _ _ hz ↦ hz.elim
      inlet := fun _ _ _ hz ↦ hz.elim
      outlet := fun _ _ ↦ Eventually.of_forall fun _ hz ↦ hz.elim
      regular := hregSB }
  have he : ∫ x in Sol.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t ≤
      alphaS * ∫ z in Sset, min (w t (Sol.pos z)) 0 * Sol.normalDeriv (w t) z ∂Sol.surf :=
    hdSB.energy huSB halphaS ht
  have hint : Integrable (fun z ↦ min (w t (Sol.pos z)) 0 * Sol.normalDeriv (w t) z) Sol.surf :=
    (hreg.div_grad t ht).2.1
  have hbd_eq : ∫ z in Sset, min (w t (Sol.pos z)) 0 * Sol.normalDeriv (w t) z ∂Sol.surf =
      (∫ z in Sol.G, min (w t (Sol.pos z)) 0 * Sol.normalDeriv (w t) z ∂Sol.surf) +
        ∫ z in Sol.Cold, min (w t (Sol.pos z)) 0 * Sol.normalDeriv (w t) z ∂Sol.surf := by
    rw [← integral_indicator hSset_meas,
      ← integral_indicator Sol.measurable_G,
      ← integral_indicator Sol.measurable_Cold,
      ← integral_add (hint.indicator Sol.measurable_G) (hint.indicator Sol.measurable_Cold)]
    refine integral_congr_ae ?_
    filter_upwards [ae_not_mem_solBadSet Sol] with z hzN
    by_cases hG : z ∈ Sol.G
    · have hnotC : z ∉ Sol.Cold := Set.disjoint_left.mp Sol.disjoint_G_Cold hG
      have hboth : z ∈ Sset := ⟨Or.inl hG, hzN⟩
      rw [indicator_of_mem hboth, indicator_of_mem hG, indicator_of_notMem hnotC, add_zero]
    · by_cases hC : z ∈ Sol.Cold
      · have hboth : z ∈ Sset := ⟨Or.inr hC, hzN⟩
        rw [indicator_of_mem hboth, indicator_of_notMem hG, indicator_of_mem hC, zero_add]
      · have hnotboth : z ∉ Sset := fun h ↦ h.1.elim hG hC
        rw [indicator_of_notMem hnotboth, indicator_of_notMem hG, indicator_of_notMem hC, add_zero]
  rwa [hbd_eq] at he

private lemma boundary_le_of_Om {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd}
    {Tb : ℝ → D.Bd → ℝ} {T : ℝ → E3 → ℝ} (hF : IsHeatFlowWith D alpha u In Tb T)
    (hOm : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1) :
    ∀ t > 0, ∀ z ∈ D.G, 0 ≤ T t (D.pos z) ∧ T t (D.pos z) ≤ 1 := by
  intro t ht z hz
  have hcont := hF.temp_cont t ht
  have hmem : D.pos z ∈ D.Om ∪ D.heatedPlace := Or.inr ⟨z, hz, rfl⟩
  have hpath : Continuous (fun s : ℝ ↦ D.pos z - s • D.normal z) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hp0 : D.pos z - (0 : ℝ) • D.normal z = D.pos z := by simp
  have hinw := D.inward_heated z hz
  have htend_pt : Tendsto (fun s : ℝ ↦ D.pos z - s • D.normal z) (𝓝[>] 0)
      (𝓝[D.Om ∪ D.heatedPlace] (D.pos z)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := hpath.tendsto 0
      rw [hp0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hinw] with s hs
      exact Or.inl hs
  have htend_T : Tendsto (fun s : ℝ ↦ T t (D.pos z - s • D.normal z)) (𝓝[>] 0) (𝓝 (T t (D.pos z))) :=
    (hcont.continuousWithinAt hmem).tendsto.comp htend_pt
  refine ⟨ge_of_tendsto htend_T ?_, le_of_tendsto htend_T ?_⟩
  · filter_upwards [hinw] with s hs
    exact (hOm t ht _ hs).1
  · filter_upwards [hinw] with s hs
    exact (hOm t ht _ hs).2

private lemma twoFluids_affine_nonneg {D1 D2 Sol : Device} {alpha1 alpha2 alphaS cap1 cap2 capS : ℝ}
    {u1 u2 : ℝ → E3 → E3} {In1 : ℝ → Set D1.Bd} {In2 : ℝ → Set D2.Bd} {T1 T2 TS : ℝ → E3 → ℝ}
    (H : TwoFluids D1 D2 Sol alpha1 alpha2 alphaS cap1 cap2 capS u1 u2 In1 In2 T1 T2 TS)
    (aa bb : ℝ) (hb0 : 0 ≤ bb) (hab : 0 ≤ aa + bb)
    (hstart1 : ∀ x ∈ D1.Om, 0 ≤ aa * T1 0 x + bb)
    (hstart2 : ∀ x ∈ D2.Om, 0 ≤ aa * T2 0 x + bb)
    (hstartS : ∀ x ∈ Sol.Om, 0 ≤ aa * TS 0 x + bb)
    (hreg1 : IsRegularNeg D1 u1 fun t x ↦ aa * T1 t x + bb)
    (hreg2 : IsRegularNeg D2 u2 fun t x ↦ aa * T2 t x + bb)
    (hregS : IsRegularNeg Sol (fun _ _ ↦ 0) fun t x ↦ aa * TS t x + bb) :
    (∀ t > 0, ∀ x ∈ D1.Om, 0 ≤ aa * T1 t x + bb) ∧
    (∀ t > 0, ∀ x ∈ D2.Om, 0 ≤ aa * T2 t x + bb) := by
  let w1 : ℝ → E3 → ℝ := fun t x ↦ aa * T1 t x + bb
  let w2 : ℝ → E3 → ℝ := fun t x ↦ aa * T2 t x + bb
  let wS : ℝ → E3 → ℝ := fun t x ↦ aa * TS t x + bb
  have hd1 : IsDifference D1 alpha1 u1 In1 w1 := by
    refine H.flow1.difference_const aa bb hreg1 ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D1 hz
    rw [indicator_of_notMem hnotG, mul_zero, zero_add]
    exact hb0
  have hd2 : IsDifference D2 alpha2 u2 In2 w2 := by
    refine H.flow2.difference_const aa bb hreg2 ?_
    intro t ht z hz
    have hnotG := not_mem_G_of_mem_Cold_union_Op D2 hz
    simp only [hnotG, ↓reduceIte, mul_one]
    exact hab
  have hCold_fin : Sol.surf Sol.Cold ≠ ⊤ := by
    have h1 : (Sol.surf.restrict Sol.Cold) Set.univ = (D2.surf.restrict D2.G) (H.map2 ⁻¹' Set.univ) := by
      rw [← H.measurePreserving2.map_eq, Measure.map_apply H.measurePreserving2.measurable MeasurableSet.univ]
    simp only [Measure.restrict_apply_univ, preimage_univ] at h1
    rw [h1]
    exact D2.area_ne_top
  have he1 : ∀ t > 0, ∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t ≤
      alpha1 * ∫ z in D1.G, min (w1 t (D1.pos z)) 0 * D1.normalDeriv (w1 t) z ∂D1.surf :=
    fun t ht ↦ hd1.energy H.flow1.toIsFlow H.alpha1_pos ht
  have he2 : ∀ t > 0, ∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t ≤
      alpha2 * ∫ z in D2.G, min (w2 t (D2.pos z)) 0 * D2.normalDeriv (w2 t) z ∂D2.surf :=
    fun t ht ↦ hd2.energy H.flow2.toIsFlow H.alpha2_pos ht
  have heS : ∀ t > 0, ∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t ≤
      alphaS * ((∫ z in Sol.G, min (wS t (Sol.pos z)) 0 * Sol.normalDeriv (wS t) z ∂Sol.surf) +
        ∫ z in Sol.Cold, min (wS t (Sol.pos z)) 0 * Sol.normalDeriv (wS t) z ∂Sol.surf) :=
    fun t ht ↦ solid_energy H.solid H.open_solid hCold_fin H.alphaS_pos aa bb hregS ht
  have hcancel : ∀ t > 0,
      cap1 * (alpha1 * ∫ z in D1.G, min (w1 t (D1.pos z)) 0 * D1.normalDeriv (w1 t) z ∂D1.surf) +
      cap2 * (alpha2 * ∫ z in D2.G, min (w2 t (D2.pos z)) 0 * D2.normalDeriv (w2 t) z ∂D2.surf) +
      capS * (alphaS * ((∫ z in Sol.G, min (wS t (Sol.pos z)) 0 * Sol.normalDeriv (wS t) z ∂Sol.surf) +
        ∫ z in Sol.Cold, min (wS t (Sol.pos z)) 0 * Sol.normalDeriv (wS t) z ∂Sol.surf)) = 0 := by
    intro t ht
    have hnd1 := H.flow1.normalDeriv_affine aa bb ht
    have hndS := H.solid.normalDeriv_affine aa bb ht
    have hnd2 := H.flow2.normalDeriv_affine aa bb ht
    -- Face 1 cancellation
    have hint_S1 : Integrable (fun y ↦ min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y)
        (Sol.surf.restrict Sol.G) :=
      (hregS.div_grad t ht).2.1.integrableOn
    have haesm1 : AEStronglyMeasurable (fun y ↦ min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y)
        (Measure.map H.map1 (D1.surf.restrict D1.G)) := by
      rw [H.measurePreserving1.map_eq]
      exact hint_S1.aestronglyMeasurable
    have hmap1_eq : ∫ y in Sol.G, min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y ∂Sol.surf =
        ∫ z in D1.G, min (wS t (Sol.pos (H.map1 z))) 0 * Sol.normalDeriv (wS t) (H.map1 z) ∂D1.surf := by
      change ∫ y, _ ∂(Sol.surf.restrict Sol.G) = ∫ z, _ ∂(D1.surf.restrict D1.G)
      rw [← H.measurePreserving1.map_eq]
      exact integral_map H.measurePreserving1.measurable.aemeasurable haesm1
    have hndS_map1 : ∀ᵐ z ∂D1.surf.restrict D1.G,
        Sol.normalDeriv (wS t) (H.map1 z) = aa * Sol.normalDeriv (TS t) (H.map1 z) := by
      have hae_G : ∀ᵐ y ∂Sol.surf.restrict Sol.G, Sol.normalDeriv (wS t) y = aa * Sol.normalDeriv (TS t) y :=
        ae_restrict_of_ae hndS
      exact H.measurePreserving1.quasiMeasurePreserving.ae hae_G
    have hcongr1 : ∫ z in D1.G,
        capS * alphaS * (min (wS t (Sol.pos (H.map1 z))) 0 * Sol.normalDeriv (wS t) (H.map1 z)) ∂D1.surf =
        ∫ z in D1.G, -(cap1 * alpha1 * (min (w1 t (D1.pos z)) 0 * D1.normalDeriv (w1 t) z)) ∂D1.surf := by
      refine integral_congr_ae ?_
      have hnd1_G : ∀ᵐ z ∂D1.surf.restrict D1.G, D1.normalDeriv (w1 t) z = aa * D1.normalDeriv (T1 t) z :=
        ae_restrict_of_ae hnd1
      filter_upwards [ae_restrict_mem D1.measurable_G, hnd1_G, hndS_map1, ae_restrict_of_ae (H.flux1 t ht)]
        with z hzG hw1z hwSz hfl
      have hpos := (H.pos1 z hzG).1
      have htemp := H.temp1 t ht z hzG
      have hflux := hfl hzG
      have hmw : wS t (Sol.pos (H.map1 z)) = w1 t (D1.pos z) := by
        simp only [wS, w1, hpos, htemp]
      rw [hmw, hw1z, hwSz]
      calc capS * alphaS * (min (w1 t (D1.pos z)) 0 * (aa * Sol.normalDeriv (TS t) (H.map1 z)))
          = -(min (w1 t (D1.pos z)) 0 * aa * -(capS * alphaS * Sol.normalDeriv (TS t) (H.map1 z))) := by ring
        _ = -(min (w1 t (D1.pos z)) 0 * aa * (cap1 * alpha1 * D1.normalDeriv (T1 t) z)) := by rw [← hflux]
        _ = -(cap1 * alpha1 * (min (w1 t (D1.pos z)) 0 * (aa * D1.normalDeriv (T1 t) z))) := by ring
    have hface1 : cap1 * alpha1 * (∫ z in D1.G, min (w1 t (D1.pos z)) 0 * D1.normalDeriv (w1 t) z ∂D1.surf) +
        capS * alphaS * (∫ y in Sol.G, min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y ∂Sol.surf) = 0 := by
      rw [hmap1_eq, ← integral_const_mul, ← integral_const_mul, hcongr1, integral_neg, add_neg_cancel]
    -- Face 2 cancellation
    have hint_S2 : Integrable (fun y ↦ min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y)
        (Sol.surf.restrict Sol.Cold) :=
      (hregS.div_grad t ht).2.1.integrableOn
    have haesm2 : AEStronglyMeasurable (fun y ↦ min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y)
        (Measure.map H.map2 (D2.surf.restrict D2.G)) := by
      rw [H.measurePreserving2.map_eq]
      exact hint_S2.aestronglyMeasurable
    have hmap2_eq : ∫ y in Sol.Cold, min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y ∂Sol.surf =
        ∫ z in D2.G, min (wS t (Sol.pos (H.map2 z))) 0 * Sol.normalDeriv (wS t) (H.map2 z) ∂D2.surf := by
      change ∫ y, _ ∂(Sol.surf.restrict Sol.Cold) = ∫ z, _ ∂(D2.surf.restrict D2.G)
      rw [← H.measurePreserving2.map_eq]
      exact integral_map H.measurePreserving2.measurable.aemeasurable haesm2
    have hndS_map2 : ∀ᵐ z ∂D2.surf.restrict D2.G,
        Sol.normalDeriv (wS t) (H.map2 z) = aa * Sol.normalDeriv (TS t) (H.map2 z) := by
      have hae_Cold : ∀ᵐ y ∂Sol.surf.restrict Sol.Cold, Sol.normalDeriv (wS t) y = aa * Sol.normalDeriv (TS t) y :=
        ae_restrict_of_ae hndS
      exact H.measurePreserving2.quasiMeasurePreserving.ae hae_Cold
    have hcongr2 : ∫ z in D2.G,
        capS * alphaS * (min (wS t (Sol.pos (H.map2 z))) 0 * Sol.normalDeriv (wS t) (H.map2 z)) ∂D2.surf =
        ∫ z in D2.G, -(cap2 * alpha2 * (min (w2 t (D2.pos z)) 0 * D2.normalDeriv (w2 t) z)) ∂D2.surf := by
      refine integral_congr_ae ?_
      have hnd2_G : ∀ᵐ z ∂D2.surf.restrict D2.G, D2.normalDeriv (w2 t) z = aa * D2.normalDeriv (T2 t) z :=
        ae_restrict_of_ae hnd2
      filter_upwards [ae_restrict_mem D2.measurable_G, hnd2_G, hndS_map2, ae_restrict_of_ae (H.flux2 t ht)]
        with z hzG hw2z hwSz hfl
      have hpos := (H.pos2 z hzG).1
      have htemp := H.temp2 t ht z hzG
      have hflux := hfl hzG
      have hmw : wS t (Sol.pos (H.map2 z)) = w2 t (D2.pos z) := by
        simp only [wS, w2, hpos, htemp]
      rw [hmw, hw2z, hwSz]
      calc capS * alphaS * (min (w2 t (D2.pos z)) 0 * (aa * Sol.normalDeriv (TS t) (H.map2 z)))
          = -(min (w2 t (D2.pos z)) 0 * aa * -(capS * alphaS * Sol.normalDeriv (TS t) (H.map2 z))) := by ring
        _ = -(min (w2 t (D2.pos z)) 0 * aa * (cap2 * alpha2 * D2.normalDeriv (T2 t) z)) := by rw [← hflux]
        _ = -(cap2 * alpha2 * (min (w2 t (D2.pos z)) 0 * (aa * D2.normalDeriv (T2 t) z))) := by ring
    have hface2 : cap2 * alpha2 * (∫ z in D2.G, min (w2 t (D2.pos z)) 0 * D2.normalDeriv (w2 t) z ∂D2.surf) +
        capS * alphaS * (∫ y in Sol.Cold, min (wS t (Sol.pos y)) 0 * Sol.normalDeriv (wS t) y ∂Sol.surf) = 0 := by
      rw [hmap2_eq, ← integral_const_mul, ← integral_const_mul, hcongr2, integral_neg, add_neg_cancel]
    linarith
  have hsum_le : ∀ t > 0,
      cap1 * (∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t) +
      cap2 * (∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t) +
      capS * (∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t) ≤ 0 := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left (he1 t ht) H.cap1_pos.le
    have h2 := mul_le_mul_of_nonneg_left (he2 t ht) H.cap2_pos.le
    have hS := mul_le_mul_of_nonneg_left (heS t ht) H.capS_pos.le
    linarith [hcancel t ht]
  have hzero1 : ∀ x ∈ D1.Om, min (w1 0 x) 0 ^ 2 = 0 := fun x hx ↦ by
    rw [min_eq_right (hstart1 x hx)]; norm_num
  have hzero2 : ∀ x ∈ D2.Om, min (w2 0 x) 0 ^ 2 = 0 := fun x hx ↦ by
    rw [min_eq_right (hstart2 x hx)]; norm_num
  have hzeroS : ∀ x ∈ Sol.Om, min (wS 0 x) 0 ^ 2 = 0 := fun x hx ↦ by
    rw [min_eq_right (hstartS x hx)]; norm_num
  have hint0_1 : ∫ x in D1.Om, min (w1 0 x) 0 ^ 2 = 0 := by
    rw [setIntegral_congr_fun D1.isOpen_Om.measurableSet hzero1, integral_zero]
  have hint0_2 : ∫ x in D2.Om, min (w2 0 x) 0 ^ 2 = 0 := by
    rw [setIntegral_congr_fun D2.isOpen_Om.measurableSet hzero2, integral_zero]
  have hint0_S : ∫ x in Sol.Om, min (wS 0 x) 0 ^ 2 = 0 := by
    rw [setIntegral_congr_fun Sol.isOpen_Om.measurableSet hzeroS, integral_zero]
  have hE_le : ∀ tau > 0,
      cap1 * (∫ x in D1.Om, min (w1 tau x) 0 ^ 2) +
      cap2 * (∫ x in D2.Om, min (w2 tau x) 0 ^ 2) +
      capS * (∫ x in Sol.Om, min (wS tau x) 0 ^ 2) ≤ 0 := by
    intro tau htau
    have ht1 := hreg1.time tau htau.le
    have ht2 := hreg2.time tau htau.le
    have htS := hregS.time tau htau.le
    have hi1 : IntervalIntegrable
        (fun t ↦ cap1 * ∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t) volume 0 tau :=
      ht1.1.smul cap1
    have hi2 : IntervalIntegrable
        (fun t ↦ cap2 * ∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t) volume 0 tau :=
      ht2.1.smul cap2
    have hiS : IntervalIntegrable
        (fun t ↦ capS * ∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t) volume 0 tau :=
      htS.1.smul capS
    have hint_nonpos : ∫ t in (0 : ℝ)..tau,
        (cap1 * (∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t) +
          cap2 * (∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t) +
          capS * (∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le htau.le]
      refine integral_nonpos_of_ae ?_
      change ∀ᵐ t ∂volume.restrict (Ioc 0 tau), _ ≤ (0 : ℝ)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hsum_le t ht.1
    have hsplit : ∫ t in (0 : ℝ)..tau,
        (cap1 * (∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t) +
          cap2 * (∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t) +
          capS * (∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t)) =
        cap1 * (∫ t in (0 : ℝ)..tau, ∫ x in D1.Om, min (w1 t x) 0 * deriv (fun r ↦ w1 r x) t) +
          cap2 * (∫ t in (0 : ℝ)..tau, ∫ x in D2.Om, min (w2 t x) 0 * deriv (fun r ↦ w2 r x) t) +
          capS * (∫ t in (0 : ℝ)..tau, ∫ x in Sol.Om, min (wS t x) 0 * deriv (fun r ↦ wS r x) t) := by
      rw [intervalIntegral.integral_add (hi1.add hi2) hiS,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit, ht1.2, ht2.2, htS.2, hint0_1, hint0_2, hint0_S] at hint_nonpos
    linarith
  have hpointwise : ∀ (D : Device) (w : ℝ → E3 → ℝ),
      (∀ t > 0, ContinuousOn (w t) D.Om) →
      (∀ t > 0, IntegrableOn (fun x ↦ min (w t x) 0 ^ 2) D.Om) →
      (∀ t > 0, ∫ x in D.Om, min (w t x) 0 ^ 2 ≤ 0) →
      ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ w t x := by
    intro D w hw_cont hw_int hw_le t ht x hx
    have hnn : ∀ y, 0 ≤ min (w t y) 0 ^ 2 := fun y ↦ sq_nonneg _
    have hint_nn : 0 ≤ ∫ y in D.Om, min (w t y) 0 ^ 2 := integral_nonneg hnn
    have hint_eq0 : ∫ y in D.Om, min (w t y) 0 ^ 2 = 0 := le_antisymm (hw_le t ht) hint_nn
    have hae0 : ∀ᵐ y ∂volume.restrict D.Om, min (w t y) 0 ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (hw_int t ht)).mp hint_eq0
    by_contra hlt
    push_neg at hlt
    have hcont_at : ContinuousAt (fun y ↦ min (w t y) 0 ^ 2) x := by
      have hcw : ContinuousAt (w t) x := (hw_cont t ht).continuousAt (D.isOpen_Om.mem_nhds hx)
      exact (hcw.min continuousAt_const).pow 2
    have hpos_x : 0 < min (w t x) 0 ^ 2 := by
      rw [min_eq_left hlt.le]
      exact sq_pos_of_ne_zero hlt.ne
    have hev_pos : ∀ᶠ y in 𝓝 x, 0 < min (w t y) 0 ^ 2 :=
      hcont_at.eventually (lt_mem_nhds hpos_x)
    obtain ⟨r, hr, hball_Om, hball_pos⟩ : ∃ r > 0, Metric.ball x r ⊆ D.Om ∧
        ∀ y ∈ Metric.ball x r, 0 < min (w t y) 0 ^ 2 := by
      have hev := Filter.Eventually.and (D.isOpen_Om.eventually_mem hx) hev_pos
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hsub⟩ := hev
      exact ⟨r, hr, fun y hy ↦ (hsub hy).1, fun y hy ↦ (hsub hy).2⟩
    have hvol_pos : 0 < volume (Metric.ball x r) :=
      Metric.measure_ball_pos volume x hr
    have hae_vol : ∀ᵐ y ∂volume, y ∉ Metric.ball x r := by
      have hae_Om : ∀ᵐ y ∂volume, y ∈ D.Om → min (w t y) 0 ^ 2 = 0 :=
        (ae_restrict_iff' D.isOpen_Om.measurableSet).mp hae0
      filter_upwards [hae_Om] with y hy hy_ball
      exact (hball_pos y hy_ball).ne' (hy (hball_Om hy_ball))
    have hball_zero : volume (Metric.ball x r) = 0 := by
      have hset : {y : E3 | ¬ y ∉ Metric.ball x r} = Metric.ball x r := by
        ext y; simp
      rw [← hset, ← ae_iff]
      exact hae_vol
    exact hvol_pos.ne' hball_zero
  have hint_nn1 : ∀ t > 0, 0 ≤ ∫ x in D1.Om, min (w1 t x) 0 ^ 2 := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hint_nn2 : ∀ t > 0, 0 ≤ ∫ x in D2.Om, min (w2 t x) 0 ^ 2 := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hint_nnS : ∀ t > 0, 0 ≤ ∫ x in Sol.Om, min (wS t x) 0 ^ 2 := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hw1_le : ∀ t > 0, ∫ x in D1.Om, min (w1 t x) 0 ^ 2 ≤ 0 := by
    intro t ht
    have hE := hE_le t ht
    have h2 := mul_nonneg H.cap2_pos.le (hint_nn2 t ht)
    have hS := mul_nonneg H.capS_pos.le (hint_nnS t ht)
    have h1 : cap1 * ∫ x in D1.Om, min (w1 t x) 0 ^ 2 ≤ 0 := by linarith
    by_contra hpos
    push_neg at hpos
    linarith [mul_pos H.cap1_pos hpos]
  have hw2_le : ∀ t > 0, ∫ x in D2.Om, min (w2 t x) 0 ^ 2 ≤ 0 := by
    intro t ht
    have hE := hE_le t ht
    have h1 := mul_nonneg H.cap1_pos.le (hint_nn1 t ht)
    have hS := mul_nonneg H.capS_pos.le (hint_nnS t ht)
    have h2 : cap2 * ∫ x in D2.Om, min (w2 t x) 0 ^ 2 ≤ 0 := by linarith
    by_contra hpos
    push_neg at hpos
    linarith [mul_pos H.cap2_pos hpos]
  refine ⟨hpointwise D1 w1 (fun t ht ↦ ((H.flow1.affine aa bb).temp_smooth t ht).continuousOn)
      (fun t ht ↦ hreg1.value_sq t ht.le) hw1_le,
    hpointwise D2 w2 (fun t ht ↦ ((H.flow2.affine aa bb).temp_smooth t ht).continuousOn)
      (fun t ht ↦ hreg2.value_sq t ht.le) hw2_le⟩

/-- The maximum principle for both fluids and the wall together: all temperatures lie between the two entering ones. -/
theorem TwoFluids.range {D1 D2 Sol : Device} {alpha1 alpha2 alphaS cap1 cap2 capS : ℝ} {u1 u2 : ℝ → E3 → E3}
    {In1 : ℝ → Set D1.Bd} {In2 : ℝ → Set D2.Bd} {T1 T2 TS : ℝ → E3 → ℝ}
    (H : TwoFluids D1 D2 Sol alpha1 alpha2 alphaS cap1 cap2 capS u1 u2 In1 In2 T1 T2 TS) :
    (∀ t > 0, ∀ x ∈ D1.Om, 0 ≤ T1 t x ∧ T1 t x ≤ 1) ∧ (∀ t > 0, ∀ x ∈ D2.Om, 0 ≤ T2 t x ∧ T2 t x ≤ 1) ∧
      (∀ t > 0, ∀ z ∈ D1.G, 0 ≤ T1 t (D1.pos z) ∧ T1 t (D1.pos z) ≤ 1) ∧
      (∀ t > 0, ∀ z ∈ D2.G, 0 ≤ T2 t (D2.pos z) ∧ T2 t (D2.pos z) ≤ 1) := by
  have h0 := twoFluids_affine_nonneg H 1 0 le_rfl (by norm_num)
    (fun x hx ↦ by linarith [(H.start1 x hx).1])
    (fun x hx ↦ by linarith [(H.start2 x hx).1])
    (fun x hx ↦ by linarith [(H.startS x hx).1])
    H.regular10 H.regular20 H.regularS0
  have h1 := twoFluids_affine_nonneg H (-1) 1 zero_le_one (by norm_num)
    (fun x hx ↦ by linarith [(H.start1 x hx).2])
    (fun x hx ↦ by linarith [(H.start2 x hx).2])
    (fun x hx ↦ by linarith [(H.startS x hx).2])
    H.regular11 H.regular21 H.regularS1
  have hOm1 : ∀ t > 0, ∀ x ∈ D1.Om, 0 ≤ T1 t x ∧ T1 t x ≤ 1 := fun t ht x hx ↦
    ⟨by linarith [h0.1 t ht x hx], by linarith [h1.1 t ht x hx]⟩
  have hOm2 : ∀ t > 0, ∀ x ∈ D2.Om, 0 ≤ T2 t x ∧ T2 t x ≤ 1 := fun t ht x hx ↦
    ⟨by linarith [h0.2 t ht x hx], by linarith [h1.2 t ht x hx]⟩
  exact ⟨hOm1, hOm2, boundary_le_of_Om H.flow1 hOm1, boundary_le_of_Om H.flow2 hOm2⟩

private lemma divergence_zero_field : divergence (fun _ : E3 ↦ (0 : E3)) = fun _ ↦ 0 := by
  ext x
  unfold divergence
  rw [(hasFDerivAt_const (0 : E3) x).fderiv]
  simp

private lemma isRegularNeg_self {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd}
    {Tb : ℝ → D.Bd → ℝ} {f : ℝ → E3 → ℝ} (hF : IsHeatFlowWith D alpha u In Tb f) :
    IsRegularNeg D u (fun t x ↦ f t x - f t x) where
  div_grad t ht := by
    simp only [sub_self, min_self, zero_smul, zero_mul]
    refine ⟨?_, integrable_zero _ _ _, ?_⟩
    · rw [divergence_zero_field]; exact integrable_zero _ _ _
    · rw [divergence_zero_field]; simp
  div_flow t ht := by
    simp only [sub_self, min_self]
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [h0, zero_smul, zero_mul]
    refine ⟨?_, integrable_zero _ _ _, ?_⟩
    · rw [divergence_zero_field]; exact integrable_zero _ _ _
    · rw [divergence_zero_field]; simp
  value_sq t ht := by
    simp only [sub_self, min_self]
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [h0]
    exact integrable_zero _ _ _
  grad_sq t ht := by
    have hconst : (fun x : E3 ↦ f t x - f t x) = fun _ ↦ 0 := by ext; exact sub_self _
    have hgrad : gradient (fun x : E3 ↦ f t x - f t x) = fun x ↦ (0 : ℝ) • gradient (f t) x := by
      rw [hconst]
      ext x
      unfold gradient
      rw [(hasFDerivAt_const (0 : ℝ) x).fderiv, map_zero, zero_smul]
    rw [hgrad]
    exact (hF.regular.grad_sq t ht).const_smul (0 : ℝ)
  time tau htau := by
    simp only [sub_self, min_self, zero_mul, integral_zero]
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [h0, integral_zero, sub_self, zero_div]
    exact ⟨continuous_const.intervalIntegrable 0 tau, by simp⟩

/-- Corollary 6.3 (b): each side satisfies the hypotheses of (a). For the fluid that is cooled temperatures are counted
downward, `1 - T2`. So all limits of (a) hold for each side. The solutions with which the temperatures are compared are
given for each side. -/
theorem corollary_6_3_b {D1 D2 Sol : Device} {alpha1 alpha2 alphaS cap1 cap2 capS : ℝ} {u1 u2 : ℝ → E3 → E3}
    {In1 : ℝ → Set D1.Bd} {In2 : ℝ → Set D2.Bd} {T1 T2 TS : ℝ → E3 → ℝ}
    (H : TwoFluids D1 D2 Sol alpha1 alpha2 alphaS cap1 cap2 capS u1 u2 In1 In2 T1 T2 TS)
    {T1' T2' : ℝ → E3 → ℝ}
    (h1 : IsHeatFlowWith D1 alpha1 u1 In1 (unitTemp D1) T1') (h2 : IsHeatFlowWith D2 alpha2 u2 In2 (unitTemp D2) T2')
    (hs1 : ∀ x ∈ D1.Om, T1' 0 x = T1 0 x) (hs2 : ∀ x ∈ D2.Om, T2' 0 x = 1 - T2 0 x)
    (hr1 : IsRegularNeg D1 u1 fun t x ↦ T1' t x - T1 t x)
    (hr2 : IsRegularNeg D2 u2 fun t x ↦ T2' t x - ((-1) * T2 t x + 1))
    (hr10 : IsRegularNeg D1 u1 fun t x ↦ 1 * T1' t x + 0) (hr11 : IsRegularNeg D1 u1 fun t x ↦ (-1) * T1' t x + 1)
    (hr20 : IsRegularNeg D2 u2 fun t x ↦ 1 * T2' t x + 0) (hr21 : IsRegularNeg D2 u2 fun t x ↦ (-1) * T2' t x + 1) :
    UnevenCase D1 alpha1 u1 In1 (fun t z ↦ D1.G.indicator (fun z ↦ T1 t (D1.pos z)) z) T1 T1' T1' ∧
    UnevenCase D2 alpha2 u2 In2 (fun t z ↦ D2.G.indicator (fun z ↦ 1 - T2 t (D2.pos z)) z)
      (fun t x ↦ (-1) * T2 t x + 1) T2' T2' := by
  have hrange := H.range
  refine ⟨?_, ?_⟩
  · have htop1 : topTemp D1 (fun t z ↦ D1.G.indicator (fun z ↦ T1 t (D1.pos z)) z) = unitTemp D1 := by
      ext t z
      by_cases hz : z ∈ D1.G
      · simp [topTemp, unitTemp, hz]
      · simp [topTemp, unitTemp, hz]
    exact
      { flow := H.flow1
        flow' := htop1.symm ▸ h1
        flow'' := h1
        range := by
          intro t ht z
          by_cases hz : z ∈ D1.G
          · rw [indicator_of_mem hz]
            exact hrange.2.2.1 t ht z hz
          · rw [indicator_of_notMem hz]
            exact ⟨le_rfl, zero_le_one⟩
        start := H.start1
        start' := hs1
        start'' := hs1
        regular' := hr1
        regular'' := isRegularNeg_self h1
        regular0 := hr10
        regular1 := hr11 }
  · have htop2 : topTemp D2 (fun t z ↦ D2.G.indicator (fun z ↦ 1 - T2 t (D2.pos z)) z) = unitTemp D2 := by
      ext t z
      by_cases hz : z ∈ D2.G
      · simp [topTemp, unitTemp, hz]
      · simp [topTemp, unitTemp, hz]
    have hflow2_aff := H.flow2.affine (-1) 1
    have hTb2 : (fun t z ↦ (-1) * (open Classical in if z ∈ D2.G then T2 t (D2.pos z) else 1) + 1) =
        (fun t z ↦ D2.G.indicator (fun z ↦ 1 - T2 t (D2.pos z)) z) := by
      ext t z
      by_cases hz : z ∈ D2.G
      · simp [hz]; ring
      · simp [hz]
    exact
      { flow := hTb2 ▸ hflow2_aff
        flow' := htop2.symm ▸ h2
        flow'' := h2
        range := by
          intro t ht z
          by_cases hz : z ∈ D2.G
          · rw [indicator_of_mem hz]
            have hbz := hrange.2.2.2 t ht z hz
            exact ⟨by linarith [hbz.2], by linarith [hbz.1]⟩
          · rw [indicator_of_notMem hz]
            exact ⟨le_rfl, zero_le_one⟩
        start := by
          intro x hx
          have hsx := H.start2 x hx
          exact ⟨by linarith [hsx.2], by linarith [hsx.1]⟩
        start' := by
          intro x hx
          rw [hs2 x hx]; ring
        start'' := by
          intro x hx
          rw [hs2 x hx]; ring
        regular' := hr2
        regular'' := isRegularNeg_self h2
        regular0 := hr20
        regular1 := hr21 }

end HeatLimit
