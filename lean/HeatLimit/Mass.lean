-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems

/-! # Corollary 6.4: dissolved substances -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ}
  {T : ℝ → E3 → ℝ}

local notation "DA" f:max x:max => DifferentiableAt ℝ f x
local notation:max "μ[" D "]" => volume.restrict (Device.Om D)

private lemma in_grad (f : E3 → ℝ) (x v : E3) : ⟪gradient f x, v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

private lemma grad_c (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 := in_grad f x (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right] at h1
  rw [← h1]
  simp

private lemma grad_a (f : E3 → ℝ) (a b : ℝ) (x : E3) :
    gradient (fun y => a * f y + b) x = a • gradient f x := by
  have h1 : fderiv ℝ (fun y => a * f y + b) x = a • fderiv ℝ f x := by
    rw [fderiv_add_const]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) a) x
  refine ext_inner_right ℝ fun v => ?_
  have h2 : (a • fderiv ℝ f x) v = a * fderiv ℝ f x v := rfl
  rw [real_inner_smul_left, in_grad, in_grad, h1, h2]

private lemma dv_c (F : E3 → E3) (a : ℝ) (x : E3) :
    divergence (fun y => a • F y) x = a * divergence F x := by
  have h1 : fderiv ℝ (fun y => a • F y) x = a • fderiv ℝ F x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := F) a) x
  have h2 : ∀ (v : E3) (i : Fin 3), (a • fderiv ℝ F x) v i = a * fderiv ℝ F x v i := fun v i => rfl
  unfold divergence
  rw [h1]
  simp only [h2, Fin.sum_univ_three]
  ring

private lemma dv_comb {F1 F2 : E3 → E3} {x : E3} (d1 : DA F1 x) (d2 : DA F2 x) (a b : ℝ) :
    divergence (fun y => a • F1 y + b • F2 y) x = a * divergence F1 x + b * divergence F2 x := by
  have k1 : HasFDerivAt (fun y => a • F1 y) (a • fderiv ℝ F1 x) x := d1.hasFDerivAt.const_smul a
  have k2 : HasFDerivAt (fun y => b • F2 y) (b • fderiv ℝ F2 x) x := d2.hasFDerivAt.const_smul b
  have k3 : HasFDerivAt (fun y => a • F1 y + b • F2 y) (a • fderiv ℝ F1 x + b • fderiv ℝ F2 x) x := k1.add k2
  have k4 : ∀ (v : E3) (i : Fin 3), (a • fderiv ℝ F1 x + b • fderiv ℝ F2 x) v i
      = a * fderiv ℝ F1 x v i + b * fderiv ℝ F2 x v i := fun v i => rfl
  unfold divergence
  rw [k3.fderiv]
  simp only [k4, Fin.sum_univ_three]
  ring

private lemma d_smul {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DA f x) (hF : DA F x) :
    DA (fun y => f y • F y) x := hf.smul hF

private lemma d_mul {f g : E3 → ℝ} {x : E3} (hf : DA f x) (hg : DA g x) :
    DA (fun y => f y * g y) x := hf.mul hg

private lemma dv_smul {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DA f x) (hF : DA F x) :
    divergence (fun y => f y • F y) x = f x * divergence F x + ⟪gradient f x, F x⟫ := by
  have k3 : HasFDerivAt (fun y => f y • F y) (f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x)) x :=
    hf.hasFDerivAt.smul hF.hasFDerivAt
  have k4 : ∀ (v : E3) (i : Fin 3), (f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x)) v i
      = f x * fderiv ℝ F x v i + fderiv ℝ f x v * F x i := fun v i => rfl
  unfold divergence
  rw [k3.fderiv, PiLp.inner_apply]
  simp only [k4, Fin.sum_univ_three, grad_c, Real.inner_apply]
  ring

private lemma grad_d {f : E3 → ℝ} {s : Set E3} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    {x : E3} (hx : x ∈ s) : DA (gradient f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf.contDiffAt (hs.mem_nhds hx)).fderiv_right (m := 1)
      (by first | exact le_of_eq one_add_one_eq_two | norm_num)
  have h2 : DA (fderiv ℝ f) x := h1.differentiableAt one_ne_zero
  refine differentiableAt_euclidean.2 fun i => ?_
  have h3 : DA (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x :=
    h2.clm_apply (differentiableAt_const _)
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun y => grad_c f y i)

private lemma a_deriv (T : ℝ → E3 → ℝ) (a b t : ℝ) (x : E3) :
    deriv (fun r => a * T r x + b) t = a * deriv (fun r => T r x) t := by
  rw [deriv_add_const, deriv_const_mul_field]

private lemma a_fd (hF : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) {x : E3}
    (hx : x ∈ D.Om) : DA (u t) x :=
  ((hF.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt one_ne_zero

private lemma a_td (hF : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) {x : E3}
    (hx : x ∈ D.Om) : DA (T t) x :=
  ((hF.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt
    (by first | exact two_ne_zero | norm_num | simp)

private lemma a_gd (hF : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) {x : E3}
    (hx : x ∈ D.Om) : DA (gradient (T t)) x :=
  grad_d D.isOpen_Om (hF.temp_smooth t ht) hx

private lemma a_ae (D : Device) {p : E3 → Prop} (hp : ∀ x ∈ D.Om, p x) :
    ∀ᵐ x ∂μ[D], p x :=
  (ae_restrict_mem D.isOpen_Om.measurableSet).mono hp

private lemma a_wd (D : Device) {w : E3 → ℝ} (hw : IsWeight w) :
    ∀ᵐ x ∂μ[D], x ∈ D.Om ∧ DA w x := by
  obtain ⟨⟨C, hC⟩, -⟩ := hw
  have h1 : ∀ᵐ x ∂(volume : Measure E3), DA w x := hC.ae_differentiableAt
  filter_upwards [ae_restrict_mem D.isOpen_Om.measurableSet, ae_restrict_of_ae h1] with x k1 k2
  exact ⟨k1, k2⟩

private lemma a_one : IsWeight fun _ => (1 : ℝ) :=
  ⟨⟨0, LipschitzWith.const 1⟩, 1, fun _ => by simp⟩

private lemma a_comb {F1 F2 F : E3 → E3} {G1 G2 Gn : D.Bd → ℝ} (h1 : D.DivThm F1 G1)
    (h2 : D.DivThm F2 G2) (d1 : ∀ᵐ x ∂μ[D], DA F1 x) (d2 : ∀ᵐ x ∂μ[D], DA F2 x) (a b : ℝ)
    (hF : F = fun x => a • F1 x + b • F2 x) (hG : ∀ᵐ z ∂D.surf, Gn z = a * G1 z + b * G2 z) :
    D.DivThm F Gn := by
  subst hF
  have e1 : divergence (fun x => a • F1 x + b • F2 x) =ᵐ[μ[D]]
      fun x => a * divergence F1 x + b * divergence F2 x := by
    filter_upwards [d1, d2] with x k1 k2
    exact dv_comb k1 k2 a b
  have e2 : Gn =ᵐ[D.surf] fun z => a * G1 z + b * G2 z := hG
  have i1 := Integrable.const_mul h1.1 a
  have i2 := Integrable.const_mul h2.1 b
  have i3 : Integrable (fun x => a * divergence F1 x + b * divergence F2 x) μ[D] := i1.add i2
  have j1 := h1.2.1.const_mul a
  have j2 := h2.2.1.const_mul b
  have j3 : Integrable (fun z => a * G1 z + b * G2 z) D.surf := j1.add j2
  refine ⟨i3.congr e1.symm, j3.congr e2.symm, ?_⟩
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_add i1 i2, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h1.2.2, h2.2.2]

private noncomputable def ln (D : Device) (f : E3 → ℝ) (z : D.Bd) (s : ℝ) : ℝ :=
  ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫

private lemma ln_aff (f : E3 → ℝ) (z : D.Bd) (a b : ℝ) :
    ln D (fun y => a * f y + b) z = fun s => a * ln D f z s := by
  funext s
  unfold ln
  rw [grad_a, real_inner_smul_left]

private lemma a_tendsto {f : E3 → ℝ} {z : D.Bd} {d : ℝ} (hd : Tendsto (ln D f z) (𝓝[>] (0 : ℝ)) (𝓝 d))
    (a b : ℝ) : Tendsto (ln D (fun y => a * f y + b) z) (𝓝[>] (0 : ℝ)) (𝓝 (a * d)) := by
  rw [ln_aff]
  exact hd.const_mul a

private lemma a_none {l : Filter ℝ} {g1 g2 : ℝ → ℝ} (h1 : ¬ ∃ d, Tendsto g1 l (𝓝 d))
    (h2 : ¬ ∃ d, Tendsto g2 l (𝓝 d)) : limUnder l g1 = limUnder l g2 := by
  have e : (fun x : ℝ => Filter.map g1 l ≤ 𝓝 x) = fun x : ℝ => Filter.map g2 l ≤ 𝓝 x := by
    funext x
    exact propext ⟨fun k => (h1 ⟨x, k⟩).elim, fun k => (h2 ⟨x, k⟩).elim⟩
  unfold limUnder lim
  rw [e]

private lemma a_nd_zero {f : E3 → ℝ} {z : D.Bd} (hz : D.normalDeriv f z = 0) (a b : ℝ) :
    D.normalDeriv (fun y => a * f y + b) z = 0 := by
  by_cases hex : ∃ d, Tendsto (ln D f z) (𝓝[>] (0 : ℝ)) (𝓝 d)
  · obtain ⟨d, hd⟩ := hex
    have h1 : D.normalDeriv f z = d := hd.limUnder_eq
    have h2 : D.normalDeriv (fun y => a * f y + b) z = a * d := (a_tendsto hd a b).limUnder_eq
    rw [h2, ← h1, hz, mul_zero]
  · by_cases ha : a = 0
    · have h0 : Tendsto (ln D (fun y => a * f y + b) z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [ln_aff, ha]
        simp only [zero_mul]
        exact tendsto_const_nhds
      exact h0.limUnder_eq
    · have hno : ¬ ∃ d, Tendsto (ln D (fun y => a * f y + b) z) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
        rintro ⟨d, hd⟩
        rw [ln_aff] at hd
        have h5 := hd.const_mul a⁻¹
        simp only [inv_mul_cancel_left₀ ha] at h5
        exact hex ⟨_, h5⟩
      have h6 : D.normalDeriv (fun y => a * f y + b) z = D.normalDeriv f z := a_none hno hex
      rw [h6, hz]

private lemma a_nd (hR : IsRegular D u T) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂D.surf, D.normalDeriv (fun x => a * T t x + b) z = a * D.normalDeriv (T t) z := by
  filter_upwards [hR.normal_limit t ht] with z hz
  obtain ⟨d, hd⟩ := hz
  have h1 : D.normalDeriv (T t) z = d := hd.limUnder_eq
  have h2 : D.normalDeriv (fun x => a * T t x + b) z = a * d := (a_tendsto hd a b).limUnder_eq
  rw [h2, h1]

private lemma a_finite (D : Device) : IsFiniteMeasure μ[D] :=
  ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 D.volume_Om⟩

private lemma a_sq (D : Device) {f : E3 → ℝ} (hf : MemLp f 2 μ[D]) (a b : ℝ) :
    ∫ x in D.Om, (a * f x + b) ^ 2
      = a ^ 2 * (∫ x in D.Om, f x ^ 2) + 2 * a * b * (∫ x in D.Om, f x) + b ^ 2 * ∫ _ in D.Om, (1 : ℝ) := by
  haveI := a_finite D
  have i1 := hf.integrable_sq.const_mul (a ^ 2)
  have i2 := (hf.integrable one_le_two).const_mul (2 * a * b)
  have i3 : Integrable (fun _ : E3 => b ^ 2 * (1 : ℝ)) μ[D] := integrable_const _
  have i4 : Integrable (fun x => a ^ 2 * f x ^ 2 + 2 * a * b * f x) μ[D] := i1.add i2
  have e : (fun x => (a * f x + b) ^ 2) = fun x => a ^ 2 * f x ^ 2 + 2 * a * b * f x + b ^ 2 * (1 : ℝ) := by
    funext x; ring
  rw [e, integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma a_wt (D : Device) {w : E3 → ℝ} (hw : IsWeight w) {f : E3 → ℝ}
    (hf : MemLp f 2 μ[D]) (a b : ℝ) :
    ∫ x in D.Om, w x * (a * f x + b) = a * (∫ x in D.Om, w x * f x) + b * ∫ x in D.Om, w x := by
  haveI := a_finite D
  obtain ⟨⟨C, hC⟩, C', hC'⟩ := hw
  have hm : AEStronglyMeasurable w μ[D] := hC.continuous.aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ[D], ‖w x‖ ≤ C' :=
    Eventually.of_forall fun x => (Real.norm_eq_abs (w x)).le.trans (hC' x)
  have i0 : Integrable f μ[D] := hf.integrable one_le_two
  have i1 : Integrable (fun x => w x * f x) μ[D] := i0.bdd_mul hm hb
  have c1 : Integrable (fun _ : E3 => (1 : ℝ)) μ[D] := integrable_const _
  have i2 : Integrable w μ[D] := by
    have k : Integrable (fun x => w x * (1 : ℝ)) μ[D] := c1.bdd_mul hm hb
    simpa only [mul_one] using k
  have e : (fun x => w x * (a * f x + b)) = fun x => a * (w x * f x) + b * w x := by
    funext x; ring
  rw [e, integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]

private lemma a_time_int (hF : IsHeatFlowWith D alpha u In Tb T) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => deriv (fun r => T r x) t) D.Om ∧
    IntegrableOn (fun x => T t x * deriv (fun r => T r x) t) D.Om := by
  have hR := hF.regular
  have A1 : IntegrableOn (divergence (gradient (T t))) D.Om := by
    simpa only [one_smul] using (hR.div_grad t ht _ a_one).1
  have A2 : IntegrableOn (divergence (fun x => T t x • u t x)) D.Om := by
    simpa only [one_mul] using (hR.div_carried t ht _ a_one).1
  have A3 : IntegrableOn (divergence (fun x => T t x • gradient (T t) x)) D.Om := (hR.div_grad_self t ht).1
  have A4 : IntegrableOn (divergence (fun x => T t x • (T t x • u t x))) D.Om := by
    simpa only [sq, mul_smul] using (hR.div_carried_self t ht).1
  have A5 : IntegrableOn (fun x => ‖gradient (T t) x‖ ^ 2) D.Om :=
    (memLp_two_iff_integrable_sq_norm (hR.grad_sq t ht).aestronglyMeasurable).1 (hR.grad_sq t ht)
  have B1 : IntegrableOn (fun x => alpha * divergence (gradient (T t)) x
      - divergence (fun x => T t x • u t x) x) D.Om := (Integrable.const_mul A1 alpha).sub A2
  have B2 : IntegrableOn (fun x => divergence (fun x => T t x • gradient (T t) x) x
      - ‖gradient (T t) x‖ ^ 2) D.Om := Integrable.sub A3 A5
  have B3 : IntegrableOn (fun x => alpha * (divergence (fun x => T t x • gradient (T t) x) x
      - ‖gradient (T t) x‖ ^ 2) - 1 / 2 * divergence (fun x => T t x • (T t x • u t x)) x) D.Om :=
    (Integrable.const_mul B2 alpha).sub (Integrable.const_mul A4 (1 / 2))
  constructor
  · refine B1.congr_fun (fun x hx => ?_) D.isOpen_Om.measurableSet
    try dsimp only
    have h1 := dv_smul (a_td hF ht hx) (a_fd hF ht hx)
    have h2 := hF.flow_div t ht x hx
    have h3 := hF.heat t ht x hx
    have hc : ⟪u t x, gradient (T t) x⟫ = ⟪gradient (T t) x, u t x⟫ := real_inner_comm _ _
    rw [h1, h2]
    linear_combination hc - h3
  · refine B3.congr_fun (fun x hx => ?_) D.isOpen_Om.measurableSet
    try dsimp only
    have dT := a_td hF ht hx
    have h1 := dv_smul dT (a_fd hF ht hx)
    have h2 := hF.flow_div t ht x hx
    have h3 := hF.heat t ht x hx
    have hc : ⟪u t x, gradient (T t) x⟫ = ⟪gradient (T t) x, u t x⟫ := real_inner_comm _ _
    have k1 := dv_smul dT (a_gd hF ht hx)
    have k2 : divergence (fun x => T t x • (T t x • u t x)) x
        = T t x * divergence (fun x => T t x • u t x) x + ⟪gradient (T t) x, T t x • u t x⟫ :=
      dv_smul dT (d_smul dT (a_fd hF ht hx))
    rw [k1, k2, h1, h2, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination T t x * hc - T t x * h3

private lemma a_div_grad (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t)
    {w : E3 → ℝ} (hw : IsWeight w) :
    D.DivThm (fun x => w x • gradient (fun y => aa * T t y + bb) x)
      fun z => w (D.pos z) * D.normalDeriv (fun y => aa * T t y + bb) z := by
  have d1 : ∀ᵐ x ∂μ[D], DA (fun x => w x • gradient (T t) x) x := by
    filter_upwards [a_wd D hw] with x hx
    exact d_smul hx.2 (a_gd hF ht hx.1)
  refine a_comb (hF.regular.div_grad t ht w hw) (hF.regular.div_grad t ht w hw) d1 d1 aa 0 ?_ ?_
  · funext x
    rw [grad_a, zero_smul, add_zero]
    exact smul_comm _ _ _
  · filter_upwards [a_nd hF.regular aa bb ht] with z hz
    rw [hz]
    ring

private lemma a_div_grad_self (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t) :
    D.DivThm (fun x => (aa * T t x + bb) • gradient (fun y => aa * T t y + bb) x)
      fun z => (aa * T t (D.pos z) + bb) * D.normalDeriv (fun y => aa * T t y + bb) z := by
  have h2 : D.DivThm (fun x => (1 : ℝ) • gradient (T t) x) fun z => (1 : ℝ) * D.normalDeriv (T t) z :=
    hF.regular.div_grad t ht _ a_one
  have d1 : ∀ᵐ x ∂μ[D], DA (fun x => T t x • gradient (T t) x) x :=
    a_ae D fun x hx => d_smul (a_td hF ht hx) (a_gd hF ht hx)
  have d2 : ∀ᵐ x ∂μ[D], DA (fun x => (1 : ℝ) • gradient (T t) x) x :=
    a_ae D fun x hx => d_smul (differentiableAt_const (1 : ℝ)) (a_gd hF ht hx)
  refine a_comb (hF.regular.div_grad_self t ht) h2 d1 d2 (aa ^ 2) (aa * bb) ?_ ?_
  · funext x
    rw [grad_a]
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · filter_upwards [a_nd hF.regular aa bb ht] with z hz
    rw [hz]
    ring

private lemma a_div_carried (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t)
    {w : E3 → ℝ} (hw : IsWeight w) :
    D.DivThm (fun x => (w x * (aa * T t x + bb)) • u t x)
      fun z => w (D.pos z) * (aa * T t (D.pos z) + bb) * ⟪u t (D.pos z), D.normal z⟫ := by
  have d1 : ∀ᵐ x ∂μ[D], DA (fun x => (w x * T t x) • u t x) x := by
    filter_upwards [a_wd D hw] with x hx
    exact d_smul (d_mul hx.2 (a_td hF ht hx.1)) (a_fd hF ht hx.1)
  have d2 : ∀ᵐ x ∂μ[D], DA (fun x => w x • u t x) x := by
    filter_upwards [a_wd D hw] with x hx
    exact d_smul hx.2 (a_fd hF ht hx.1)
  refine a_comb (hF.regular.div_carried t ht w hw) (hF.regular.div_flow t ht w hw) d1 d2 aa bb ?_ ?_
  · funext x
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · filter_upwards with z
    ring

private lemma a_div_carried_self (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t) :
    D.DivThm (fun x => ((aa * T t x + bb) ^ 2) • u t x)
      fun z => (aa * T t (D.pos z) + bb) ^ 2 * ⟪u t (D.pos z), D.normal z⟫ := by
  have h2 : D.DivThm (fun x => ((1 : ℝ) * T t x) • u t x)
      fun z => (1 : ℝ) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ :=
    hF.regular.div_carried t ht _ a_one
  have h3 : D.DivThm (fun x => (1 : ℝ) • u t x) fun z => (1 : ℝ) * ⟪u t (D.pos z), D.normal z⟫ :=
    hF.regular.div_flow t ht _ a_one
  have c1 : ∀ x : E3, DA (fun _ : E3 => (1 : ℝ)) x := fun x => differentiableAt_const (1 : ℝ)
  have p1 : ∀ x ∈ D.Om, DA (fun x => (T t x ^ 2) • u t x) x := fun x hx => by
    simpa only [sq] using
      d_smul (d_mul (a_td hF ht hx) (a_td hF ht hx)) (a_fd hF ht hx)
  have p2 : ∀ x ∈ D.Om, DA (fun x => ((1 : ℝ) * T t x) • u t x) x := fun x hx =>
    d_smul (d_mul (c1 x) (a_td hF ht hx)) (a_fd hF ht hx)
  have p3 : ∀ x ∈ D.Om, DA (fun x => (1 : ℝ) • u t x) x := fun x hx =>
    d_smul (c1 x) (a_fd hF ht hx)
  have p4 : ∀ x ∈ D.Om, DifferentiableAt ℝ
      (fun x => (aa ^ 2) • ((T t x ^ 2) • u t x) + (2 * aa * bb) • (((1 : ℝ) * T t x) • u t x)) x := fun x hx => by
    exact ((p1 x hx).const_smul (aa ^ 2)).add ((p2 x hx).const_smul (2 * aa * bb))
  have h4 : D.DivThm (fun x => (aa ^ 2) • ((T t x ^ 2) • u t x) + (2 * aa * bb) • (((1 : ℝ) * T t x) • u t x))
      fun z => aa ^ 2 * (T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫)
        + 2 * aa * bb * ((1 : ℝ) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫) :=
    a_comb (hF.regular.div_carried_self t ht) h2 (a_ae D p1) (a_ae D p2)
      (aa ^ 2) (2 * aa * bb) rfl (Eventually.of_forall fun _ => rfl)
  refine a_comb h4 h3 (a_ae D p4) (a_ae D p3) 1 (bb ^ 2) ?_ ?_
  · funext x
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · filter_upwards with z
    ring

private lemma a_time_weight (hR : IsRegular D u T) (aa bb : ℝ) {w : E3 → ℝ} (hw : IsWeight w) {tau : ℝ}
    (htau : 0 ≤ tau) :
    IntervalIntegrable (fun t => ∫ x in D.Om, w x * deriv (fun r => aa * T r x + bb) t) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, w x * deriv (fun r => aa * T r x + bb) t
      = (∫ x in D.Om, w x * (aa * T tau x + bb)) - ∫ x in D.Om, w x * (aa * T 0 x + bb) := by
  obtain ⟨hi, he⟩ := hR.time_weight w hw tau htau
  have e : (fun t => ∫ x in D.Om, w x * deriv (fun r => aa * T r x + bb) t)
      = fun t => aa * ∫ x in D.Om, w x * deriv (fun r => T r x) t := by
    funext t
    have e1 : (fun x => w x * deriv (fun r => aa * T r x + bb) t)
        = fun x => aa * (w x * deriv (fun r => T r x) t) := by
      funext x
      rw [a_deriv]
      ring
    rw [e1, integral_const_mul]
  rw [e]
  refine ⟨hi.const_mul aa, ?_⟩
  rw [intervalIntegral.integral_const_mul, he, a_wt D hw (hR.temp_sq tau htau) aa bb,
    a_wt D hw (hR.temp_sq 0 le_rfl) aa bb]
  ring

private lemma a_time_self (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {tau : ℝ} (htau : 0 ≤ tau) :
    IntervalIntegrable (fun t => ∫ x in D.Om, (aa * T t x + bb) * deriv (fun r => aa * T r x + bb) t) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, (aa * T t x + bb) * deriv (fun r => aa * T r x + bb) t
      = ((∫ x in D.Om, (aa * T tau x + bb) ^ 2) - ∫ x in D.Om, (aa * T 0 x + bb) ^ 2) / 2 := by
  have hR := hF.regular
  obtain ⟨hi, he⟩ := hR.time_self tau htau
  have hj0 : IntervalIntegrable (fun t => ∫ x in D.Om, deriv (fun r => T r x) t) volume 0 tau ∧
      ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, deriv (fun r => T r x) t
        = (∫ x in D.Om, T tau x) - ∫ x in D.Om, T 0 x := by
    simpa only [one_mul] using hR.time_weight _ a_one tau htau
  obtain ⟨hj, hje⟩ := hj0
  have key : ∀ t : ℝ, 0 < t → ∫ x in D.Om, (aa * T t x + bb) * deriv (fun r => aa * T r x + bb) t
      = aa ^ 2 * (∫ x in D.Om, T t x * deriv (fun r => T r x) t)
        + aa * bb * ∫ x in D.Om, deriv (fun r => T r x) t := by
    intro t ht
    obtain ⟨k1, k2⟩ := a_time_int hF ht
    have i1 := Integrable.const_mul k2 (aa ^ 2)
    have i2 := Integrable.const_mul k1 (aa * bb)
    have e1 : (fun x => (aa * T t x + bb) * deriv (fun r => aa * T r x + bb) t)
        = fun x => aa ^ 2 * (T t x * deriv (fun r => T r x) t) + aa * bb * deriv (fun r => T r x) t := by
      funext x
      rw [a_deriv]
      ring
    rw [e1, integral_add i1 i2, integral_const_mul, integral_const_mul]
  have hpos : ∀ t ∈ Set.uIoc (0 : ℝ) tau, 0 < t := by
    intro t ht
    rw [Set.uIoc_of_le htau] at ht
    exact ht.1
  have j1 := hi.const_mul (aa ^ 2)
  have j2 := hj.const_mul (aa * bb)
  have j3 : IntervalIntegrable (fun t => aa ^ 2 * (∫ x in D.Om, T t x * deriv (fun r => T r x) t)
      + aa * bb * ∫ x in D.Om, deriv (fun r => T r x) t) volume 0 tau := j1.add j2
  refine ⟨j3.congr fun t ht => (key t (hpos t ht)).symm,
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => key t (hpos t ht))).trans ?_⟩
  rw [intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he, hje, a_sq D (hR.temp_sq tau htau) aa bb,
    a_sq D (hR.temp_sq 0 le_rfl) aa bb]
  ring

private lemma a_bounded (hR : IsRegular D u T) (aa bb : ℝ) :
    ∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, (aa * T t x + bb) ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := hR.bounded
  refine ⟨2 * aa ^ 2 * C + 2 * bb ^ 2 * ∫ _ in D.Om, (1 : ℝ), fun t ht => ?_⟩
  have e2 := a_sq D (hR.temp_sq t ht) aa (-bb)
  have hpos : 0 ≤ ∫ x in D.Om, (aa * T t x + -bb) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hle := mul_le_mul_of_nonneg_left (hC t ht) (sq_nonneg aa)
  rw [e2] at hpos
  rw [a_sq D (hR.temp_sq t ht) aa bb]
  nlinarith [hpos, hle]

private lemma a_regular (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) :
    IsRegular D u (fun t x => aa * T t x + bb) where
  trace t ht := by
    filter_upwards [hF.regular.trace t ht] with z hz hmem
    exact ((hz hmem).const_mul aa).add_const bb
  trace_flow := hF.regular.trace_flow
  normal_limit t ht := by
    filter_upwards [hF.regular.normal_limit t ht] with z hz
    obtain ⟨d, hd⟩ := hz
    exact ⟨aa * d, a_tendsto hd aa bb⟩
  div_grad _ ht _ hw := a_div_grad hF aa bb ht hw
  div_grad_self _ ht := a_div_grad_self hF aa bb ht
  div_flow := hF.regular.div_flow
  div_carried _ ht _ hw := a_div_carried hF aa bb ht hw
  div_carried_self _ ht := a_div_carried_self hF aa bb ht
  temp_sq t ht := by
    haveI := a_finite D
    exact ((hF.regular.temp_sq t ht).const_mul aa).add (memLp_const bb)
  flow_sq := hF.regular.flow_sq
  grad_sq t ht := by
    have e : gradient (fun x => aa * T t x + bb) = aa • gradient (T t) := by
      funext x
      exact grad_a (T t) aa bb x
    show MemLp (gradient (fun x => aa * T t x + bb)) 2 μ[D]
    rw [e]
    exact (hF.regular.grad_sq t ht).const_smul aa
  strain_sq := hF.regular.strain_sq
  time_weight _ hw _ htau := a_time_weight hF.regular aa bb hw htau
  time_self _ htau := a_time_self hF aa bb htau
  bounded := a_bounded hF.regular aa bb

/-- Another unit and another zero of the temperature. -/
theorem IsHeatFlowWith.affine (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) :
    IsHeatFlowWith D alpha u In (fun t z ↦ aa * Tb t z + bb) (fun t x ↦ aa * T t x + bb) :=
  { toIsFlow := hF.toIsFlow
    temp_smooth := fun t ht => by
      have k : ContDiffOn ℝ 2 (fun x => aa * T t x) D.Om := contDiffOn_const.mul (hF.temp_smooth t ht)
      exact k.add contDiffOn_const
    temp_cont := fun t ht => by
      have k : ContinuousOn (fun x => aa * T t x) (D.Om ∪ D.heatedPlace) :=
        continuousOn_const.mul (hF.temp_cont t ht)
      exact k.add continuousOn_const
    temp_time := fun t ht x hx => ((hF.temp_time t ht x hx).const_mul aa).add (differentiableAt_const bb)
    heat := fun t ht x hx => by
      have e : gradient (fun x => aa * T t x + bb) = fun x => aa • gradient (T t) x := funext fun y =>
        grad_a (T t) aa bb y
      show deriv (fun r => aa * T r x + bb) t + ⟪u t x, gradient (fun x => aa * T t x + bb) x⟫
        = alpha * divergence (gradient (fun x => aa * T t x + bb)) x
      rw [grad_a, e, dv_c, a_deriv, real_inner_smul_right]
      linear_combination aa * hF.heat t ht x hx
    heated := fun t ht z hz => by
      show aa * T t (D.pos z) + bb = aa * Tb t z + bb
      rw [hF.heated t ht z hz]
    insulated := fun t ht => (hF.insulated t ht).mono fun z hz hi => a_nd_zero (hz hi) aa bb
    cold := fun t ht z hz => by
      show aa * T t (D.pos z) + bb = aa * Tb t z + bb
      rw [hF.cold t ht z hz]
    inlet := fun t ht z hz hi => by
      refine ⟨(hF.inlet t ht z hz hi).1, ?_⟩
      show aa * T t (D.pos z) + bb = aa * Tb t z + bb
      rw [(hF.inlet t ht z hz hi).2]
    outlet := fun t ht => (hF.outlet t ht).mono fun z hz h1 h2 =>
      ⟨(hz h1 h2).1, a_nd_zero (hz h1 h2).2 aa bb⟩
    regular := a_regular hF aa bb }

theorem IsHeatFlowWith.normalDeriv_affine (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂D.surf, D.normalDeriv (fun x ↦ aa * T t x + bb) z = aa * D.normalDeriv (T t) z :=
  a_nd hF.regular aa bb ht

theorem IsHeatFlowWith.heatRate_affine (hF : IsHeatFlowWith D alpha u In Tb T) (aa bb : ℝ) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha (fun t x ↦ aa * T t x + bb) t = aa * heatRate D alpha T t := by
  have e : ∫ z in D.G, D.normalDeriv (fun x => aa * T t x + bb) z ∂D.surf
      = ∫ z in D.G, aa * D.normalDeriv (T t) z ∂D.surf :=
    setIntegral_congr_ae D.measurable_G ((hF.normalDeriv_affine aa bb ht).mono fun z hz _ => hz)
  show alpha * ∫ z in D.G, D.normalDeriv (fun x => aa * T t x + bb) z ∂D.surf
    = aa * (alpha * ∫ z in D.G, D.normalDeriv (T t) z ∂D.surf)
  rw [e, integral_const_mul]
  ring

variable {q P c1 c2 : ℝ}

private lemma a_joint {hW : ℝ} {W : EdgedWalls D rho hW} (H : JointWalls D alpha mu rho h c1 c2 W) {C M : ℝ} (hC : 0 < C)
    {T' : ℝ → E3 → ℝ} (hflow : IsHeatFlow D alpha u T')
    (hrange : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T' t x ∧ T' t x ≤ 1)
    (hM : IsMean (heatRate D alpha T') (C⁻¹ * M)) (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) :
    M ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C *
      (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ) := by
  have HJ : JointCase D alpha mu rho h c1 c2 W u T' (C⁻¹ * M) P :=
    ⟨H.alpha_pos, H.mu_pos, H.rho_nonneg, H.h_pos, H.height, hflow, hrange, hM, hP, H.c1_pos, H.c2_pos, H.c1_ge, H.c2_ge⟩
  have h1 := theorem_5_2 HJ hPpos
  have h2 : (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ) = qStar alpha mu D.area P := rfl
  rw [h2]
  calc M = C * (C⁻¹ * M) := (mul_inv_cancel_left₀ hC.ne' M).symm
    _ ≤ C * (Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) :=
      mul_le_mul_of_nonneg_left h1 hC.le
    _ = Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C * qStar alpha mu D.area P := by ring

private lemma a_rng {C c : ℝ} (hC : 0 < C) (h0 : 0 ≤ c) (h1 : c ≤ C) : 0 ≤ C⁻¹ * c ∧ C⁻¹ * c ≤ 1 := by
  refine ⟨mul_nonneg (inv_nonneg.2 hC.le) h0, ?_⟩
  calc C⁻¹ * c ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC.le)
    _ = 1 := inv_mul_cancel₀ hC.ne'

/-- Corollary 6.4, uptake: the substance has the concentration `C` at `G`, the entering fluid and the other walls that
are not tight have none. `alpha` is its diffusivity, `M` the mean amount that is taken up per time. -/
theorem corollary_6_4_uptake {hW : ℝ} {W : EdgedWalls D rho hW} (H : JointWalls D alpha mu rho h c1 c2 W) {C M : ℝ} (hC : 0 < C)
    {conc : ℝ → E3 → ℝ} (hconc : IsHeatFlowWith D alpha u In (fun t z ↦ C * unitTemp D t z) conc)
    (hrange : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ conc t x ∧ conc t x ≤ C)
    (hM : IsMean (fun t ↦ alpha * ∫ z in D.G, D.normalDeriv (conc t) z ∂D.surf) M)
    (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) :
    M ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C *
      (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ) := by
  have hflow : IsHeatFlow D alpha u (fun t x => C⁻¹ * conc t x + 0) := by
    refine ⟨In, ?_⟩
    have k : IsHeatFlowWith D alpha u In (fun t z => C⁻¹ * (C * unitTemp D t z) + 0)
        (fun t x => C⁻¹ * conc t x + 0) := hconc.affine C⁻¹ 0
    have e : (fun (t : ℝ) (z : D.Bd) => C⁻¹ * (C * unitTemp D t z) + 0) = unitTemp D := by
      funext t z
      rw [add_zero, inv_mul_cancel_left₀ hC.ne']
    rw [e] at k
    exact k
  have hr : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ C⁻¹ * conc t x + 0 ∧ C⁻¹ * conc t x + 0 ≤ 1 := by
    intro hn t ht x hx
    rw [add_zero]
    exact a_rng hC (hrange hn t ht x hx).1 (hrange hn t ht x hx).2
  have hm : IsMean (heatRate D alpha (fun t x => C⁻¹ * conc t x + 0)) (C⁻¹ * M) := by
    refine IsMean.congr (IsMean.const_mul C⁻¹ hM) fun t ht => ?_
    exact (hconc.heatRate_affine C⁻¹ 0 ht).symm
  exact a_joint H hC hflow hr hm hP hPpos

/-- Corollary 6.4, absorption: the concentration is 0 at `G`, and `C` in the entering fluid and at the other walls that
are not tight. `M` is the mean amount that `G` absorbs per time. -/
theorem corollary_6_4_absorption {hW : ℝ} {W : EdgedWalls D rho hW} (H : JointWalls D alpha mu rho h c1 c2 W) {C M : ℝ}
    (hC : 0 < C) {conc : ℝ → E3 → ℝ} (hconc : IsHeatFlowWith D alpha u In (fun t z ↦ C * (1 - unitTemp D t z)) conc)
    (hrange : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ conc t x ∧ conc t x ≤ C)
    (hM : IsMean (fun t ↦ -(alpha * ∫ z in D.G, D.normalDeriv (conc t) z ∂D.surf)) M)
    (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) :
    M ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C *
      (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ) := by
  have hflow : IsHeatFlow D alpha u (fun t x => -C⁻¹ * conc t x + 1) := by
    refine ⟨In, ?_⟩
    have k : IsHeatFlowWith D alpha u In (fun t z => -C⁻¹ * (C * (1 - unitTemp D t z)) + 1)
        (fun t x => -C⁻¹ * conc t x + 1) := hconc.affine (-C⁻¹) 1
    have e : (fun (t : ℝ) (z : D.Bd) => -C⁻¹ * (C * (1 - unitTemp D t z)) + 1) = unitTemp D := by
      funext t z
      rw [neg_mul, inv_mul_cancel_left₀ hC.ne']
      ring
    rw [e] at k
    exact k
  have hr : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ -C⁻¹ * conc t x + 1 ∧ -C⁻¹ * conc t x + 1 ≤ 1 := by
    intro hn t ht x hx
    obtain ⟨k1, k2⟩ := a_rng hC (hrange hn t ht x hx).1 (hrange hn t ht x hx).2
    rw [neg_mul]
    constructor
    · linarith
    · linarith
  have hm : IsMean (heatRate D alpha (fun t x => -C⁻¹ * conc t x + 1)) (C⁻¹ * M) := by
    refine IsMean.congr (IsMean.const_mul C⁻¹ hM) fun t ht => ?_
    show C⁻¹ * -(alpha * ∫ z in D.G, D.normalDeriv (conc t) z ∂D.surf)
      = heatRate D alpha (fun t x => -C⁻¹ * conc t x + 1) t
    rw [hconc.heatRate_affine (-C⁻¹) 1 ht]
    unfold heatRate
    ring
  exact a_joint H hC hflow hr hm hP hPpos

end HeatLimit
