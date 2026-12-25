-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The comparison of temperatures (maximum principle), proved by the energy of the negative part -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd}

/-- `w` is carried and conducted like a temperature, and is not negative at the inlets and on the walls outside `G` that
are not insulated. Nothing is said about `G`. -/
structure IsDifference (D : Device) (alpha : ℝ) (u : ℝ → E3 → E3) (In : ℝ → Set D.Bd) (w : ℝ → E3 → ℝ) : Prop where
  smooth : ∀ t > 0, ContDiffOn ℝ 2 (w t) D.Om
  heat : ∀ t > 0, ∀ x ∈ D.Om,
    deriv (fun r ↦ w r x) t + ⟪u t x, gradient (w t) x⟫ = alpha * divergence (gradient (w t)) x
  insulated : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.Ins → D.normalDeriv (w t) z = 0
  cold : ∀ t > 0, ∀ z ∈ D.Cold, 0 ≤ w t (D.pos z)
  inlet : ∀ t > 0, ∀ z ∈ D.Op, z ∈ In t → 0 ≤ w t (D.pos z)
  outlet : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.Op → z ∉ In t →
    0 ≤ ⟪u t (D.pos z), D.normal z⟫ ∧ D.normalDeriv (w t) z = 0
  regular : IsRegularNeg D u w

private theorem cmp_inner_eq_sum (v w : E3) : ⟪v, w⟫ = ∑ i : Fin 3, v i * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem cmp_gradient_apply (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    inner_gradient_left
  have h2 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ = gradient f x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  exact h2.symm.trans h1

private theorem cmp_divergence_smul {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y ↦ f y • F y) x = f x * divergence F x + ⟪gradient f x, F x⟫ := by
  have h : fderiv ℝ (fun y ↦ f y • F y) x = f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x) :=
    (hf.hasFDerivAt.smul hF.hasFDerivAt).fderiv
  have h1 : divergence (fun y ↦ f y • F y) x
      = ∑ i : Fin 3, (f x * fderiv ℝ F x (EuclideanSpace.single i 1) i
          + fderiv ℝ f x (EuclideanSpace.single i 1) * F x i) :=
    Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : E3 →L[ℝ] E3 ↦ L (EuclideanSpace.single i 1) i) h
  have h2 : ⟪gradient f x, F x⟫ = ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.single i 1) * F x i := by
    rw [cmp_inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun r : ℝ ↦ r * F x i) (cmp_gradient_apply f x i)
  rw [h1, h2, Finset.sum_add_distrib]
  simp only [divergence, Finset.mul_sum]

private theorem cmp_gradient_differentiableAt {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    hf.fderiv_right (m := 1) (by first | exact one_add_one_eq_two.le | norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt one_ne_zero
  refine differentiableAt_euclidean.2 fun i ↦ ?_
  have h3 : (fun y ↦ gradient f y i) = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ cmp_gradient_apply f y i
  have h4 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x :=
    h2.clm_apply (differentiableAt_const _)
  have h5 : DifferentiableAt ℝ (fun y ↦ gradient f y i) x := by
    rw [h3]
    exact h4
  exact h5

private theorem cmp_divergence_congr {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    divergence F x = divergence G x :=
  Finset.sum_congr rfl fun i _ ↦
    congrArg (fun L : E3 →L[ℝ] E3 ↦ L (EuclideanSpace.single i 1) i) h.fderiv_eq

private theorem cmp_divergence_sub {F G : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y - G y) x = divergence F x - divergence G x := by
  have h1 : divergence (fun y ↦ F y - G y) x
      = ∑ i : Fin 3, (fderiv ℝ F x (EuclideanSpace.single i 1) i
          - fderiv ℝ G x (EuclideanSpace.single i 1) i) :=
    Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : E3 →L[ℝ] E3 ↦ L (EuclideanSpace.single i 1) i) (fderiv_fun_sub hF hG)
  exact h1.trans (by simp only [divergence, Finset.sum_sub_distrib])

private theorem cmp_divergence_const_smul {F : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x) (a : ℝ) :
    divergence (fun y ↦ a • F y) x = a * divergence F x := by
  have h1 : divergence (fun y ↦ a • F y) x
      = ∑ i : Fin 3, a * fderiv ℝ F x (EuclideanSpace.single i 1) i :=
    Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : E3 →L[ℝ] E3 ↦ L (EuclideanSpace.single i 1) i) (fderiv_fun_const_smul hF a)
  exact h1.trans (by simp only [divergence, Finset.mul_sum])

private theorem cmp_gradient_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  unfold gradient
  rw [fderiv_fun_sub hf hg, map_sub]

private theorem cmp_gradient_affine {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (a b : ℝ) :
    gradient (fun y ↦ a * f y + b) x = a • gradient f x := by
  have h : fderiv ℝ (fun y ↦ a * f y + b) x = a • fderiv ℝ f x :=
    ((hf.hasFDerivAt.const_mul a).add_const b).fderiv
  ext i
  have e1 : gradient (fun y ↦ a * f y + b) x i = (a • fderiv ℝ f x) (EuclideanSpace.single i 1) :=
    (cmp_gradient_apply (fun y ↦ a * f y + b) x i).trans
      (congrArg (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) h)
  have e2 : (a • fderiv ℝ f x) (EuclideanSpace.single i 1) = a * gradient f x i :=
    (congrArg (fun r : ℝ ↦ a * r) (cmp_gradient_apply f x i)).symm
  exact e1.trans e2

private theorem cmp_lipschitzOn_min {f : E3 → ℝ} {K : ℝ≥0} {s : Set E3} (hf : LipschitzOnWith K f s) :
    LipschitzOnWith K (fun y ↦ min (f y) 0) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 : |f x - f y| ≤ K * dist x y := by
    have h := hf.dist_le_mul x hx y hy
    rwa [Real.dist_eq] at h
  have h2 : |min (f x) 0 - min (f y) 0| ≤ |f x - f y| := by
    have h := abs_min_sub_min_le_max (f x) 0 (f y) 0
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
  have h3 : dist (min (f x) 0) (min (f y) 0) ≤ K * dist x y := by
    rw [Real.dist_eq]
    exact h2.trans h1
  exact h3

private theorem cmp_min_ae_differentiableAt {s : Set E3} (hs : IsOpen s) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ 2 f s) :
    ∀ᵐ x ∂(volume : Measure E3).restrict s, DifferentiableAt ℝ (fun y ↦ min (f y) 0) x := by
  rw [ae_restrict_iff' hs.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  have hx' : ¬ (x ∈ s → DifferentiableAt ℝ (fun y ↦ min (f y) 0) x) := hx
  have hxs : x ∈ s := by
    by_contra hn
    exact hx' fun h ↦ absurd h hn
  have h1 : ContDiffAt ℝ 1 f x :=
    (hf.contDiffAt (hs.mem_nhds hxs)).of_le (by first | exact one_le_two | norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᵐ y ∂(volume : Measure E3), y ∈ t → DifferentiableWithinAt ℝ (fun y ↦ min (f y) 0) t y :=
    (cmp_lipschitzOn_min hK).ae_differentiableWithinAt_of_mem
  rw [ae_iff] at h2
  refine ⟨_, inter_mem_nhdsWithin _ (interior_mem_nhds.2 ht), measure_mono_null ?_ h2⟩
  intro y hy
  have hy1 : ¬ (y ∈ s → DifferentiableAt ℝ (fun y ↦ min (f y) 0) y) := hy.1
  have hy2 : y ∈ interior t := hy.2
  show ¬ (y ∈ t → DifferentiableWithinAt ℝ (fun y ↦ min (f y) 0) t y)
  intro hy3
  exact hy1 fun _ ↦ (hy3 (interior_subset hy2)).differentiableAt (mem_interior_iff_mem_nhds.1 hy2)

private theorem cmp_gradient_min_of_neg {f : E3 → ℝ} {x : E3} (hf : ContinuousAt f x) (hx : f x < 0) :
    gradient (fun y ↦ min (f y) 0) x = gradient f x := by
  have h : (fun y ↦ min (f y) 0) =ᶠ[𝓝 x] f := by
    filter_upwards [hf.preimage_mem_nhds (Iio_mem_nhds hx)] with y hy
    have hy' : f y < 0 := hy
    exact min_eq_left hy'.le
  unfold gradient
  rw [h.fderiv_eq]

private theorem cmp_gradient_min_of_nonneg {f : E3 → ℝ} {x : E3} (hx : 0 ≤ f x) :
    gradient (fun y ↦ min (f y) 0) x = 0 := by
  have h0 : ∀ᶠ y in 𝓝 x, min (f y) 0 ≤ min (f x) 0 := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [min_eq_right hx]
    exact min_le_right _ _
  have h : IsLocalMax (fun y ↦ min (f y) 0) x := h0
  unfold gradient
  rw [h.fderiv_eq_zero, map_zero]

/-- The heat equation times the negative part, at one point. -/
private theorem cmp_pointwise {f : E3 → ℝ} {v : E3 → E3} {x : E3} {wt al : ℝ} {S : Set E3}
    (hf : ContDiffAt ℝ 2 f x) (hv : DifferentiableAt ℝ v x) (hdiv : divergence v x = 0)
    (hheat : wt + ⟪v x, gradient f x⟫ = al * divergence (gradient f) x)
    (hm : DifferentiableAt ℝ (fun y ↦ min (f y) 0) x) (hS : x ∈ S ↔ f x < 0) :
    min (f x) 0 * wt
      = al * (divergence (fun y ↦ min (f y) 0 • gradient f y) x
          - S.indicator (fun y ↦ ‖gradient f y‖ ^ 2) x)
        - 1 / 2 * divergence (fun y ↦ (min (f y) 0 ^ 2) • v y) x := by
  have hmv : DifferentiableAt ℝ (fun y ↦ min (f y) 0 • v y) x := hm.smul hv
  have h1 : divergence (fun y ↦ min (f y) 0 • gradient f y) x
      = min (f x) 0 * divergence (gradient f) x + ⟪gradient (fun y ↦ min (f y) 0) x, gradient f x⟫ :=
    cmp_divergence_smul hm (cmp_gradient_differentiableAt hf)
  have h2 : divergence (fun y ↦ min (f y) 0 • v y) x
      = min (f x) 0 * divergence v x + ⟪gradient (fun y ↦ min (f y) 0) x, v x⟫ :=
    cmp_divergence_smul hm hv
  have h3 : divergence (fun y ↦ min (f y) 0 • (min (f y) 0 • v y)) x
      = min (f x) 0 * divergence (fun y ↦ min (f y) 0 • v y) x
        + ⟪gradient (fun y ↦ min (f y) 0) x, min (f x) 0 • v x⟫ :=
    cmp_divergence_smul hm hmv
  have h4 : (fun y ↦ (min (f y) 0 ^ 2) • v y) = fun y ↦ min (f y) 0 • (min (f y) 0 • v y) := by
    funext y
    rw [pow_two, mul_smul]
  rw [h4, h1, h3, h2, hdiv, real_inner_smul_right]
  rcases lt_or_ge (f x) 0 with hx | hx
  · have hi : S.indicator (fun y ↦ ‖gradient f y‖ ^ 2) x = ‖gradient f x‖ ^ 2 :=
      indicator_of_mem (hS.2 hx) _
    have hc : ⟪gradient f x, v x⟫ = ⟪v x, gradient f x⟫ := real_inner_comm _ _
    rw [hi, cmp_gradient_min_of_neg hf.continuousAt hx, min_eq_left hx.le, real_inner_self_eq_norm_sq, hc]
    linear_combination f x * hheat
  · have hi : S.indicator (fun y ↦ ‖gradient f y‖ ^ 2) x = 0 :=
      indicator_of_notMem (fun h ↦ absurd (hS.1 h) (not_lt.2 hx)) _
    rw [hi, cmp_gradient_min_of_nonneg hx, min_eq_right hx, inner_zero_left, inner_zero_left]
    ring

private theorem cmp_integral_comb {nu : Measure E3} {a f g h : E3 → ℝ} {al : ℝ}
    (hae : ∀ᵐ x ∂nu, a x = al * (f x - g x) - 1 / 2 * h x) (hf : Integrable f nu) (hg : Integrable g nu)
    (hh : Integrable h nu) :
    ∫ x, a x ∂nu = al * ((∫ x, f x ∂nu) - ∫ x, g x ∂nu) - 1 / 2 * ∫ x, h x ∂nu := by
  have e1 : ∫ x, a x ∂nu = ∫ x, (al * (f x - g x) - 1 / 2 * h x) ∂nu := integral_congr_ae hae
  have e2 : ∫ x, (al * (f x - g x) - 1 / 2 * h x) ∂nu
      = (∫ x, al * (f x - g x) ∂nu) - ∫ x, 1 / 2 * h x ∂nu :=
    integral_sub ((hf.sub' hg).const_mul al) (hh.const_mul (1 / 2))
  have e3 : ∫ x, (f x - g x) ∂nu = (∫ x, f x ∂nu) - ∫ x, g x ∂nu := integral_sub hf hg
  rw [e1, e2, integral_const_mul, integral_const_mul, e3]

/-- The energy of the negative part changes at most by what is conducted through `G`. -/
theorem IsDifference.energy {w : ℝ → E3 → ℝ} (hu : IsFlow D u) (halpha : 0 < alpha)
    (hw : IsDifference D alpha u In w) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t
      ≤ alpha * ∫ z in D.G, min (w t (D.pos z)) 0 * D.normalDeriv (w t) z ∂D.surf := by
  have hO : MeasurableSet D.Om := D.isOpen_Om.measurableSet
  obtain ⟨hg1, -, hg3⟩ := hw.regular.div_grad t ht
  obtain ⟨hf1, -, hf3⟩ := hw.regular.div_flow t ht
  have hg3' : ∫ x in D.Om, divergence (fun y ↦ min (w t y) 0 • gradient (w t) y) x
      = ∫ z, min (w t (D.pos z)) 0 * D.normalDeriv (w t) z ∂D.surf := hg3
  have hf3' : ∫ x in D.Om, divergence (fun y ↦ (min (w t y) 0 ^ 2) • u t y) x
      = ∫ z, min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf := hf3
  obtain ⟨S, hS⟩ : ∃ S : Set E3, S = D.Om ∩ w t ⁻¹' Iio 0 := ⟨_, rfl⟩
  have hSo : IsOpen S := by
    rw [hS]
    exact (hw.smooth t ht).continuousOn.isOpen_inter_preimage D.isOpen_Om isOpen_Iio
  have hSm : ∀ x ∈ D.Om, (x ∈ S ↔ w t x < 0) := by
    intro x hx
    rw [hS]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  have hind : Integrable (S.indicator fun y ↦ ‖gradient (w t) y‖ ^ 2) (volume.restrict D.Om) := by
    have h1 := hw.regular.grad_sq t ht
    have h2 : Integrable (fun y ↦ ‖gradient (w t) y‖ ^ 2) (volume.restrict D.Om) :=
      (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
    exact h2.indicator hSo.measurableSet
  have hind0 : 0 ≤ ∫ x in D.Om, S.indicator (fun y ↦ ‖gradient (w t) y‖ ^ 2) x :=
    integral_nonneg fun x ↦ indicator_nonneg (fun y _ ↦ sq_nonneg _) x
  have hae : ∀ᵐ x ∂volume.restrict D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t
      = alpha * (divergence (fun y ↦ min (w t y) 0 • gradient (w t) y) x
          - S.indicator (fun y ↦ ‖gradient (w t) y‖ ^ 2) x)
        - 1 / 2 * divergence (fun y ↦ (min (w t y) 0 ^ 2) • u t y) x := by
    filter_upwards [cmp_min_ae_differentiableAt D.isOpen_Om (hw.smooth t ht), ae_restrict_mem hO] with x hm hx
    have hn := D.isOpen_Om.mem_nhds hx
    exact cmp_pointwise ((hw.smooth t ht).contDiffAt hn)
      (((hu.flow_smooth t ht).contDiffAt hn).differentiableAt one_ne_zero)
      (hu.flow_div t ht x hx) (hw.heat t ht x hx) hm (hSm x hx)
  have e : ∫ x in D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t
      = alpha * ((∫ x in D.Om, divergence (fun y ↦ min (w t y) 0 • gradient (w t) y) x)
          - ∫ x in D.Om, S.indicator (fun y ↦ ‖gradient (w t) y‖ ^ 2) x)
        - 1 / 2 * ∫ x in D.Om, divergence (fun y ↦ (min (w t y) 0 ^ 2) • u t y) x :=
    cmp_integral_comb hae hg1 hind hf1
  have hb : ∀ᵐ z ∂D.surf, (z ∉ D.G → min (w t (D.pos z)) 0 * D.normalDeriv (w t) z = 0) ∧
      0 ≤ min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫ := by
    filter_upwards [D.covers, hw.insulated t ht, hw.outlet t ht] with z hz hi ho
    have hz' : z ∈ D.walls ∨ z ∈ D.Op := hz
    constructor
    · intro hG
      rcases hz with ((h | h) | h) | h
      · exact absurd h hG
      · rw [hi h, mul_zero]
      · rw [min_eq_right (hw.cold t ht z h), zero_mul]
      · by_cases hin : z ∈ In t
        · rw [min_eq_right (hw.inlet t ht z h hin), zero_mul]
        · rw [(ho h hin).2, mul_zero]
    · rcases hz' with h | h
      · have h0 : min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫ = 0 := by
          rw [hu.flow_wall t ht z h, inner_zero_left, mul_zero]
        exact h0.ge
      · by_cases hin : z ∈ In t
        · have h0 : min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫ = 0 := by
            rw [min_eq_right (hw.inlet t ht z h hin), zero_pow two_ne_zero, zero_mul]
          exact h0.ge
        · exact mul_nonneg (sq_nonneg _) (ho h hin).1
  have hb1 : ∫ z in D.G, min (w t (D.pos z)) 0 * D.normalDeriv (w t) z ∂D.surf
      = ∫ z, min (w t (D.pos z)) 0 * D.normalDeriv (w t) z ∂D.surf :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (hb.mono fun z hz ↦ hz.1)
  have hb2 : 0 ≤ ∫ z, min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf :=
    integral_nonneg_of_ae (hb.mono fun z hz ↦ hz.2)
  have hpos := mul_nonneg halpha.le hind0
  rw [e, hg3', hf3', hb1, mul_sub]
  linarith

/-- If `w ≥ 0` on `G` and at the start, then `w ≥ 0` at all times. -/
theorem IsDifference.nonneg {w : ℝ → E3 → ℝ} (hu : IsFlow D u) (halpha : 0 < alpha)
    (hw : IsDifference D alpha u In w) (hG : ∀ t > 0, ∀ z ∈ D.G, 0 ≤ w t (D.pos z)) (h0 : ∀ x ∈ D.Om, 0 ≤ w 0 x) :
    ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ w t x := by
  intro tau htau x hx
  by_contra hneg
  rw [not_le] at hneg
  have hO : MeasurableSet D.Om := D.isOpen_Om.measurableSet
  have heq := (hw.regular.time tau htau.le).2
  have hE : ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t ≤ 0 := by
    rw [intervalIntegral.integral_of_le htau.le]
    refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
    have h1 : ∫ z in D.G, min (w t (D.pos z)) 0 * D.normalDeriv (w t) z ∂D.surf = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      rw [min_eq_right (hG t ht.1 z hz), zero_mul]
    have h2 := IsDifference.energy hu halpha hw ht.1
    rw [h1, mul_zero] at h2
    exact h2
  have hstart : ∫ x in D.Om, min (w 0 x) 0 ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [min_eq_right (h0 y hy), zero_pow two_ne_zero]
  have h5 := heq.symm.trans_le hE
  rw [hstart] at h5
  have hnn : 0 ≤ ∫ x in D.Om, min (w tau x) 0 ^ 2 := integral_nonneg fun y ↦ sq_nonneg _
  have h00 : ∫ x in D.Om, min (w tau x) 0 ^ 2 = 0 := le_antisymm (by linarith) hnn
  have hz : ∀ᵐ y ∂volume.restrict D.Om, min (w tau y) 0 ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (f := fun y ↦ min (w tau y) 0 ^ 2) (fun y ↦ sq_nonneg _)
      (hw.regular.value_sq tau htau.le)).1 h00
  rw [ae_restrict_iff' hO, ae_iff] at hz
  have hSo : IsOpen (D.Om ∩ w tau ⁻¹' Iio 0) :=
    (hw.smooth tau htau).continuousOn.isOpen_inter_preimage D.isOpen_Om isOpen_Iio
  have hnull : volume (D.Om ∩ w tau ⁻¹' Iio 0) = 0 := by
    refine measure_mono_null ?_ hz
    intro y hy
    show ¬ (y ∈ D.Om → min (w tau y) 0 ^ 2 = 0)
    intro h
    have h2 := h hy.1
    have h3 : w tau y < 0 := hy.2
    rw [min_eq_left h3.le] at h2
    exact h3.ne ((pow_eq_zero_iff two_ne_zero).1 h2)
  exact hSo.measure_ne_zero volume ⟨x, hx, hneg⟩ hnull

variable {Tb1 Tb2 : ℝ → D.Bd → ℝ} {T1 T2 : ℝ → E3 → ℝ}

private theorem cmp_differentiableAt (D : Device) {f : E3 → ℝ} (hf : ContDiffOn ℝ 2 f D.Om) {x : E3}
    (hx : x ∈ D.Om) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt two_ne_zero

private theorem cmp_normalDeriv_eq {f : E3 → ℝ} {z : D.Bd} {d : ℝ}
    (h : Tendsto (fun s : ℝ ↦ ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫) (𝓝[>] 0) (𝓝 d)) :
    D.normalDeriv f z = d := h.limUnder_eq

private theorem cmp_normal_sub {f g : E3 → ℝ} {z : D.Bd} {d1 d2 : ℝ}
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.pos z - s • D.normal z ∈ D.Om)
    (hf : ContDiffOn ℝ 2 f D.Om) (hg : ContDiffOn ℝ 2 g D.Om)
    (h1 : Tendsto (fun s : ℝ ↦ ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫) (𝓝[>] 0) (𝓝 d1))
    (h2 : Tendsto (fun s : ℝ ↦ ⟪gradient g (D.pos z - s • D.normal z), D.normal z⟫) (𝓝[>] 0) (𝓝 d2)) :
    D.normalDeriv (fun x ↦ f x - g x) z = d1 - d2 := by
  have he : ∀ s : ℝ, D.pos z - s • D.normal z ∈ D.Om →
      ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫ - ⟪gradient g (D.pos z - s • D.normal z), D.normal z⟫
        = ⟪gradient (fun x ↦ f x - g x) (D.pos z - s • D.normal z), D.normal z⟫ := by
    intro s hs
    rw [cmp_gradient_sub (cmp_differentiableAt D hf hs) (cmp_differentiableAt D hg hs), inner_sub_left]
  exact cmp_normalDeriv_eq ((h1.sub h2).congr' (hin.mono he))

private theorem cmp_normal_affine {f : E3 → ℝ} {z : D.Bd} {d1 : ℝ} (a b : ℝ)
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.pos z - s • D.normal z ∈ D.Om) (hf : ContDiffOn ℝ 2 f D.Om)
    (h1 : Tendsto (fun s : ℝ ↦ ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫) (𝓝[>] 0) (𝓝 d1)) :
    D.normalDeriv (fun x ↦ a * f x + b) z = a * d1 := by
  have he : ∀ s : ℝ, D.pos z - s • D.normal z ∈ D.Om →
      a * ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫
        = ⟪gradient (fun x ↦ a * f x + b) (D.pos z - s • D.normal z), D.normal z⟫ := by
    intro s hs
    rw [cmp_gradient_affine (cmp_differentiableAt D hf hs), real_inner_smul_left]
  exact cmp_normalDeriv_eq ((h1.const_mul a).congr' (hin.mono he))

private theorem cmp_hasDerivAt_normal {g : E3 → ℝ} {p n : E3} {s : ℝ}
    (hg : DifferentiableAt ℝ g (p - s • n)) :
    HasDerivAt (fun r : ℝ ↦ g (p - r • n)) (-⟪gradient g (p - s • n), n⟫) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ p - r • n) (-n) s := by
    have h := ((hasDerivAt_id' s).smul_const n).const_sub p
    rw [one_smul] at h
    exact h
  have h2 : HasDerivAt (g ∘ fun r : ℝ ↦ p - r • n) (fderiv ℝ g (p - s • n) (-n)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ p - r • n) s hg.hasFDerivAt h1
  have h3 : fderiv ℝ g (p - s • n) (-n) = -⟪gradient g (p - s • n), n⟫ := by
    rw [map_neg, inner_gradient_left]
  rw [h3] at h2
  exact h2

theorem IsHeatFlowWith.difference (h1 : IsHeatFlowWith D alpha u In Tb1 T1) (h2 : IsHeatFlowWith D alpha u In Tb2 T2)
    (hreg : IsRegularNeg D u fun t x ↦ T2 t x - T1 t x) (hle : ∀ t > 0, ∀ z ∈ D.Cold ∪ D.Op, Tb1 t z ≤ Tb2 t z) :
    IsDifference D alpha u In fun t x ↦ T2 t x - T1 t x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hreg⟩
  · intro t ht
    exact (h2.temp_smooth t ht).sub (h1.temp_smooth t ht)
  · intro t ht x hx
    have hn := D.isOpen_Om.mem_nhds hx
    have hs1 := h1.temp_smooth t ht
    have hs2 := h2.temp_smooth t ht
    have hd : deriv (fun r ↦ T2 r x - T1 r x) t = deriv (fun r ↦ T2 r x) t - deriv (fun r ↦ T1 r x) t :=
      deriv_fun_sub (h2.temp_time t ht x hx) (h1.temp_time t ht x hx)
    have hg : ∀ y ∈ D.Om, gradient (fun y ↦ T2 t y - T1 t y) y = gradient (T2 t) y - gradient (T1 t) y :=
      fun y hy ↦ cmp_gradient_sub (cmp_differentiableAt D hs2 hy) (cmp_differentiableAt D hs1 hy)
    have hc : gradient (fun y ↦ T2 t y - T1 t y) =ᶠ[𝓝 x] fun y ↦ gradient (T2 t) y - gradient (T1 t) y := by
      filter_upwards [hn] with y hy
      exact hg y hy
    have hdv : divergence (gradient (fun y ↦ T2 t y - T1 t y)) x
        = divergence (gradient (T2 t)) x - divergence (gradient (T1 t)) x :=
      (cmp_divergence_congr hc).trans (cmp_divergence_sub
        (cmp_gradient_differentiableAt (hs2.contDiffAt hn)) (cmp_gradient_differentiableAt (hs1.contDiffAt hn)))
    have e1 := h1.heat t ht x hx
    have e2 := h2.heat t ht x hx
    show deriv (fun r ↦ T2 r x - T1 r x) t + ⟪u t x, gradient (fun y ↦ T2 t y - T1 t y) x⟫
      = alpha * divergence (gradient (fun y ↦ T2 t y - T1 t y)) x
    rw [hdv, hd, hg x hx, inner_sub_right]
    linear_combination e2 - e1
  · intro t ht
    filter_upwards [D.inward, h1.regular.normal_limit t ht, h2.regular.normal_limit t ht, h1.insulated t ht,
      h2.insulated t ht] with z hin hl1 hl2 hi1 hi2 hz
    obtain ⟨d1, hd1⟩ := hl1
    obtain ⟨d2, hd2⟩ := hl2
    have k1 : d1 = 0 := (cmp_normalDeriv_eq hd1).symm.trans (hi1 hz)
    have k2 : d2 = 0 := (cmp_normalDeriv_eq hd2).symm.trans (hi2 hz)
    have k := cmp_normal_sub hin (h2.temp_smooth t ht) (h1.temp_smooth t ht) hd2 hd1
    exact k.trans (by linarith)
  · intro t ht z hz
    have e : T2 t (D.pos z) - T1 t (D.pos z) = Tb2 t z - Tb1 t z := by
      rw [h1.cold t ht z hz, h2.cold t ht z hz]
    exact (sub_nonneg.2 (hle t ht z (Or.inl hz))).trans_eq e.symm
  · intro t ht z hz hi
    have e : T2 t (D.pos z) - T1 t (D.pos z) = Tb2 t z - Tb1 t z := by
      rw [(h1.inlet t ht z hz hi).2, (h2.inlet t ht z hz hi).2]
    exact (sub_nonneg.2 (hle t ht z (Or.inr hz))).trans_eq e.symm
  · intro t ht
    filter_upwards [D.inward, h1.regular.normal_limit t ht, h2.regular.normal_limit t ht, h1.outlet t ht,
      h2.outlet t ht] with z hin hl1 hl2 ho1 ho2 hz hi
    obtain ⟨d1, hd1⟩ := hl1
    obtain ⟨d2, hd2⟩ := hl2
    have k1 : d1 = 0 := (cmp_normalDeriv_eq hd1).symm.trans (ho1 hz hi).2
    have k2 : d2 = 0 := (cmp_normalDeriv_eq hd2).symm.trans (ho2 hz hi).2
    have k := cmp_normal_sub hin (h2.temp_smooth t ht) (h1.temp_smooth t ht) hd2 hd1
    exact ⟨(ho1 hz hi).1, k.trans (by linarith)⟩

/-- A temperature minus a constant, and a constant minus a temperature. -/
theorem IsHeatFlowWith.difference_const (h1 : IsHeatFlowWith D alpha u In Tb1 T1) (aa bb : ℝ)
    (hreg : IsRegularNeg D u fun t x ↦ aa * T1 t x + bb) (hle : ∀ t > 0, ∀ z ∈ D.Cold ∪ D.Op, 0 ≤ aa * Tb1 t z + bb) :
    IsDifference D alpha u In fun t x ↦ aa * T1 t x + bb := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hreg⟩
  · intro t ht
    exact (contDiffOn_const.mul (h1.temp_smooth t ht)).add contDiffOn_const
  · intro t ht x hx
    have hn := D.isOpen_Om.mem_nhds hx
    have hs1 := h1.temp_smooth t ht
    have hd : deriv (fun r ↦ aa * T1 r x + bb) t = aa * deriv (fun r ↦ T1 r x) t :=
      (((h1.temp_time t ht x hx).hasDerivAt.const_mul aa).add_const bb).deriv
    have hg : ∀ y ∈ D.Om, gradient (fun y ↦ aa * T1 t y + bb) y = aa • gradient (T1 t) y :=
      fun y hy ↦ cmp_gradient_affine (cmp_differentiableAt D hs1 hy) aa bb
    have hc : gradient (fun y ↦ aa * T1 t y + bb) =ᶠ[𝓝 x] fun y ↦ aa • gradient (T1 t) y := by
      filter_upwards [hn] with y hy
      exact hg y hy
    have hdv : divergence (gradient (fun y ↦ aa * T1 t y + bb)) x = aa * divergence (gradient (T1 t)) x :=
      (cmp_divergence_congr hc).trans
        (cmp_divergence_const_smul (cmp_gradient_differentiableAt (hs1.contDiffAt hn)) aa)
    have e1 := h1.heat t ht x hx
    show deriv (fun r ↦ aa * T1 r x + bb) t + ⟪u t x, gradient (fun y ↦ aa * T1 t y + bb) x⟫
      = alpha * divergence (gradient (fun y ↦ aa * T1 t y + bb)) x
    rw [hdv, hd, hg x hx, real_inner_smul_right]
    linear_combination aa * e1
  · intro t ht
    filter_upwards [D.inward, h1.regular.normal_limit t ht, h1.insulated t ht] with z hin hl1 hi1 hz
    obtain ⟨d1, hd1⟩ := hl1
    have k1 : d1 = 0 := (cmp_normalDeriv_eq hd1).symm.trans (hi1 hz)
    have k := cmp_normal_affine aa bb hin (h1.temp_smooth t ht) hd1
    rw [k1, mul_zero] at k
    exact k
  · intro t ht z hz
    have e : aa * T1 t (D.pos z) + bb = aa * Tb1 t z + bb := by
      rw [h1.cold t ht z hz]
    exact (hle t ht z (Or.inl hz)).trans_eq e.symm
  · intro t ht z hz hi
    have e : aa * T1 t (D.pos z) + bb = aa * Tb1 t z + bb := by
      rw [(h1.inlet t ht z hz hi).2]
    exact (hle t ht z (Or.inr hz)).trans_eq e.symm
  · intro t ht
    filter_upwards [D.inward, h1.regular.normal_limit t ht, h1.outlet t ht] with z hin hl1 ho1 hz hi
    obtain ⟨d1, hd1⟩ := hl1
    have k1 : d1 = 0 := (cmp_normalDeriv_eq hd1).symm.trans (ho1 hz hi).2
    have k := cmp_normal_affine aa bb hin (h1.temp_smooth t ht) hd1
    rw [k1, mul_zero] at k
    exact ⟨(ho1 hz hi).1, k⟩

/-- Where `T1 ≤ T2` in the fluid and `T1 = T2` at a boundary point, the normal derivatives are ordered. -/
theorem IsHeatFlowWith.normalDeriv_le (h1 : IsHeatFlowWith D alpha u In Tb1 T1)
    (h2 : IsHeatFlowWith D alpha u In Tb2 T2) {t : ℝ} (ht : 0 < t) (hle : ∀ x ∈ D.Om, T1 t x ≤ T2 t x) :
    ∀ᵐ z ∂D.surf, z ∈ D.G ∪ D.Cold ∪ D.Op → T1 t (D.pos z) = T2 t (D.pos z) →
      D.normalDeriv (T2 t) z ≤ D.normalDeriv (T1 t) z := by
  filter_upwards [D.inward, h1.regular.normal_limit t ht, h2.regular.normal_limit t ht,
    h1.regular.trace t ht, h2.regular.trace t ht] with z hin hl1 hl2 ht1 ht2 hz heq
  obtain ⟨d1, hd1⟩ := hl1
  obtain ⟨d2, hd2⟩ := hl2
  rw [cmp_normalDeriv_eq hd1, cmp_normalDeriv_eq hd2]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s : ℝ ↦
      T2 t (D.pos z - s • D.normal z) - T1 t (D.pos z - s • D.normal z) := ⟨_, rfl⟩
  have hder : ∀ s : ℝ, D.pos z - s • D.normal z ∈ D.Om →
      HasDerivAt f (-⟪gradient (T2 t) (D.pos z - s • D.normal z), D.normal z⟫
        - -⟪gradient (T1 t) (D.pos z - s • D.normal z), D.normal z⟫) s := by
    intro s hs
    rw [hf]
    exact (cmp_hasDerivAt_normal (cmp_differentiableAt D (h2.temp_smooth t ht) hs)).sub
      (cmp_hasDerivAt_normal (cmp_differentiableAt D (h1.temp_smooth t ht) hs))
  have hfnn : ∀ s : ℝ, D.pos z - s • D.normal z ∈ D.Om → 0 ≤ f s := by
    intro s hs
    rw [hf]
    exact sub_nonneg.2 (hle _ hs)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := (ht2 hz).sub (ht1 hz)
    rw [heq, sub_self] at h
    rw [hf]
    exact h
  have h0 : ∀ᶠ r in 𝓝 (d1 - d2), r < 0 := Iio_mem_nhds (sub_neg.2 hlt)
  have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ⟪gradient (T1 t) (D.pos z - s • D.normal z), D.normal z⟫
      - ⟪gradient (T2 t) (D.pos z - s • D.normal z), D.normal z⟫ < 0 := (hd1.sub hd2).eventually h0
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hin.and hneg)
  have hδ' : 0 < δ := hδ
  have hsub' : ∀ s ∈ Ioo 0 δ, D.pos z - s • D.normal z ∈ D.Om ∧
      ⟪gradient (T1 t) (D.pos z - s • D.normal z), D.normal z⟫
        - ⟪gradient (T2 t) (D.pos z - s • D.normal z), D.normal z⟫ < 0 := fun s hs ↦ hsub hs
  have hanti : StrictAntiOn f (Ioo 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 δ)
      (fun s hs ↦ (hder s (hsub' s hs).1).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    rw [(hder s (hsub' s hs).1).deriv]
    have h := (hsub' s hs).2
    linarith
  have m4 : δ / 4 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have m2 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have k1 : f (δ / 2) < f (δ / 4) := hanti m4 m2 (by linarith)
  have k2 : 0 ≤ f (δ / 2) := hfnn _ (hsub' _ m2).1
  have hIoo : Ioo 0 (δ / 4) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨δ / 4, m4.1, Subset.rfl⟩
  have k3 : f (δ / 4) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hIoo] with s hs
    exact (hanti ⟨hs.1, hs.2.trans m4.2⟩ m4 hs.2).le
  linarith

end HeatLimit
