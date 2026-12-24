-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
import all HeatLimit.NormalEstimate

/-! # Two plates: the flow term near the faces, with limits along the normals only -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h k : ℝ} {u : ℝ → E3 → E3} {delta : E3 → ℝ}

/-- Steps 6 and 8 for a function that is 1 on `G` and smooth in the fluid. It is enough that it is continuous along
the normals up to the wall. The proof is that of `Faces.flow_term_of_eq_one`. -/
theorem Faces.flow_term_of_normal (W : Faces D rho h) (hHF : IsFlow D u) {temp : E3 → ℝ}
    (hsm : ContDiffOn ℝ 2 temp D.Om)
    (hct : ∀ y ∈ D.G, ContinuousOn (fun s : ℝ ↦ temp (D.pos y - s • D.normal y)) (Ico 0 (W.len y)))
    (hone : ∀ y ∈ D.G, temp (D.pos y) = 1) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in W.near, ENNReal.ofReal
        |(temp x - trial k rho h delta x) * ⟪u t x, gradient (trial k rho h delta) x⟫|
      ≤ ENNReal.ofReal (1 / (2 * k * Gam k rho h)) *
        (∫⁻ x in W.near, ENNReal.ofReal (‖gradient temp x - gradient (trial k rho h delta) x‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ x in W.near, ENNReal.ofReal (2 / 3 * strainSq (u t) x)) ^ (1 / 2 : ℝ) := by
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  obtain ⟨Cdel, hlip_del⟩ := hdelta
  have htr_cont : Continuous (trial k rho h delta) :=
    ((trial_isWeight hk hrho hh ⟨Cdel, hlip_del⟩).1.choose_spec).continuous
  have htr_m : Measurable (trial k rho h delta) := htr_cont.measurable
  have hgtr_m : Measurable (gradient (trial k rho h delta)) := measurable_gradient _
  have hgT_m : Measurable (gradient temp) := measurable_gradient _
  have hst_m : Measurable (strainSq (u t)) := measurable_strainSq _
  classical
  let Tm : E3 → ℝ := D.Om.piecewise temp 0
  let um : E3 → E3 := D.Om.piecewise (u t) 0
  have hTm : Measurable Tm :=
    ContinuousOn.measurable_piecewise hsm.continuousOn
      continuous_zero.continuousOn D.isOpen_Om.measurableSet
  have hum : Measurable um :=
    ContinuousOn.measurable_piecewise ((hHF.flow_cont t ht).mono subset_union_left)
      continuous_zero.continuousOn D.isOpen_Om.measurableSet
  let Flhs : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    |(Tm x - trial k rho h delta x) * ⟪um x, gradient (trial k rho h delta) x⟫|
  have hFlhs_m : Measurable Flhs :=
    (continuous_abs.measurable.comp ((hTm.sub htr_m).mul (measurable_inner_e3 hum hgtr_m))).ennreal_ofReal
  have hFlhs_eq : ∫⁻ x in W.near, ENNReal.ofReal
        |(temp x - trial k rho h delta x) * ⟪u t x, gradient (trial k rho h delta) x⟫| =
      ∫⁻ x in W.near, Flhs x := by
    refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
    have hxOm : x ∈ D.Om := W.near_subset hx
    have h1 : Tm x = temp x := Set.piecewise_eq_of_mem _ _ _ hxOm
    have h2 : um x = u t x := Set.piecewise_eq_of_mem _ _ _ hxOm
    dsimp only [Flhs]
    rw [h1, h2]
  let Frhs1 : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖gradient temp x - gradient (trial k rho h delta) x‖ ^ 2)
  have hFrhs1_m : Measurable Frhs1 := ((hgT_m.sub hgtr_m).norm.pow_const 2).ennreal_ofReal
  let Frhs2 : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 / 3 * strainSq (u t) x)
  have hFrhs2_m : Measurable Frhs2 := (measurable_const.mul hst_m).ennreal_ofReal
  let S : Set (D.Bd × ℝ) := {p | 0 < p.2 ∧ p.2 < W.len p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (W.measurable_len.comp measurable_fst))
  let pt : D.Bd → ℝ → E3 := fun y s ↦ D.pos y - s • D.normal y
  have hpt_m : Measurable (Function.uncurry pt) :=
    (D.measurable_pos.comp measurable_fst).sub
      (measurable_snd.smul (D.measurable_normal.comp measurable_fst))
  have hprofm : Measurable (prof k rho) := by unfold prof xi; fun_prop
  let ff : D.Bd → ℝ → ℝ := fun y s ↦ if s ∈ Ioo 0 (W.len y) then Tm (pt y s) - trial k rho h delta (pt y s) else 0
  let df : D.Bd → ℝ → ℝ := fun y s ↦
    if s ∈ Ioo 0 (W.len y) then ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h else 0
  let vv : D.Bd → ℝ → ℝ := fun y s ↦ if s ∈ Ioo 0 (W.len y) then ⟪um (pt y s), -D.normal y⟫ else 0
  let dv : D.Bd → ℝ → ℝ := fun y s ↦
    if s ∈ Ioo 0 (W.len y) then ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ else 0
  have hffm : Measurable (Function.uncurry ff) := by
    have heq : Function.uncurry ff = S.indicator fun p ↦ Tm (pt p.1 p.2) - trial k rho h delta (pt p.1 p.2) := by
      ext ⟨y, s⟩; simp [ff, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    exact ((hTm.comp hpt_m).sub (htr_m.comp hpt_m)).indicator hSm
  have hdfm : Measurable (Function.uncurry df) := by
    have heq : Function.uncurry df = S.indicator fun p ↦
        ⟪gradient temp (pt p.1 p.2), -D.normal p.1⟫ + prof k rho p.2 / Gam k rho h := by
      ext ⟨y, s⟩; simp [df, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    refine Measurable.indicator ?_ hSm
    exact (measurable_inner_e3 (hgT_m.comp hpt_m) (D.measurable_normal.comp measurable_fst).neg).add
      ((hprofm.comp measurable_snd).div_const _)
  have hvvm : Measurable (Function.uncurry vv) := by
    have heq : Function.uncurry vv = S.indicator fun p ↦ ⟪um (pt p.1 p.2), -D.normal p.1⟫ := by
      ext ⟨y, s⟩; simp [vv, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    exact (measurable_inner_e3 (hum.comp hpt_m) (D.measurable_normal.comp measurable_fst).neg).indicator hSm
  have hdvm : Measurable (Function.uncurry dv) := by
    have heq : Function.uncurry dv = S.indicator fun p ↦
        ⟪fderiv ℝ (u t) (pt p.1 p.2) (-D.normal p.1), -D.normal p.1⟫ := by
      ext ⟨y, s⟩; simp [dv, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    refine Measurable.indicator ?_ hSm
    have hclm : Measurable fun p : D.Bd × ℝ ↦ fderiv ℝ (u t) (pt p.1 p.2) (-D.normal p.1) :=
      measurable_clm_apply_e3 ((measurable_fderiv ℝ (u t)).comp hpt_m) (D.measurable_normal.comp measurable_fst).neg
    exact measurable_inner_e3 hclm (D.measurable_normal.comp measurable_fst).neg
  have hff0 : ∀ y ∈ D.G, ff y 0 = 0 := fun y _ ↦ by simp [ff]
  have hvv0 : ∀ y ∈ D.G, vv y 0 = 0 := fun y _ ↦ by simp [vv]
  have hffc : ∀ y ∈ D.G, ContinuousOn (ff y) (Ico 0 (W.len y)) := by
    intro y hy
    let g : ℝ → ℝ := fun s ↦ temp (pt y s) - trial k rho h delta (pt y s)
    have hpt_cont : Continuous (pt y) := continuous_const.sub (continuous_id.smul continuous_const)
    have hg_cont : ContinuousOn g (Ico 0 (W.len y)) :=
      (hct y hy).sub (htr_cont.comp hpt_cont).continuousOn
    refine hg_cont.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · have hT0 : temp (D.pos y) = 1 := hone y hy
      have hdel0 : delta (D.pos y) = 0 := W.delta_wall ⟨Cdel, hlip_del⟩ hnear y hy
      have htr0 : trial k rho h delta (D.pos y) = 1 := by
        rw [trial_of_mem hk hrho hh (by rw [hdel0]) (by rw [hdel0]; exact hh.le), hdel0]
        simp [Gam]
      simp [ff, g, pt, hT0, htr0]
    · have hs' : s ∈ Ioo 0 (W.len y) := ⟨hpos, hs.2⟩
      have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs')
      have hTm_eq : Tm (pt y s) = temp (pt y s) := Set.piecewise_eq_of_mem _ _ _ hxOm
      dsimp only [ff, g]
      rw [ite_eq_left hs', hTm_eq]
  have hvvc : ∀ y ∈ D.G, ContinuousOn (vv y) (Ico 0 (W.len y)) := by
    intro y hy
    let g : ℝ → ℝ := fun s ↦ ⟪u t (pt y s), -D.normal y⟫
    have hpt_cont : Continuous (pt y) := continuous_const.sub (continuous_id.smul continuous_const)
    have hpt_mem : MapsTo (pt y) (Ico 0 (W.len y)) (D.Om ∪ D.pos '' D.walls) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · right; simp [pt]; exact mem_image_of_mem D.pos (Or.inl (Or.inl hy))
      · left; exact W.near_subset (W.mem_near y hy s ⟨hpos, hs.2⟩)
    have hg_cont : ContinuousOn g (Ico 0 (W.len y)) :=
      ((hHF.flow_cont t ht).comp hpt_cont.continuousOn hpt_mem).inner continuousOn_const
    refine hg_cont.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · have hu0 : u t (D.pos y) = 0 := hHF.flow_wall t ht y (Or.inl (Or.inl hy))
      simp [vv, g, pt, hu0]
    · have hs' : s ∈ Ioo 0 (W.len y) := ⟨hpos, hs.2⟩
      have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs')
      have hum_eq : um (pt y s) = u t (pt y s) := Set.piecewise_eq_of_mem _ _ _ hxOm
      dsimp only [vv, g]
      rw [ite_eq_left hs', hum_eq]
  have hffd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (ff y) (df y s) s := by
    intro y hy s hs
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs)
    have hT_diff : DifferentiableAt ℝ temp (pt y s) :=
      ((hsm).differentiableOn (by norm_num)).differentiableAt (D.isOpen_Om.mem_nhds hxOm)
    have hpt_der : HasDerivAt (pt y) (-D.normal y) s := by
      have h0 := (hasDerivAt_const s (D.pos y)).sub ((hasDerivAt_id s).smul_const (D.normal y))
      rw [zero_sub, one_smul] at h0
      exact h0
    have hT_der : HasDerivAt (fun r ↦ temp (pt y r)) ⟪gradient temp (pt y s), -D.normal y⟫ s := by
      have h1 := hT_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hpt_der
      rw [InnerProductSpace.toDual_apply_apply] at h1
      exact h1
    have hGam_der : HasDerivAt (fun r ↦ 1 - Gam k rho r / Gam k rho h) (-(prof k rho s / Gam k rho h)) s := by
      have h2 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_Gam k rho s hrho hs.1).div_const (Gam k rho h))
      rw [zero_sub] at h2
      exact h2
    have hg_der : HasDerivAt (fun r ↦ temp (pt y r) - (1 - Gam k rho r / Gam k rho h))
        (⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h) s := by
      have h3 := hT_der.sub hGam_der
      rw [sub_neg_eq_add] at h3
      exact h3
    have hdf_eq : df y s = ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h := by
      dsimp only [df]; rw [ite_eq_left hs]
    rw [hdf_eq]
    refine hg_der.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have hrOm : pt y r ∈ D.Om := W.near_subset (W.mem_near y hy r hr)
    have hdel : delta (pt y r) = r := hnear y hy r hr
    have htr_eq : trial k rho h delta (pt y r) = 1 - Gam k rho r / Gam k rho h := by
      rw [trial_of_mem hk hrho hh (by rw [hdel]; exact hr.1.le)
        (by rw [hdel]; exact hr.2.le.trans (W.len_le y hy)), hdel]
    have hTm_eq : Tm (pt y r) = temp (pt y r) := Set.piecewise_eq_of_mem _ _ _ hrOm
    dsimp only [ff]
    rw [ite_eq_left hr, hTm_eq, htr_eq]
  have hvvd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (vv y) (dv y s) s := by
    intro y hy s hs
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs)
    have hu_diff : DifferentiableAt ℝ (u t) (pt y s) :=
      ((hHF.flow_smooth t ht).differentiableOn one_ne_zero).differentiableAt (D.isOpen_Om.mem_nhds hxOm)
    have hpt_der : HasDerivAt (pt y) (-D.normal y) s := by
      have h0 := (hasDerivAt_const s (D.pos y)).sub ((hasDerivAt_id s).smul_const (D.normal y))
      rw [zero_sub, one_smul] at h0
      exact h0
    have hu_der : HasDerivAt (fun r ↦ u t (pt y r)) (fderiv ℝ (u t) (pt y s) (-D.normal y)) s :=
      hu_diff.hasFDerivAt.comp_hasDerivAt s hpt_der
    have hg_der : HasDerivAt (fun r ↦ ⟪u t (pt y r), -D.normal y⟫)
        ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ s := by
      have h1 := hu_der.inner ℝ (hasDerivAt_const s (-D.normal y))
      rw [inner_zero_right, zero_add] at h1
      exact h1
    have hdv_eq : dv y s = ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ := by
      dsimp only [dv]; rw [ite_eq_left hs]
    rw [hdv_eq]
    refine hg_der.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have hrOm : pt y r ∈ D.Om := W.near_subset (W.mem_near y hy r hr)
    have hum_eq : um (pt y r) = u t (pt y r) := Set.piecewise_eq_of_mem _ _ _ hrOm
    dsimp only [vv]
    rw [ite_eq_left hr, hum_eq]
  have hest := W.normal_estimate (k := k) hk hrho ff df vv dv hffm hdfm hvvm hdvm
    hff0 hffc hffd hvv0 hvvc hvvd
  rw [hFlhs_eq, W.tube Flhs hFlhs_m, W.tube Frhs1 hFrhs1_m, W.tube Frhs2 hFrhs2_m]
  have hae := W.gradient_delta ⟨Cdel, hlip_del⟩ hnear hle
  have hL_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Flhs (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ENNReal.ofReal (1 / Gam k rho h) *
        ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae, ae_restrict_mem D.measurable_G] with y hy_ae hyG
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with s hs_grad hs
    have hdel : delta (pt y s) = s := hnear y hyG s hs
    have h0 : 0 < delta (pt y s) := by rw [hdel]; exact hs.1
    have hlt : delta (pt y s) < h := by rw [hdel]; exact hs.2.trans_le (W.len_le y hyG)
    have htr_gr := (trial_hasGradientAt (h := h) hk hrho hh h0 hlt hs_grad).gradient
    rw [hdel] at htr_gr
    have hpr_pos : 0 ≤ prof k rho s := (prof_pos k rho s hk hrho hs.1.le).le
    have hff_s : ff y s = Tm (pt y s) - trial k rho h delta (pt y s) := by dsimp only [ff]; rw [ite_eq_left hs]
    have hvv_s : vv y s = ⟪um (pt y s), -D.normal y⟫ := by dsimp only [vv]; rw [ite_eq_left hs]
    have h_eq : |(Tm (pt y s) - trial k rho h delta (pt y s)) *
        ⟪um (pt y s), gradient (trial k rho h delta) (pt y s)⟫| =
        (1 / Gam k rho h) * (prof k rho s * |ff y s| * |vv y s|) := by
      rw [← hff_s, htr_gr, inner_smul_right, ← hvv_s]
      have hdiv_nn : 0 ≤ prof k rho s / Gam k rho h := div_nonneg hpr_pos hS0.le
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hdiv_nn]
      ring
    dsimp only [Flhs, pt] at *
    rw [h_eq, ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hR1_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae, ae_restrict_mem D.measurable_G] with y hy_ae hyG
    refine lintegral_mono_ae ?_
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with s hs_grad hs
    have hdel : delta (pt y s) = s := hnear y hyG s hs
    have h0 : 0 < delta (pt y s) := by rw [hdel]; exact hs.1
    have hlt : delta (pt y s) < h := by rw [hdel]; exact hs.2.trans_le (W.len_le y hyG)
    have htr_gr := (trial_hasGradientAt (h := h) hk hrho hh h0 hlt hs_grad).gradient
    rw [hdel] at htr_gr
    have hdf_s : df y s = ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h := by
      dsimp only [df]; rw [ite_eq_left hs]
    have hnorm_n : ‖-D.normal y‖ = 1 := by rw [norm_neg, D.norm_normal]
    have hdf_inner : df y s = ⟪gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s), -D.normal y⟫ := by
      rw [inner_sub_left, htr_gr, inner_smul_left, real_inner_self_eq_norm_sq, hnorm_n]
      simp only [conj_trivial, one_pow, mul_one, hdf_s]
      ring
    have hdf_sq : df y s ^ 2 ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ ^ 2 := by
      have hcs : |df y s| ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ := by
        rw [hdf_inner]
        calc |⟪gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s), -D.normal y⟫|
            ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ * ‖-D.normal y‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ := by
              rw [hnorm_n, mul_one]
      rw [← sq_abs (df y s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdf_sq) _
  have hR2_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    refine setLIntegral_mono' D.measurable_G fun y hyG ↦ ?_
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hdv_s : dv y s = ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ := by
      dsimp only [dv]; rw [ite_eq_left hs]
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hyG s hs)
    have hdiv0 : divergence (u t) (pt y s) = 0 := hHF.flow_div t ht (pt y s) hxOm
    have hnorm_n : ‖-D.normal y‖ = 1 := by rw [norm_neg, D.norm_normal]
    have hsq : dv y s ^ 2 ≤ 2 / 3 * strainSq (u t) (pt y s) := by
      rw [hdv_s]
      exact sq_deriv_le_strainSq (u t) (pt y s) (-D.normal y) hdiv0 hnorm_n
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hsq) _
  calc ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Flhs (D.pos y - s • D.normal y) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ENNReal.ofReal (1 / Gam k rho h) *
          ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := hL_le
    _ ≤ ENNReal.ofReal (1 / Gam k rho h) * (ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right hest _
    _ ≤ ENNReal.ofReal (1 / Gam k rho h) * (ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_right (mul_le_mul' ?_ (ENNReal.rpow_le_rpow hR2_le (by positivity))) _
        exact mul_le_mul_right (ENNReal.rpow_le_rpow hR1_le (by positivity)) _
    _ = ENNReal.ofReal (1 / (2 * k * Gam k rho h)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) := by
        have hc : ENNReal.ofReal (1 / Gam k rho h) * ENNReal.ofReal (1 / (2 * k)) =
            ENNReal.ofReal (1 / (2 * k * Gam k rho h)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [← mul_assoc, ← mul_assoc, hc]

end HeatLimit
