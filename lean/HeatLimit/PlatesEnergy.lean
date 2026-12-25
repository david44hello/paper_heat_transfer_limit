-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import all HeatLimit.Balance

/-! # The balance of energy in natural convection (Corollary 6.5) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {H : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P : ℝ}

/-! ### Coordinates: private helpers -/

private theorem en_inner_eq_sum (v w : E3) : ⟪v, w⟫ = ∑ i : Fin 3, v i * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem en_gradient_apply (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    inner_gradient_left
  have h2 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ = gradient f x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  exact h2.symm.trans h1

/-- The coordinates in the plane of the plates, and the height. -/
private noncomputable def colEquiv : E3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 2).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans MeasurableEquiv.prodComm))

private theorem colEquiv_apply (y : E3) : colEquiv y = ((y 0, y 1), y 2) := rfl

private theorem measurePreserving_colEquiv : MeasurePreserving colEquiv := by
  have m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have m2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have m3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have m4 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
  exact m4.comp (m3.comp (m2.comp m1))

/-- The point above the place `p` at the height `s`. -/
private noncomputable def colPoint (p : ℝ × ℝ) (s : ℝ) : E3 := !₂[p.1, p.2, s]

private theorem colPoint_zero (p : ℝ × ℝ) (s : ℝ) : colPoint p s 0 = p.1 := rfl
private theorem colPoint_one (p : ℝ × ℝ) (s : ℝ) : colPoint p s 1 = p.2 := rfl
private theorem colPoint_two (p : ℝ × ℝ) (s : ℝ) : colPoint p s 2 = s := rfl

private theorem colEquiv_symm_apply (c : (ℝ × ℝ) × ℝ) : colEquiv.symm c = colPoint c.1 c.2 := by
  rw [MeasurableEquiv.symm_apply_eq, colEquiv_apply, colPoint_zero, colPoint_one, colPoint_two]

private theorem colPoint_add (p : ℝ × ℝ) (s r : ℝ) :
    colPoint p (s + r) = colPoint p s + r • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [colPoint]

private theorem hasDerivAt_colPoint (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (colPoint p) (EuclideanSpace.single 2 1) s := by
  have h1 : colPoint p = fun r ↦ colPoint p 0 + r • EuclideanSpace.single 2 (1 : ℝ) := by
    funext r
    rw [← colPoint_add, zero_add]
  rw [h1]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single 2 (1 : ℝ) : E3)).const_add (colPoint p 0)

private theorem measurable_colPoint_left (s : ℝ) : Measurable fun p : ℝ × ℝ ↦ colPoint p s := by
  have h1 : (fun p : ℝ × ℝ ↦ colPoint p s) = fun p ↦ colEquiv.symm (p, s) := by
    funext p
    rw [colEquiv_symm_apply]
  rw [h1]
  exact colEquiv.symm.measurable.comp (measurable_id.prodMk measurable_const)

private theorem colPoint_mem (S : PlateGap D H) {p : ℝ × ℝ} (hp : p ∈ S.base) {s : ℝ} (hs : s ∈ Ioo 0 H) :
    colPoint p s ∈ D.Om := by
  rw [S.region]
  exact ⟨hp, hs.1, hs.2⟩

/-- Integration over the gap: along the lines from plate to plate, then over the plate. -/
private theorem gap_fubini (S : PlateGap D H) {F : E3 → ℝ} (hF : IntegrableOn F D.Om) :
    (∫ x in D.Om, F x = ∫ p in S.base, ∫ s in Ioo 0 H, F (colPoint p s)) ∧
      ∀ᵐ p ∂volume.restrict S.base, IntegrableOn (fun s ↦ F (colPoint p s)) (Ioo 0 H) := by
  have hOm : D.Om = colEquiv ⁻¹' (S.base ×ˢ Ioo 0 H) := by
    rw [S.region]
    rfl
  have hcomp : F = (fun c : (ℝ × ℝ) × ℝ ↦ F (colPoint c.1 c.2)) ∘ colEquiv := by
    funext x
    rw [Function.comp_apply, ← colEquiv_symm_apply, MeasurableEquiv.symm_apply_apply]
  have hint : IntegrableOn (fun c : (ℝ × ℝ) × ℝ ↦ F (colPoint c.1 c.2)) (S.base ×ˢ Ioo 0 H)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    rw [hOm, hcomp] at hF
    exact (measurePreserving_colEquiv.integrableOn_comp_preimage colEquiv.measurableEmbedding).1 hF
  constructor
  · rw [← setIntegral_prod (fun c : (ℝ × ℝ) × ℝ ↦ F (colPoint c.1 c.2)) hint, hOm]
    rw [← Measure.volume_eq_prod,
      ← measurePreserving_colEquiv.setIntegral_preimage_emb colEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact congrFun hcomp x
  · rw [IntegrableOn, ← Measure.prod_restrict] at hint
    exact hint.prod_right_ae

/-! ### The temperature along the lines from plate to plate -/

private theorem hot_limit (S : PlateGap D H) {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T)
    {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ S.base) :
    Tendsto (fun s ↦ T t (colPoint p s)) (𝓝[>] 0) (𝓝 1) := by
  have hmem : colPoint p 0 ∈ D.heatedPlace := by
    rw [S.hot_place]
    exact ⟨hp, rfl⟩
  have hval : T t (colPoint p 0) = 1 := by
    obtain ⟨z, hz, hzp⟩ := hmem
    rw [← hzp, hW.heated t ht z hz, unitTemp, indicator_of_mem hz]
  have h1 := (hW.temp_cont t ht) (colPoint p 0) (Or.inr hmem)
  rw [ContinuousWithinAt, hval] at h1
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (hasDerivAt_colPoint p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT S.height_pos] with s hs
    exact Or.inl (colPoint_mem S hp hs)

/-- Heights that go up to the cold plate. -/
private noncomputable def hgt (H : ℝ) (n : ℕ) : ℝ := H - H / (n + 2)

private theorem hgt_mem (hH : 0 < H) (n : ℕ) : hgt H n ∈ Ioo 0 H := by
  have h1 : (0 : ℝ) < n + 2 := by positivity
  have h2 : 0 < H / (n + 2) := by positivity
  have h3 : H / (n + 2) < H := div_lt_self hH (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  exact ⟨by rw [hgt]; linarith, by rw [hgt]; linarith⟩

private theorem tendsto_gap (hH : 0 < H) : Tendsto (fun n : ℕ ↦ H / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact div_pos hH (by positivity)

private theorem tendsto_hgt (hH : 0 < H) : Tendsto (hgt H) atTop (𝓝 H) := by
  have h1 := (tendsto_gap hH).mono_right nhdsWithin_le_nhds
  have h2 := h1.const_sub H
  rw [sub_zero] at h2
  exact h2

private theorem cold_limit (S : PlateGap D H) {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂volume.restrict S.base, Tendsto (fun n ↦ T t (colPoint p (hgt H n))) atTop (𝓝 0) := by
  have hmeas : Measurable (D.Om.indicator (T t)) := by
    have h1 := (hW.temp_smooth t ht).continuousOn
    classical
    rw [← piecewise_eq_indicator]
    exact h1.measurable_piecewise continuousOn_const D.isOpen_Om.measurableSet
  have hset : MeasurableSet {p : ℝ × ℝ | Tendsto (fun n ↦ D.Om.indicator (T t) (colPoint p (hgt H n))) atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun n ↦ hmeas.comp (measurable_colPoint_left _)
  have hpos : Measurable fun z ↦ (D.pos z 0, D.pos z 1) := by
    have h1 := D.measurable_pos
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp h1).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.comp h1)
  have hind : ∀ᵐ p ∂volume.restrict S.base,
      Tendsto (fun n ↦ D.Om.indicator (T t) (colPoint p (hgt H n))) atTop (𝓝 0) := by
    rw [← S.cold_area]
    refine (ae_map_iff hpos.aemeasurable hset).2 ?_
    filter_upwards [ae_restrict_mem D.measurable_Cold, ae_restrict_of_ae (hW.regular.trace t ht)] with z hz htr
    have hG : z ∉ D.G := fun h ↦ disjoint_left.mp D.disjoint_G_Cold h hz
    have hzero : T t (D.pos z) = 0 := by rw [hW.cold t ht z hz, unitTemp, indicator_of_notMem hG]
    have hplace : D.pos z ∈ {x : E3 | (x 0, x 1) ∈ S.base ∧ x 2 = H} := by
      rw [← S.cold_place]
      exact ⟨z, hz, rfl⟩
    have hz1 : D.pos z = colPoint (D.pos z 0, D.pos z 1) H := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hplace.2
    have h1 := (htr (Or.inl (Or.inr hz))).comp (tendsto_gap S.height_pos)
    rw [hzero] at h1
    refine h1.congr fun n ↦ ?_
    have h2 : D.pos z - (H / ((n : ℝ) + 2)) • D.normal z = colPoint (D.pos z 0, D.pos z 1) (hgt H n) := by
      rw [S.cold_normal z hz, hgt, sub_eq_add_neg H, colPoint_add, ← hz1, neg_smul, ← sub_eq_add_neg]
    rw [Function.comp_apply, h2, indicator_of_mem (colPoint_mem S hplace.1 (hgt_mem S.height_pos n))]
  filter_upwards [hind, ae_restrict_mem S.measurable_base] with p h1 hp
  refine h1.congr fun n ↦ ?_
  rw [indicator_of_mem (colPoint_mem S hp (hgt_mem S.height_pos n))]

private theorem line_integral (S : PlateGap D H) {In : ℝ → Set D.Bd}
    (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ S.base)
    (hint : IntegrableOn (fun s ↦ fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)) (Ioo 0 H))
    (hcold : Tendsto (fun n ↦ T t (colPoint p (hgt H n))) atTop (𝓝 0)) :
    ∫ s in Ioo 0 H, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1) = -1 := by
  have hH := S.height_pos
  have hder : ∀ s ∈ Ioo 0 H, HasDerivAt (fun s ↦ T t (colPoint p s))
      (fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)) s := by
    intro s hs
    have h1 : DifferentiableAt ℝ (T t) (colPoint p s) :=
      ((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds (colPoint_mem S hp hs))).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_colPoint p s)
  have hicc : IntegrableOn (fun s ↦ fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)) (uIcc 0 H) := by
    rw [uIcc_of_le hH.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioo).2 hint
  have hpart : ∀ n, ∫ s in (0 : ℝ)..hgt H n, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)
      = T t (colPoint p (hgt H n)) - 1 := by
    intro n
    have hn := hgt_mem hH n
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hn.1
      (fun s hs ↦ hder s ⟨hs.1, hs.2.trans hn.2⟩) ?_ (hot_limit S hW ht hp)
      ((hder _ hn).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine (hicc.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le hn.1.le, uIcc_of_le hH.le]
    exact Icc_subset_Icc_right hn.2.le
  have hcont := (intervalIntegral.continuousOn_primitive_interval hicc) H right_mem_uIcc
  have h1 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..hgt H n, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)) atTop
      (𝓝 (∫ s in (0 : ℝ)..H, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1))) := by
    refine Tendsto.comp (g := fun x ↦ ∫ s in (0 : ℝ)..x, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1))
      hcont (tendsto_nhdsWithin_iff.2 ⟨tendsto_hgt hH, Eventually.of_forall fun n ↦ ?_⟩)
    rw [uIcc_of_le hH.le]
    exact Ioo_subset_Icc_self (hgt_mem hH n)
  simp only [hpart] at h1
  have h2 := tendsto_nhds_unique h1 (hcold.sub_const 1)
  rw [intervalIntegral.integral_of_le hH.le, integral_Ioc_eq_integral_Ioo, zero_sub] at h2
  exact h2

private theorem area_eq (S : PlateGap D H) : D.area = (volume S.base).toReal := by
  have hpos : Measurable fun z ↦ (D.pos z 0, D.pos z 1) := by
    have h1 := D.measurable_pos
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp h1).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.comp h1)
  have h1 := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) S.hot_area
  simp only [Measure.map_apply hpos MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at h1
  rw [Device.area, h1]

/-- The mean slope of the temperature: it falls from 1 to 0 on each line. -/
private theorem slope_integral (S : PlateGap D H) {In : ℝ → Set D.Bd}
    (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ} (ht : 0 < t)
    (hint : IntegrableOn (fun x ↦ fderiv ℝ (T t) x (EuclideanSpace.single 2 1)) D.Om) :
    ∫ x in D.Om, fderiv ℝ (T t) x (EuclideanSpace.single 2 1) = -D.area := by
  obtain ⟨h1, h2⟩ := gap_fubini S hint
  have h3 : ∫ p in S.base, ∫ s in Ioo 0 H, fderiv ℝ (T t) (colPoint p s) (EuclideanSpace.single 2 1)
      = ∫ _ in S.base, (-1 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [h2, cold_limit S hW ht, ae_restrict_mem S.measurable_base] with p i1 i2 hp
    exact line_integral S hW ht hp i1 i2
  rw [h1, h3, integral_const, area_eq S, measureReal_restrict_apply_univ, smul_eq_mul, Measure.real]
  ring

/-! ### The weight `x₃` -/

/-- The height, cut off at both plates. -/
private noncomputable def hgtWeight (H : ℝ) (x : E3) : ℝ := max 0 (min H (x 2))

private theorem hgtWeight_isWeight (hH : 0 < H) : IsWeight (hgtWeight H) := by
  refine ⟨⟨_, ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).lipschitzWith.const_min H).const_max 0⟩, H, fun x ↦ ?_⟩
  rw [hgtWeight, abs_of_nonneg (le_max_left _ _)]
  exact max_le hH.le (min_le_left _ _)

private theorem gradient_hgtWeight (S : PlateGap D H) {x : E3} (hx : x ∈ D.Om) :
    gradient (hgtWeight H) x = EuclideanSpace.single 2 1 := by
  have h1 : hgtWeight H =ᶠ[𝓝 x] fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) y := by
    filter_upwards [D.isOpen_Om.mem_nhds hx] with y hy
    rw [S.region] at hy
    rw [hgtWeight, min_eq_right hy.2.2.le, max_eq_right hy.2.1.le]
    rfl
  have h2 : fderiv ℝ (hgtWeight H) x = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
    h1.fderiv_eq.trans (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).fderiv
  ext i
  rw [en_gradient_apply, h2]
  fin_cases i <;> simp

private theorem boundary_two {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) (hOp : D.Op = ∅)
    {ww : E3 → ℝ} (aa bb : ℝ) (hG : ∀ z ∈ D.G, ww (D.pos z) = aa) (hCold : ∀ z ∈ D.Cold, ww (D.pos z) = bb)
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ww (D.pos z) * D.normalDeriv (T t) z ∂D.surf
      = aa * (∫ z in D.G, D.normalDeriv (T t) z ∂D.surf) + bb * ∫ z in D.Cold, D.normalDeriv (T t) z ∂D.surf := by
  have hint := integrable_normalDeriv hW.regular ht
  rw [← integral_indicator D.measurable_G, ← integral_indicator D.measurable_Cold, ← integral_const_mul,
    ← integral_const_mul,
    ← integral_add ((hint.indicator D.measurable_G).const_mul aa) ((hint.indicator D.measurable_Cold).const_mul bb)]
  refine integral_congr_ae ?_
  filter_upwards [boundary_cases hW ht] with z hz
  rcases hz with ⟨h1, -, -, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, -, -⟩ | ⟨-, h2, -⟩
  · have h2 : z ∉ D.Cold := disjoint_left.mp D.disjoint_G_Cold h1
    rw [indicator_of_mem h1, indicator_of_notMem h2, hG z h1, mul_zero, add_zero]
  · have h4 : z ∉ D.Cold := disjoint_left.mp D.disjoint_Ins_Cold h2
    rw [indicator_of_notMem h1, indicator_of_notMem h4, h3]
    simp
  · rw [indicator_of_notMem h1, indicator_of_mem h2, hCold z h2, mul_zero, zero_add]
  · rw [hOp] at h2
    exact absurd h2 (notMem_empty z)

private theorem boundary_no_flow {In : ℝ → Set D.Bd} (hW : IsHeatFlowWith D alpha u In (unitTemp D) T)
    (hOp : D.Op = ∅) {t : ℝ} (ht : 0 < t) (f1 : D.Bd → ℝ) :
    ∫ z, f1 z * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = 0 := by
  rw [boundary_flow hW ht (f2 := f1) fun _ _ ↦ rfl, hOp, Measure.restrict_empty, integral_zero_measure]

/-- The work of buoyancy at one moment. -/
private theorem lift_instant (S : PlateGap D H) {In : ℝ → Set D.Bd}
    (hW : IsHeatFlowWith D alpha u In (unitTemp D) T) {t : ℝ} (ht : 0 < t) :
    ∫ x in D.Om, T t x * u t x 2
      = (∫ x in D.Om, hgtWeight H x * deriv (fun r ↦ T r x) t) + (-H) * (∫ x in D.Om, deriv (fun r ↦ T r x) t)
        + (H * heatRate D alpha T t + -(alpha * D.area)) := by
  have hwt := hgtWeight_isWeight S.height_pos
  have hmeas := D.isOpen_Om.measurableSet
  have hG : ∀ z ∈ D.G, hgtWeight H (D.pos z) = 0 := by
    intro z hz
    have h1 : D.pos z ∈ {x : E3 | (x 0, x 1) ∈ S.base ∧ x 2 = 0} := by
      rw [← S.hot_place]
      exact ⟨z, hz, rfl⟩
    rw [hgtWeight, h1.2, min_eq_right S.height_pos.le, max_self]
  have hCold : ∀ z ∈ D.Cold, hgtWeight H (D.pos z) = H := by
    intro z hz
    have h1 : D.pos z ∈ {x : E3 | (x 0, x 1) ∈ S.base ∧ x 2 = H} := by
      rw [← S.cold_place]
      exact ⟨z, hz, rfl⟩
    rw [hgtWeight, h1.2, min_self, max_eq_right S.height_pos.le]
  have hslope : ∀ x ∈ D.Om, ⟪gradient (hgtWeight H) x, gradient (T t) x⟫
      = fderiv ℝ (T t) x (EuclideanSpace.single 2 1) := by
    intro x hx
    rw [gradient_hgtWeight S hx, real_inner_comm, inner_gradient_left]
  have hflow : ∀ x ∈ D.Om, T t x * ⟪u t x, gradient (hgtWeight H) x⟫ = T t x * u t x 2 := by
    intro x hx
    rw [gradient_hgtWeight S hx, EuclideanSpace.inner_single_right]
    simp
  obtain ⟨-, -, j3, -, -⟩ := integrable_products hW.regular hwt ht
  have hint : IntegrableOn (fun x ↦ fderiv ℝ (T t) x (EuclideanSpace.single 2 1)) D.Om :=
    j3.congr_fun hslope hmeas
  have e1 := weight_identity hW hwt ht
  rw [boundary_two hW S.no_openings 0 H hG hCold ht, setIntegral_congr_fun hmeas hslope,
    setIntegral_congr_fun hmeas hflow, slope_integral S hW ht hint,
    boundary_no_flow hW S.no_openings ht fun z ↦ hgtWeight H (D.pos z) * T t (D.pos z)] at e1
  have e2 := weight_identity hW weight_one ht
  have h2 : ∀ x : E3, gradient (fun _ : E3 ↦ (1 : ℝ)) x = 0 := fun x ↦ gradient_fun_const x 1
  rw [boundary_two hW S.no_openings (ww := fun _ ↦ 1) 1 1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ht,
    boundary_no_flow hW S.no_openings ht fun z ↦ (fun _ ↦ 1) (D.pos z) * T t (D.pos z)] at e2
  simp only [h2, inner_zero_left, inner_zero_right, mul_zero, integral_zero, one_mul, sub_zero] at e2
  rw [e1, e2, heatRate]
  ring

private theorem weight_mean_zero (hR : IsRegular D u T) {ww : E3 → ℝ} (hww : IsWeight ww) :
    IsMean (fun t ↦ ∫ x in D.Om, ww x * deriv (fun r ↦ T r x) t) 0 := by
  obtain ⟨K, hK0, hK⟩ := weight_content_bounded hR hww
  refine mean_zero_of_bounded (fun tau htau ↦ (hR.time_weight ww hww tau htau).1) (2 * K) fun tau htau ↦ ?_
  rw [(hR.time_weight ww hww tau htau).2]
  have h1 := abs_le.mp (hK tau htau)
  have h2 := abs_le.mp (hK 0 le_rfl)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The mean work of buoyancy, from the balance of heat: `⟨∫ T u₃⟩ = H q - alpha A`. -/
theorem PlateGap.lift (S : PlateGap D H) (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) :
    IsMean (fun t ↦ ∫ x in D.Om, T t x * u t x 2) (H * q - alpha * D.area) := by
  have hc := content_mean hF
  obtain ⟨In, hW⟩ := hF
  have h1 := ((weight_mean_zero hW.regular (hgtWeight_isWeight S.height_pos)).add (hc.const_mul (-H))).add
    ((hq.const_mul H).add (mean_const (-(alpha * D.area))))
  have h2 := h1.congr fun t ht ↦ (lift_instant S hW ht).symm
  have h3 : (0 : ℝ) + -H * 0 + (H * q + -(alpha * D.area)) = H * q - alpha * D.area := by ring
  rwa [h3] at h2

/-! ### The balance of kinetic energy: private helpers -/

private theorem en_divergence_smul {f : E3 → ℝ} {F : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y ↦ f y • F y) x = f x * divergence F x + fderiv ℝ f x (F x) := by
  rw [divergence_smul hf hF, inner_gradient_left]

private theorem en_fderiv_coord {F : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x) (v : E3) (i : Fin 3) :
    fderiv ℝ F x v i = fderiv ℝ (fun y ↦ F y i) x v := by
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  exact (congrArg (fun L : E3 →L[ℝ] ℝ ↦ L v) h1).symm

/-- The derivative of the component `b` in the direction `a`. -/
private noncomputable def dd (v : E3 → E3) (a b : Fin 3) (y : E3) : ℝ :=
  fderiv ℝ v y (EuclideanSpace.single a 1) b

private theorem hasFDerivAt_dd {v : E3 → E3} {x : E3} (hv : ContDiffAt ℝ 2 v x) (a b : Fin 3) :
    HasFDerivAt (dd v a b) (((EuclideanSpace.proj (𝕜 := ℝ) b).comp
      (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single a 1))).comp (fderiv ℝ (fderiv ℝ v) x)) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) x := hv.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ v) x := h1.differentiableAt (by norm_num)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) b).comp
    (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single a 1))).hasFDerivAt.comp x h2.hasFDerivAt

private theorem fderiv_dd {v : E3 → E3} {x : E3} (hv : ContDiffAt ℝ 2 v x) (a b : Fin 3) (w : E3) :
    fderiv ℝ (dd v a b) x w = fderiv ℝ (fderiv ℝ v) x w (EuclideanSpace.single a 1) b := by
  rw [(hasFDerivAt_dd hv a b).fderiv]
  rfl

private theorem dd_symm {v : E3 → E3} {x : E3} (hv : ContDiffAt ℝ 2 v x) (a b c : Fin 3) :
    fderiv ℝ (dd v a b) x (EuclideanSpace.single c 1) = fderiv ℝ (dd v c b) x (EuclideanSpace.single a 1) := by
  rw [fderiv_dd hv, fderiv_dd hv]
  have h1 := (hv.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single c 1) (EuclideanSpace.single a 1)
  rw [h1]

private theorem dd_div {v : E3 → E3} {s : Set E3} (hs : IsOpen s) (hv : ContDiffOn ℝ 2 v s)
    (hdiv : ∀ y ∈ s, divergence v y = 0) {x : E3} (hx : x ∈ s) (w : E3) :
    ∑ a : Fin 3, fderiv ℝ (dd v a a) x w = 0 := by
  have hvx : ContDiffAt ℝ 2 v x := hv.contDiffAt (hs.mem_nhds hx)
  have h1 : HasFDerivAt (fun y ↦ ∑ a : Fin 3, dd v a a y) (∑ a : Fin 3, fderiv ℝ (dd v a a) x) x :=
    HasFDerivAt.fun_sum fun a _ ↦ (hasFDerivAt_dd hvx a a).differentiableAt.hasFDerivAt
  have h2 : (fun y ↦ ∑ a : Fin 3, dd v a a y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hdiv y hy
  have h3 : ∑ a : Fin 3, fderiv ℝ (dd v a a) x = 0 := by
    rw [← h1.fderiv, h2.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have h4 := congrArg (fun L : E3 →L[ℝ] ℝ ↦ L w) h3
  simpa using h4

private theorem laplace_dd {v : E3 → E3} {s : Set E3} (hs : IsOpen s) (hv : ContDiffOn ℝ 2 v s) {x : E3} (hx : x ∈ s)
    (b : Fin 3) :
    divergence (gradient fun y ↦ v y b) x = ∑ a : Fin 3, fderiv ℝ (dd v a b) x (EuclideanSpace.single a 1) := by
  have hcoord : ContDiffOn ℝ 2 (fun y ↦ v y b) s := (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp_contDiffOn hv
  have hdiff := gradient_differentiableAt hs hcoord hx
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [en_fderiv_coord hdiff]
  have h1 : (fun y ↦ gradient (fun y ↦ v y b) y a) =ᶠ[𝓝 x] dd v a b := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have hvy : DifferentiableAt ℝ v y := (hv.contDiffAt (hs.mem_nhds hy)).differentiableAt (by norm_num)
    rw [en_gradient_apply, dd, en_fderiv_coord hvy]
  rw [h1.fderiv_eq]

/-- The work of the viscous stress. -/
private theorem stress_identity {v : E3 → E3} {s : Set E3} (hs : IsOpen s) (hv : ContDiffOn ℝ 2 v s)
    (hdiv : ∀ y ∈ s, divergence v y = 0) {x : E3} (hx : x ∈ s) :
    divergence (fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain v y i j * v y j) x
      = (∑ i, v x i * divergence (gradient fun y ↦ v y i) x) + 2 * strainSq v x := by
  have hvx : ContDiffAt ℝ 2 v x := hv.contDiffAt (hs.mem_nhds hx)
  have hvd : DifferentiableAt ℝ v x := hvx.differentiableAt (by norm_num)
  have hcomp : ∀ i : Fin 3, HasFDerivAt (fun y ↦ ∑ j : Fin 3, 2 * strain v y i j * v y j)
      (∑ j : Fin 3, ((dd v j i x + dd v i j x) • fderiv ℝ (fun y ↦ v y j) x
        + v x j • (fderiv ℝ (dd v j i) x + fderiv ℝ (dd v i j) x))) x := by
    intro i
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : (fun y ↦ 2 * strain v y i j * v y j) = fun y ↦ (dd v j i y + dd v i j y) * v y j := by
      funext y
      simp only [strain, dd]
      ring
    rw [h1]
    have h2 : HasFDerivAt (fun y ↦ v y j) (fderiv ℝ (fun y ↦ v y j) x) x :=
      (differentiableAt_euclidean.1 hvd j).hasFDerivAt
    exact ((hasFDerivAt_dd hvx j i).differentiableAt.hasFDerivAt.fun_add
      (hasFDerivAt_dd hvx i j).differentiableAt.hasFDerivAt).fun_mul h2
  have hF : DifferentiableAt ℝ (fun y ↦ (WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain v y i j * v y j : E3)) x :=
    differentiableAt_euclidean.2 fun i ↦ (hcomp i).differentiableAt
  have h1 : divergence (fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain v y i j * v y j) x
      = ∑ i : Fin 3, ∑ j : Fin 3, ((dd v j i x + dd v i j x) * dd v i j x
        + v x j * (fderiv ℝ (dd v i i) x (EuclideanSpace.single j 1)
          + fderiv ℝ (dd v i j) x (EuclideanSpace.single i 1))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [en_fderiv_coord hF]
    refine (congrArg (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (hcomp i).fderiv).trans ?_
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← en_fderiv_coord hvd, dd_symm hvx j i i]
    rfl
  have h2 : strainSq v x = ∑ i : Fin 3, ∑ j : Fin 3, ((dd v j i x + dd v i j x) / 2) ^ 2 := rfl
  have h3 := fun j : Fin 3 ↦ dd_div hs hv hdiv hx (EuclideanSpace.single j 1)
  rw [h1, h2]
  simp only [laplace_dd hs hv hx]
  have h30 := h3 0
  have h31 := h3 1
  have h32 := h3 2
  simp only [Fin.sum_univ_three] at h30 h31 h32 ⊢
  linear_combination v x 0 * h30 + v x 1 * h31 + v x 2 * h32

/-- The balance of kinetic energy at one point. -/
private theorem energy_point {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hu : IsFlow D u) {t : ℝ} (ht : 0 < t) {x : E3} (hx : x ∈ D.Om) :
    dens * ⟪u t x, deriv (fun r ↦ u r x) t⟫
      = buoy * (T t x * u t x 2) + ⟪u t x, force t x⟫ - 2 * mu * strainSq (u t) x
        - dens / 2 * divergence (fun y ↦ (‖u t y‖ ^ 2) • u t y) x - divergence (fun y ↦ press t y • u t y) x
        + mu * divergence (fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain (u t) y i j * u t y j) x := by
  have hnhds := D.isOpen_Om.mem_nhds hx
  have hvx : DifferentiableAt ℝ (u t) x := ((hB.smooth t ht).contDiffAt hnhds).differentiableAt (by norm_num)
  have hpx : DifferentiableAt ℝ (press t) x := ((hB.press_smooth t ht).contDiffAt hnhds).differentiableAt (by norm_num)
  have hsq := hvx.hasFDerivAt.norm_sq
  have hsq2 : HasFDerivAt (fun y ↦ ‖u t y‖ ^ 2) (2 • (innerSL ℝ (u t x)).comp (fderiv ℝ (u t) x)) x := hsq
  have d1 := en_divergence_smul hsq2.differentiableAt hvx
  have d2 := en_divergence_smul hpx hvx
  have e1 : fderiv ℝ (fun y ↦ ‖u t y‖ ^ 2) x (u t x) = 2 * ⟪u t x, fderiv ℝ (u t) x (u t x)⟫ := by
    rw [hsq2.fderiv]
    simp
  have e2 : fderiv ℝ (press t) x (u t x) = ∑ i : Fin 3, fderiv ℝ (press t) x (EuclideanSpace.single i 1) * u t x i := by
    rw [← inner_gradient_left, en_inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [en_gradient_apply]
  have e3 : ∀ i : Fin 3, deriv (fun r ↦ u r x) t i = deriv (fun r ↦ u r x i) t := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hB.time t ht x hx).hasDerivAt).deriv.symm
  rw [hu.flow_div t ht x hx, e1, en_inner_eq_sum] at d1
  rw [hu.flow_div t ht x hx, e2] at d2
  rw [d1, d2, stress_identity D.isOpen_Om (hB.smooth t ht) (hu.flow_div t ht) hx, en_inner_eq_sum, en_inner_eq_sum]
  have m0 := hB.momentum t ht x hx 0
  have m1 := hB.momentum t ht x hx 1
  have m2 := hB.momentum t ht x hx 2
  simp only [Fin.sum_univ_three, e3]
  norm_num at m0 m1 m2
  linear_combination u t x 0 * m0 + u t x 1 * m1 + u t x 2 * m2

private theorem wall_ae (hu : IsFlow D u) (hOp : D.Op = ∅) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂D.surf, u t (D.pos z) = 0 := by
  filter_upwards [D.covers] with z hz
  rw [hOp, union_empty] at hz
  exact hu.flow_wall t ht z hz

/-- The balance of kinetic energy at one moment. -/
private theorem energy_instant {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hu : IsFlow D u) (hR : IsRegular D u T) (hOp : D.Op = ∅) {t : ℝ} (ht : 0 < t) :
    dens * ∫ x in D.Om, ⟪u t x, deriv (fun r ↦ u r x) t⟫
      = buoy * (∫ x in D.Om, T t x * u t x 2) + (∫ x in D.Om, ⟪u t x, force t x⟫) - powerRate D mu u t := by
  have hwall := wall_ae hu hOp ht
  obtain ⟨i1, -, e1⟩ := hB.div_energy t ht
  obtain ⟨i2, -, e2⟩ := hB.div_press t ht
  obtain ⟨stress, i3, -, e3⟩ := hB.div_stress t ht
  have z1 : ∫ z, ‖u t (D.pos z)‖ ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hwall] with z hz
    simp [hz]
  have z2 : ∫ z, press t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hwall] with z hz
    simp [hz]
  have z3 : ∫ z, ∑ i, ∑ j, stress z i j * u t (D.pos z) j * D.normal z i ∂D.surf = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hwall] with z hz
    simp [hz]
  rw [z1] at e1
  rw [z2] at e2
  rw [z3] at e3
  have i4 : Integrable (fun x ↦ T t x * u t x 2) (volume.restrict D.Om) := by
    have hu2 : MemLp (fun x ↦ u t x 2) 2 (volume.restrict D.Om) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' (hR.flow_sq t ht)
    exact (hR.temp_sq t ht.le).integrable_mul hu2
  have i4f : Integrable (fun x ↦ ⟪u t x, force t x⟫) (volume.restrict D.Om) := hB.work_int t ht
  have i5 : Integrable (strainSq (u t)) (volume.restrict D.Om) := hR.strain_sq t ht
  have j0 := (i4.const_mul buoy).add i4f
  have j1 := j0.sub (i5.const_mul (2 * mu))
  have j2 := j1.sub (i1.integrable.const_mul (dens / 2))
  have j3 := j2.sub i2.integrable
  have h1 : ∫ x in D.Om, dens * ⟪u t x, deriv (fun r ↦ u r x) t⟫
      = ∫ x in D.Om, (buoy * (T t x * u t x 2) + ⟪u t x, force t x⟫ - 2 * mu * strainSq (u t) x
        - dens / 2 * divergence (fun y ↦ (‖u t y‖ ^ 2) • u t y) x - divergence (fun y ↦ press t y • u t y) x
        + mu * divergence (fun y ↦ WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain (u t) y i j * u t y j) x) :=
    setIntegral_congr_fun D.isOpen_Om.measurableSet fun x hx ↦ energy_point hB hu ht hx
  rw [← integral_const_mul, h1]
  refine (integral_add j3 (i3.integrable.const_mul mu)).trans ?_
  have k3 := integral_sub j2 i2.integrable
  have k2 := integral_sub j1 (i1.integrable.const_mul (dens / 2))
  have k1 := integral_sub j0 (i5.const_mul (2 * mu))
  have k0 := integral_add (i4.const_mul buoy) i4f
  simp only [Pi.sub_apply, Pi.add_apply] at k0 k1 k2 k3 ⊢
  rw [k3, k2, k1, k0, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3, powerRate]
  ring

private theorem energy_mean {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hb : ∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, ‖u t x‖ ^ 2 ≤ C) :
    IsMean (fun t ↦ ∫ x in D.Om, ⟪u t x, deriv (fun r ↦ u r x) t⟫) 0 := by
  obtain ⟨C, hC⟩ := hb
  refine mean_zero_of_bounded (fun tau htau ↦ (hB.energy_time tau htau).1) C fun tau htau ↦ ?_
  rw [(hB.energy_time tau htau).2]
  have h3 := hC tau htau
  have h4 := hC 0 le_rfl
  have h5 : 0 ≤ ∫ x in D.Om, ‖u tau x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have h6 : 0 ≤ ∫ x in D.Om, ‖u 0 x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- In the mean, viscosity turns into heat at most the work of buoyancy: the kinetic energy is not negative. -/
theorem IsBoussinesq.power_le {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hF : IsHeatFlow D alpha u T) (hOp : D.Op = ∅) (hP : IsMean (powerRate D mu u) P) {m : ℝ}
    (hm : IsMean (fun t ↦ buoy * ∫ x in D.Om, T t x * u t x 2) m) : P ≤ m := by
  obtain ⟨In, hW⟩ := hF
  have h1 := ((hm.add hB.work_zero).add (hP.const_mul (-1))).congr
    (gg := fun t ↦ dens * ∫ x in D.Om, ⟪u t x, deriv (fun r ↦ u r x) t⟫) fun t ht ↦ by
      rw [energy_instant hB hW.toIsFlow hW.regular hOp ht]
      ring
  set K : ℝ := dens / 2 * ∫ x in D.Om, ‖u 0 x‖ ^ 2 with hK
  have hlim : Tendsto (fun tau : ℝ ↦ -K / tau) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : 0 ≤ m + 0 + -1 * P := by
    refine le_of_tendsto_of_tendsto hlim h1.2 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau htau
    refine div_le_div_of_nonneg_right ?_ htau.le
    rw [intervalIntegral.integral_const_mul, (hB.energy_time tau htau.le).2]
    have h3 : 0 ≤ ∫ x in D.Om, ‖u tau x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
    have h4 := mul_nonneg hB.dens_pos.le h3
    rw [hK]
    linarith
  linarith

/-- If the kinetic energy stays bounded, viscosity turns into heat just the work of buoyancy, in the mean. -/
theorem IsBoussinesq.power {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hF : IsHeatFlow D alpha u T) (hOp : D.Op = ∅) (hb : ∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, ‖u t x‖ ^ 2 ≤ C)
    (hP : IsMean (powerRate D mu u) P) : IsMean (fun t ↦ buoy * ∫ x in D.Om, T t x * u t x 2) P := by
  obtain ⟨In, hW⟩ := hF
  have h1 := ((hP.add ((energy_mean hB hb).const_mul dens)).add (hB.work_zero.const_mul (-1))).congr
    (gg := fun t ↦ buoy * ∫ x in D.Om, T t x * u t x 2) fun t ht ↦ by
      rw [energy_instant hB hW.toIsFlow hW.regular hOp ht]
      ring
  rwa [mul_zero, mul_zero, add_zero, add_zero] at h1

end HeatLimit
