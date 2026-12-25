-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Strain
public import HeatLimit.Trial
public import HeatLimit.OwnSteps
public import HeatLimit.PlaneLines
public import HeatLimit.PlaneSegments
public import HeatLimit.Numerics
public import HeatLimit.Minimum
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The estimates beyond the edges (Theorem 4.1, steps 2 to 9, and Theorem 5.2, steps 2 to 7) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h k : ℝ}

/-- The volume element at an edge. -/
def Edge.vol (e : Edge D rho h) (c : ℝ × ℝ × ℝ) : ℝ := 1 + e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2

private theorem Edge.isOpen_places (e : Edge D rho h) : IsOpen e.places :=
  isOpen_Ioo.sdiff e.corners.finite_toSet.isClosed

private theorem Edge.measurableSet_places (e : Edge D rho h) : MeasurableSet e.places :=
  e.isOpen_places.measurableSet

private theorem EdgeKind.isOpen_fluid (kap : EdgeKind) : IsOpen kap.fluid := by
  cases kap
  · exact isOpen_lt continuous_const continuous_snd
  · exact (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)
  · exact (isOpen_lt continuous_const continuous_fst).union (isOpen_ne_fun continuous_snd continuous_const)

private theorem EdgeKind.isOpen_beyond (kap : EdgeKind) : IsOpen kap.beyond := by
  cases kap
  · exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  · exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  · exact isOpen_lt continuous_const continuous_fst

private theorem EdgeKind.continuous_dist (kap : EdgeKind) : Continuous kap.dist := by
  cases kap
  · exact continuous_snd.add continuous_fst
  · exact continuous_snd.add continuous_fst
  · change Continuous fun p : ℝ × ℝ ↦ √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2)
    fun_prop

private theorem Edge.continuous_cut (e : Edge D rho h) : Continuous e.cut := by
  unfold Edge.cut
  split_ifs <;> fun_prop

theorem Edge.measurableSet_chart (e : Edge D rho h) : MeasurableSet e.chart := by
  have m1 : MeasurableSet {c : ℝ × ℝ × ℝ | c.1 ∈ e.places} := measurable_fst e.measurableSet_places
  have m2 : MeasurableSet {c : ℝ × ℝ × ℝ | c.2 ∈ e.kind.fluid} := measurable_snd e.kind.isOpen_fluid.measurableSet
  have m3 : MeasurableSet {c : ℝ × ℝ × ℝ | c.2.1 ^ 2 + c.2.2 ^ 2 < (2 * h) ^ 2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have m4 : MeasurableSet {c : ℝ × ℝ × ℝ | c.2.2 < e.top c.1} :=
    measurableSet_lt (measurable_snd.comp measurable_snd) (e.measurable_top.comp measurable_fst)
  exact m1.inter (m2.inter (m3.inter m4))

theorem Edge.measurableSet_beyond (e : Edge D rho h) : MeasurableSet e.beyond := by
  have m1 : MeasurableSet {c : ℝ × ℝ × ℝ | c.1 ∈ e.places} := measurable_fst e.measurableSet_places
  have m2 : MeasurableSet {c : ℝ × ℝ × ℝ | c.2 ∈ e.kind.beyond} := measurable_snd e.kind.isOpen_beyond.measurableSet
  have m3 : MeasurableSet {c : ℝ × ℝ × ℝ | e.kind.dist c.2 < e.cut c.1} :=
    (isOpen_lt (e.kind.continuous_dist.comp continuous_snd) (e.continuous_cut.comp continuous_fst)).measurableSet
  have m4 : MeasurableSet {c : ℝ × ℝ × ℝ | c.2.2 < e.top c.1} :=
    measurableSet_lt (measurable_snd.comp measurable_snd) (e.measurable_top.comp measurable_fst)
  exact m1.inter (m2.inter (m3.inter m4))

private theorem gammaPlate_pos : 0 < gammaPlate := by unfold gammaPlate; norm_num

private theorem gammaPlate_lt_one : gammaPlate < 1 := by unfold gammaPlate; norm_num

private theorem Edge.cut_le (e : Edge D rho h) (r : ℝ) : e.cut r ≤ h := min_le_left _ _

/-- Beyond the edge the distance `d` is positive and at least the distance from the edge. -/
private theorem EdgeKind.dist_beyond (kap : EdgeKind) {p : ℝ × ℝ} (hp : p ∈ kap.beyond) :
    0 < kap.dist p ∧ p.1 ^ 2 + p.2 ^ 2 ≤ kap.dist p ^ 2 := by
  cases kap
  · obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp
    change 0 < p.2 + p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ (p.2 + p.1) ^ 2
    constructor
    · positivity
    · nlinarith [mul_pos h1 h2]
  · obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp
    change 0 < p.2 + p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ (p.2 + p.1) ^ 2
    constructor
    · positivity
    · nlinarith [mul_pos h1 h2]
  · have h1 : 0 < p.1 := hp
    have hg := gammaPlate_pos
    change 0 < √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ∧ p.1 ^ 2 + p.2 ^ 2 ≤ √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ^ 2
    rw [sq_sqrt (by positivity)]
    constructor
    · positivity
    · have hle : p.1 ^ 2 ≤ p.1 ^ 2 / gammaPlate ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hg2 : gammaPlate ^ 2 ≤ 1 := by nlinarith [gammaPlate_lt_one]
        nlinarith [sq_nonneg p.1]
      linarith

private theorem EdgeKind.beyond_subset_fluid (kap : EdgeKind) : kap.beyond ⊆ kap.fluid := by
  intro p hp
  cases kap
  · exact hp.2
  · exact Or.inl hp.1
  · exact Or.inl hp

theorem Edge.beyond_subset_chart (e : Edge D rho h) (hh : 0 < h) : e.beyond ⊆ e.chart := by
  rintro c ⟨h1, h2, h3, h4⟩
  refine ⟨h1, e.kind.beyond_subset_fluid h2, ?_, h4⟩
  obtain ⟨hpos, hle⟩ := e.kind.dist_beyond h2
  have hlt : e.kind.dist c.2 < h := h3.trans_le (e.cut_le _)
  nlinarith

theorem Edge.vol_pos (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ e.chart) : 0 < e.vol c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  unfold Edge.vol
  rcases e.shape with ⟨hcurv, -⟩ | ⟨hkind, hX, hS, hvol⟩
  · have hsq : (e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2) ^ 2 < 1 := by
      calc (e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2) ^ 2
          ≤ (e.curvX c.1 ^ 2 + e.curvS c.1 ^ 2) * (c.2.1 ^ 2 + c.2.2 ^ 2) := by
            nlinarith [sq_nonneg (e.curvX c.1 * c.2.2 - e.curvS c.1 * c.2.1)]
        _ ≤ rho ^ 2 * (2 * h) ^ 2 := by
            apply mul_le_mul (hcurv c.1) h3.le (by positivity) (by positivity)
        _ = (2 * h * rho) ^ 2 := by ring
        _ < 1 := by
            have : 0 ≤ 2 * h * rho := by positivity
            nlinarith
    have := abs_lt_of_sq_lt_sq (a := e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2) (b := 1) (by simpa using hsq) zero_le_one
    linarith [(abs_lt.mp this).1]
  · have hpos : 0 < c.2.2 := by
      rw [hkind] at h2
      exact h2
    rw [hX]
    simpa using hvol c.1 c.2.2 ⟨hpos, h4⟩

/-- The derivative of `Edge.point`. -/
private noncomputable def Edge.pointDeriv (e : Edge D rho h) (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (e.vol c • e.dirE c.1) +
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (e.dirX c.1) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (e.dirS c.1))

private theorem Edge.pointDeriv_apply (e : Edge D rho h) (c v : ℝ × ℝ × ℝ) :
    e.pointDeriv c v = v.1 • e.vol c • e.dirE c.1 + (v.2.1 • e.dirX c.1 + v.2.2 • e.dirS c.1) := by
  simp [Edge.pointDeriv]

private theorem Edge.hasFDerivAt_point (e : Edge D rho h) {c : ℝ × ℝ × ℝ} (hc : c.1 ∈ e.places) :
    HasFDerivAt e.point (e.pointDeriv c) c := by
  have d1 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ e.base c.1) _ c :=
    (e.hasDerivAt_base c.1 hc).hasFDerivAt.comp c hasFDerivAt_fst
  have d2 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ e.dirX c.1) _ c :=
    (e.hasDerivAt_dirX c.1 hc).hasFDerivAt.comp c hasFDerivAt_fst
  have d3 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ e.dirS c.1) _ c :=
    (e.hasDerivAt_dirS c.1 hc).hasFDerivAt.comp c hasFDerivAt_fst
  have x1 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ c.2.1) _ c :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have x2 : HasFDerivAt (fun c : ℝ × ℝ × ℝ ↦ c.2.2) _ c :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  refine ((d1.add (x1.smul d2)).add (x2.smul d3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [e.pointDeriv_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, Edge.vol]
  module

/-- The orthonormal basis at a place of the edge. -/
private theorem Edge.exists_basis (e : Edge D rho h) {r : ℝ} (hr : r ∈ e.places) :
    ∃ bb : OrthonormalBasis (Fin 3) ℝ E3, bb 0 = e.dirE r ∧ bb 1 = e.dirX r ∧ bb 2 = e.dirS r := by
  have hon := e.frame r hr
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  let b0 := basisOfOrthonormalOfCardEqFinrank hon hcard
  have hb0 : (b0 : Fin 3 → E3) = ![e.dirE r, e.dirX r, e.dirS r] := coe_basisOfOrthonormalOfCardEqFinrank hon hcard
  have hon0 : Orthonormal ℝ b0 := by rw [hb0]; exact hon
  refine ⟨b0.toOrthonormalBasis hon0, ?_, ?_, ?_⟩ <;> simp [hb0]

/-- The coordinates of space as a triple. -/
private noncomputable def tripleEquiv : E3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private theorem tripleEquiv_apply (y : E3) : tripleEquiv y = (y 0, y 1, y 2) := rfl

private theorem measurePreserving_tripleEquiv : MeasurePreserving tripleEquiv := by
  have m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have m2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have m3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact m3.comp (m2.comp m1)

/-- The coordinates of space as a triple, as a linear map. -/
private noncomputable def tripleCLM : E3 →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))

private theorem tripleCLM_apply (y : E3) : tripleCLM y = (y 0, y 1, y 2) := rfl

private theorem Edge.abs_det (e : Edge D rho h) {c : ℝ × ℝ × ℝ} (hc : c.1 ∈ e.places) :
    |((e.pointDeriv c).comp tripleCLM).det| = |e.vol c| := by
  obtain ⟨bb, b0, b1, b2⟩ := e.exists_basis hc
  have key := LinearMap.normDet_eq_norm_det_toMatrix (((e.pointDeriv c).comp tripleCLM : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
    (EuclideanSpace.basisFun (Fin 3) ℝ) bb
  rw [LinearMap.normDet_eq_abs_det] at key
  refine Eq.trans key ?_
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis bb.toBasis
      (((e.pointDeriv c).comp tripleCLM : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = Matrix.diagonal ![e.vol c, 1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, tripleCLM_apply, Edge.pointDeriv_apply, ← b0, ← b1, ← b2,
      inner_add_right, inner_smul_right, OrthonormalBasis.inner_eq_ite]
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- The change of variables at an edge, with the volume element `1 + a₁ x + a₂ s` (Theorem 5.2, step 2). -/
theorem Edge.lintegral_image (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    (hinj : InjOn e.point e.chart) (sset : Set (ℝ × ℝ × ℝ)) (hs : MeasurableSet sset) (hsub : sset ⊆ e.chart)
    (F : E3 → ℝ≥0∞) :
    MeasurableSet (e.point '' sset) ∧
    ∫⁻ x in e.point '' sset, F x = ∫⁻ c in sset, F (e.point c) * ENNReal.ofReal (e.vol c) := by
  have hms : MeasurableSet (tripleEquiv ⁻¹' sset) := tripleEquiv.measurable hs
  have himage : (e.point ∘ tripleEquiv) '' (tripleEquiv ⁻¹' sset) = e.point '' sset := by
    rw [image_comp, image_preimage_eq _ tripleEquiv.surjective]
  have hder : ∀ y ∈ tripleEquiv ⁻¹' sset, HasFDerivWithinAt (e.point ∘ tripleEquiv)
      ((e.pointDeriv (tripleEquiv y)).comp tripleCLM) (tripleEquiv ⁻¹' sset) y := by
    intro y hy
    have h1 := e.hasFDerivAt_point (hsub hy).1
    have h2 : HasFDerivAt tripleEquiv tripleCLM y := tripleCLM.hasFDerivAt
    exact (h1.comp y h2).hasFDerivWithinAt
  have hinj2 : InjOn (e.point ∘ tripleEquiv) (tripleEquiv ⁻¹' sset) := by
    intro y1 h1 y2 h2 heq
    exact tripleEquiv.injective (hinj (hsub h1) (hsub h2) heq)
  constructor
  · rw [← himage]
    exact measurable_image_of_fderivWithin hms hder hinj2
  · rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hms hder hinj2,
      ← measurePreserving_tripleEquiv.setLIntegral_comp_preimage_emb tripleEquiv.measurableEmbedding]
    refine setLIntegral_congr_fun hms fun y hy ↦ ?_
    have hy2 := hsub hy
    simp only [Function.comp_apply]
    rw [e.abs_det hy2.1, abs_of_pos (e.vol_pos hrho hh hsmall hy2), mul_comm]

private theorem Edge.beyond_mem_nhds (e : Edge D rho h) {c : ℝ × ℝ × ℝ} (hc : c ∈ e.beyond) : e.beyond ∈ 𝓝 c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have e1 : ∀ᶠ c' in 𝓝 c, c'.1 ∈ e.places := continuousAt_fst.eventually (e.isOpen_places.mem_nhds h1)
  have e2 : ∀ᶠ c' in 𝓝 c, c'.2 ∈ e.kind.beyond := continuousAt_snd.eventually (e.kind.isOpen_beyond.mem_nhds h2)
  have e3 : ∀ᶠ c' in 𝓝 c, e.kind.dist c'.2 < e.cut c'.1 :=
    (isOpen_lt (e.kind.continuous_dist.comp continuous_snd) (e.continuous_cut.comp continuous_fst)).mem_nhds h3
  have htop : ContinuousAt (fun c' : ℝ × ℝ × ℝ ↦ e.top c'.1) c :=
    ContinuousAt.comp (f := Prod.fst) (g := e.top)
      (e.continuousOn_top.continuousAt (e.isOpen_places.mem_nhds h1)) continuousAt_fst
  have e4 : ∀ᶠ c' in 𝓝 c, c'.2.2 < e.top c'.1 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_lt htop h4
  filter_upwards [e1, e2, e3, e4] with c' q1 q2 q3 q4 using ⟨q1, q2, q3, q4⟩

/-- The derivatives of `d` in the directions `x` and `s`. -/
private noncomputable def EdgeKind.dX (kap : EdgeKind) (p : ℝ × ℝ) : ℝ :=
  match kap with
  | .rim => 1
  | .square => 1
  | .plate => p.1 / gammaPlate ^ 2 / kap.dist p

@[inherit_doc EdgeKind.dX]
private noncomputable def EdgeKind.dS (kap : EdgeKind) (p : ℝ × ℝ) : ℝ :=
  match kap with
  | .rim => 1
  | .square => 1
  | .plate => p.2 / kap.dist p

private theorem EdgeKind.hasFDerivAt_dist (kap : EdgeKind) {p : ℝ × ℝ} (hp : p ∈ kap.beyond) :
    HasFDerivAt kap.dist (kap.dX p • ContinuousLinearMap.fst ℝ ℝ ℝ + kap.dS p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hd := (kap.dist_beyond hp).1
  cases kap
  · refine (h2.add h1).congr_fderiv ?_
    simp [EdgeKind.dX, EdgeKind.dS, add_comm]
  · refine (h2.add h1).congr_fderiv ?_
    simp [EdgeKind.dX, EdgeKind.dS, add_comm]
  · have hg := gammaPlate_pos
    have hd' : 0 < √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) := hd
    have hne : p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2 ≠ 0 := (Real.sqrt_pos.mp hd').ne'
    have h3 := ((h2.pow 2).add ((h1.pow 2).mul_const (gammaPlate ^ 2)⁻¹)).sqrt (by simpa [div_eq_mul_inv] using hne)
    have h4 : EdgeKind.plate.dist =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ √(q.2 ^ 2 + q.1 ^ 2 * (gammaPlate ^ 2)⁻¹) :=
      Eventually.of_forall fun q ↦ by simp [EdgeKind.dist, div_eq_mul_inv]
    refine (h3.congr_of_eventuallyEq h4).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [EdgeKind.dX, EdgeKind.dS, EdgeKind.dist, div_eq_mul_inv]
    ring

private theorem Edge.gradient_delta_aux (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    {delta : E3 → ℝ} (hbeyond : ∀ c ∈ e.beyond, delta (e.point c) = e.kind.dist c.2) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ e.beyond) (hd : DifferentiableAt ℝ delta (e.point c)) :
    gradient delta (e.point c) = e.kind.dX c.2 • e.dirX c.1 + e.kind.dS c.2 • e.dirS c.1 := by
  have hvol := e.vol_pos hrho hh hsmall (e.beyond_subset_chart hh hc)
  have d1 := hd.hasGradientAt.hasFDerivAt.comp c (e.hasFDerivAt_point hc.1)
  have d2 : HasFDerivAt (e.kind.dist ∘ Prod.snd) _ c :=
    (e.kind.hasFDerivAt_dist hc.2.1).comp c (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have heq : delta ∘ e.point =ᶠ[𝓝 c] e.kind.dist ∘ Prod.snd := by
    filter_upwards [e.beyond_mem_nhds hc] with c' hc' using hbeyond c' hc'
  have huniq := d1.unique (d2.congr_of_eventuallyEq heq)
  have hall : ∀ v : ℝ × ℝ × ℝ, ⟪gradient delta (e.point c), e.pointDeriv c v⟫
      = e.kind.dX c.2 * v.2.1 + e.kind.dS c.2 * v.2.2 := by
    intro v
    simpa using DFunLike.congr_fun huniq v
  obtain ⟨bb, b0, b1, b2⟩ := e.exists_basis hc.1
  have q0 : ⟪bb 0, gradient delta (e.point c)⟫ = 0 := by
    have := hall (1, 0, 0)
    rw [e.pointDeriv_apply] at this
    simp only [one_smul, zero_smul, add_zero, mul_zero, inner_smul_right] at this
    rw [b0, real_inner_comm]
    exact (mul_eq_zero.mp this).resolve_left hvol.ne'
  have q1 : ⟪bb 1, gradient delta (e.point c)⟫ = e.kind.dX c.2 := by
    have := hall (0, 1, 0)
    rw [e.pointDeriv_apply] at this
    simp only [one_smul, zero_smul, add_zero, zero_add, mul_zero, mul_one] at this
    rw [b1, real_inner_comm]
    exact this
  have q2 : ⟪bb 2, gradient delta (e.point c)⟫ = e.kind.dS c.2 := by
    have := hall (0, 0, 1)
    rw [e.pointDeriv_apply] at this
    simp only [one_smul, zero_smul, zero_add, mul_zero, mul_one] at this
    rw [b2, real_inner_comm]
    exact this
  have hsum := bb.sum_repr' (gradient delta (e.point c))
  rw [Fin.sum_univ_three, q0, q1, q2, zero_smul, zero_add, b1, b2] at hsum
  exact hsum.symm

/-- The gradient of `delta` beyond an edge lies in the plane across the edge. `dx`, `ds` are the derivatives of `d`. -/
theorem Edge.gradient_delta (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    {delta : E3 → ℝ} (hbeyond : ∀ c ∈ e.beyond, delta (e.point c) = e.kind.dist c.2) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ e.beyond) (hd : DifferentiableAt ℝ delta (e.point c)) :
    gradient delta (e.point c) =
      (match e.kind with
        | .rim => 1
        | .square => 1
        | .plate => c.2.1 / gammaPlate ^ 2 / e.kind.dist c.2) • e.dirX c.1 +
      (match e.kind with
        | .rim => 1
        | .square => 1
        | .plate => c.2.2 / e.kind.dist c.2) • e.dirS c.1 := by
  have key := e.gradient_delta_aux hrho hh hsmall hbeyond hc hd
  rw [key]
  unfold EdgeKind.dX EdgeKind.dS
  cases e.kind <;> rfl

/-! ### Integrals over the plane across an edge -/

private theorem measurable_prof (k rho : ℝ) : Measurable (prof k rho) := by
  unfold prof xi
  have h1 : Measurable fun s : ℝ ↦ cosh (k * (s / (1 + rho * s))) := continuous_cosh.measurable.comp (by fun_prop)
  fun_prop

/-- The region of the plane beyond the edge in which `d < h`. -/
private def EdgeKind.sect (kap : EdgeKind) (h : ℝ) : Set (ℝ × ℝ) := {p | p ∈ kap.beyond ∧ kap.dist p < h}

private theorem EdgeKind.measurableSet_sect (kap : EdgeKind) (h : ℝ) : MeasurableSet (kap.sect h) :=
  (kap.isOpen_beyond.inter (isOpen_lt kap.continuous_dist continuous_const)).measurableSet

private theorem lintegral_Ioi_indicator (h : ℝ) (gg : ℝ → ℝ) :
    ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) z
      = ∫⁻ z in Ioo 0 h, ENNReal.ofReal (z * gg z) := by
  have h1 : ∀ z, ENNReal.ofReal z * (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) z
      = (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal z * ENNReal.ofReal (gg z)) z := by
    intro z
    by_cases hz : z ∈ Ioo 0 h <;> simp [hz]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  rw [ENNReal.ofReal_mul hz.1.le]

private theorem lintegral_quadrant_prod (Fun : ℝ → ℝ≥0∞) (hFun : Measurable Fun) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, Fun (p.2 + p.1) = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * Fun z := by
  have hcomp : Measurable fun p : ℝ × ℝ ↦ Fun (p.2 + p.1) := hFun.comp (measurable_snd.add measurable_fst)
  have hset : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} = Ioi 0 ×ˢ Ioi 0 := by ext p; simp
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hcomp.aemeasurable, ← lintegral_quadrant Fun hFun]
  simp_rw [add_comm]

private theorem lintegral_angle_eq (gam : ℝ) (ff : ℝ → ℝ) (hff : Continuous ff) (hpos : ∀ z, 0 ≤ z → 0 ≤ ff z) :
    ∫⁻ beta in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal (ff (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2))
      = ENNReal.ofReal (∫ beta in (-(π / 2))..(π / 2), ff (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2)) := by
  have hcont : Continuous fun beta : ℝ ↦ ff (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) := by fun_prop
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), ← restrict_Ioo_eq_restrict_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hcont.integrableOn_Icc (a := -(π / 2)) (b := π / 2)).mono_set Ioo_subset_Icc_self
  · exact Eventually.of_forall fun beta ↦ hpos _ (by positivity)

private theorem conduction_plane (kap : EdgeKind) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∫⁻ p in kap.sect h, ENNReal.ofReal (prof k rho (kap.dist p) ^ 2 * (kap.dX p ^ 2 + kap.dS p ^ 2) *
      (1 + rho * kap.dist p)) ≤ ENNReal.ofReal kap.c1 := by
  have hcond := lintegral_conduction k rho h hk hrho hh
  have quad : ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∩ {p | p.2 + p.1 < h},
      ENNReal.ofReal (prof k rho (p.2 + p.1) ^ 2 * (1 ^ 2 + 1 ^ 2) * (1 + rho * (p.2 + p.1))) ≤ ENNReal.ofReal 0.60 := by
    set gg : ℝ → ℝ := fun z ↦ 2 * (prof k rho z ^ 2 * (1 + rho * z)) with hgg
    have hmeas : Measurable fun z ↦ (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) z := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      have := measurable_prof k rho
      fun_prop
    calc _ = ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∩ {p | p.2 + p.1 < h},
              (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) (p.2 + p.1) := by
          refine setLIntegral_congr_fun ?_ fun p hp ↦ ?_
          · exact (((isOpen_lt continuous_const continuous_fst).inter
              (isOpen_lt continuous_const continuous_snd)).inter
              (isOpen_lt (continuous_snd.add continuous_fst) continuous_const)).measurableSet
          · have hz : p.2 + p.1 ∈ Ioo 0 h := ⟨add_pos hp.1.2 hp.1.1, hp.2⟩
            simp only [hz, indicator_of_mem, hgg]
            congr 1
            ring
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
              (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) (p.2 + p.1) := lintegral_mono_set inter_subset_left
      _ = ∫⁻ z in Ioo 0 h, ENNReal.ofReal (z * gg z) := by
          rw [lintegral_quadrant_prod _ hmeas, lintegral_Ioi_indicator]
      _ = ∫⁻ z in Ioo 0 h, ENNReal.ofReal 2 * ENNReal.ofReal (z * prof k rho z ^ 2 * (1 + rho * z)) := by
          refine lintegral_congr fun z ↦ ?_
          rw [← ENNReal.ofReal_mul zero_le_two, hgg]
          congr 1
          ring
      _ = ENNReal.ofReal 2 * ∫⁻ z in Ioo 0 h, ENNReal.ofReal (z * prof k rho z ^ 2 * (1 + rho * z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 / 3 * log 2 - 1 / 6) := by gcongr
      _ ≤ ENNReal.ofReal 0.60 := by
          rw [← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal rim_c1
  cases kap
  · exact quad
  · exact quad
  · have hg := gammaPlate_pos
    set Fun : ℝ → ℝ≥0∞ := (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (prof k rho z ^ 2 * (1 + rho * z))) with hFun
    have hmeas : Measurable Fun := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      have := measurable_prof k rho
      fun_prop
    calc _ = ∫⁻ p in EdgeKind.plate.sect h, Fun √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) *
              ENNReal.ofReal ((p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2)) := by
          refine setLIntegral_congr_fun (EdgeKind.plate.measurableSet_sect h) fun p hp ↦ ?_
          have hpos := (EdgeKind.plate.dist_beyond hp.1).1
          have hz : √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ∈ Ioo 0 h := ⟨hpos, hp.2⟩
          have hpos2 : 0 < p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2 := Real.sqrt_pos.mp hz.1
          have hsq : √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ^ 2 = p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2 := sq_sqrt hpos2.le
          simp only [hFun, hz, indicator_of_mem]
          rw [← ENNReal.ofReal_mul (by have := hz.1.le; positivity)]
          congr 1
          have hang : EdgeKind.plate.dX p ^ 2 + EdgeKind.plate.dS p ^ 2
              = (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) := by
            simp only [EdgeKind.dX, EdgeKind.dS, EdgeKind.dist, div_pow, hsq]
            ring
          rw [hang]
          simp only [EdgeKind.dist]
          ring
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Fun √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) *
              ENNReal.ofReal ((p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2)) :=
          lintegral_mono_set fun p hp ↦ hp.1
      _ = ENNReal.ofReal gammaPlate * (∫⁻ z in Ioo 0 h, ENNReal.ofReal (z * (prof k rho z ^ 2 * (1 + rho * z)))) *
              ENNReal.ofReal (π / 2 * (1 + 1 / gammaPlate ^ 2)) := by
          rw [lintegral_elliptic gammaPlate hg Fun ENNReal.ofReal hmeas ENNReal.measurable_ofReal, hFun,
            lintegral_Ioi_indicator, ← integral_angle gammaPlate hg]
          congr 1
          exact lintegral_angle_eq gammaPlate (fun z ↦ z) continuous_id fun z hz ↦ hz
      _ ≤ ENNReal.ofReal gammaPlate * ENNReal.ofReal (2 / 3 * log 2 - 1 / 6) *
              ENNReal.ofReal (π / 2 * (1 + 1 / gammaPlate ^ 2)) := by
          simp only [mul_assoc] at hcond ⊢
          gcongr
      _ ≤ ENNReal.ofReal EdgeKind.plate.c1 := by
          have hN : 0 ≤ 2 / 3 * log 2 - 1 / 6 := by linarith [Real.log_two_gt_d9]
          rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) plate_c1)
          unfold gammaPlate
          ring

variable {alpha : ℝ} {u : ℝ → E3 → E3}

/-- The gradient of the trial function beyond an edge, for any function `delta` agreeing with `d` there. -/
private theorem EdgedWalls.gradient_trial_of (W : EdgedWalls D rho h) (i : Fin W.num) (hk : 0 < k) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) {delta : E3 → ℝ}
    (hbey : ∀ c ∈ (W.edge i).beyond, delta ((W.edge i).point c) = (W.edge i).kind.dist c.2)
    {c : ℝ × ℝ × ℝ} (hc : c ∈ (W.edge i).beyond) (hd : DifferentiableAt ℝ delta ((W.edge i).point c)) :
    gradient (trial k rho h delta) ((W.edge i).point c) =
      -(prof k rho ((W.edge i).kind.dist c.2) / Gam k rho h) •
        ((W.edge i).kind.dX c.2 • (W.edge i).dirX c.1 + (W.edge i).kind.dS c.2 • (W.edge i).dirS c.1) := by
  have hdelta := hbey c hc
  have h0 := ((W.edge i).kind.dist_beyond hc.2.1).1
  have h1 := hc.2.2.1.trans_le ((W.edge i).cut_le _)
  have key := trial_hasGradientAt (k := k) (rho := rho) hk hrho hh (by rwa [hdelta]) (by rwa [hdelta])
    hd.hasGradientAt
  rw [key.gradient, hdelta, (W.edge i).gradient_delta_aux hrho hh hsmall hbey hc hd]

private theorem EdgedWalls.gradient_trial (W : EdgedWalls D rho h) (i : Fin W.num) (hk : 0 < k) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) {c : ℝ × ℝ × ℝ} (hc : c ∈ (W.edge i).beyond)
    (hd : DifferentiableAt ℝ (W.delta hrho hh (fun _ ↦ hsmall)) ((W.edge i).point c)) :
    gradient (trial k rho h (W.delta hrho hh (fun _ ↦ hsmall))) ((W.edge i).point c) =
      -(prof k rho ((W.edge i).kind.dist c.2) / Gam k rho h) •
        ((W.edge i).kind.dX c.2 • (W.edge i).dirX c.1 + (W.edge i).kind.dS c.2 • (W.edge i).dirS c.1) :=
  W.gradient_trial_of i hk hrho hh hsmall (W.delta_beyond hrho hh (fun _ ↦ hsmall) i) hc hd

private theorem Edge.vol_le (e : Edge D rho h) (hrho : 0 ≤ rho) {c : ℝ × ℝ × ℝ} (hc : c ∈ e.beyond) :
    e.vol c ≤ 1 + rho * e.kind.dist c.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨hpos, hle⟩ := e.kind.dist_beyond h2
  unfold Edge.vol
  rcases e.shape with ⟨hcurv, -⟩ | ⟨hkind, hX, hS, hvol⟩
  · have hsq : (e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2) ^ 2 ≤ (rho * e.kind.dist c.2) ^ 2 := by
      calc (e.curvX c.1 * c.2.1 + e.curvS c.1 * c.2.2) ^ 2
          ≤ (e.curvX c.1 ^ 2 + e.curvS c.1 ^ 2) * (c.2.1 ^ 2 + c.2.2 ^ 2) := by
            nlinarith [sq_nonneg (e.curvX c.1 * c.2.2 - e.curvS c.1 * c.2.1)]
        _ ≤ rho ^ 2 * e.kind.dist c.2 ^ 2 := by
            apply mul_le_mul (hcurv c.1) hle (by positivity) (by positivity)
        _ = _ := by ring
    have := abs_le_of_sq_le_sq hsq (by positivity)
    linarith [(abs_le.mp this).2]
  · have h5 : 0 < c.2.2 := by
      rw [hkind] at h2
      exact h2.2
    rw [hX]
    have := mul_nonneg (neg_nonneg.mpr (hS c.1)) h5.le
    have h6 : 0 ≤ rho * e.kind.dist c.2 := by positivity
    linarith

/-- The integral over the region beyond an edge, in the coordinates of the edge. -/
private theorem EdgedWalls.lintegral_beyond_le (W : EdgedWalls D rho h) (i : Fin W.num) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) (F : E3 → ℝ≥0∞) (Bnd : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hBnd : ∀ c ∈ (W.edge i).beyond, DifferentiableAt ℝ (W.delta hrho hh (fun _ ↦ hsmall)) ((W.edge i).point c) →
      F ((W.edge i).point c) * ENNReal.ofReal ((W.edge i).vol c) ≤ Bnd c) :
    ∫⁻ x in (W.edge i).point '' (W.edge i).beyond, F x
      ≤ ∫⁻ r in (W.edge i).places, ∫⁻ p in (W.edge i).kind.sect h, Bnd (r, p) := by
  set e := W.edge i
  set del := W.delta hrho hh (fun _ ↦ hsmall)
  obtain ⟨Cl, hCl⟩ := W.delta_lipschitz hrho hh (fun _ ↦ hsmall)
  have hdiff : ∀ᵐ x : E3, DifferentiableAt ℝ del x := hCl.ae_differentiableAt
  have hae : ∫⁻ x in e.point '' e.beyond, F x
      = ∫⁻ x in e.point '' e.beyond, {x | DifferentiableAt ℝ del x}.indicator F x := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hdiff] with x hx
    rw [indicator_of_mem (show x ∈ {x | DifferentiableAt ℝ del x} from hx)]
  rw [hae, (e.lintegral_image hrho hh hsmall (W.injective hrho hh (fun _ ↦ hsmall) i) e.beyond e.measurableSet_beyond
    (e.beyond_subset_chart hh) _).2]
  calc _ ≤ ∫⁻ c in e.beyond, Bnd c := by
        refine setLIntegral_mono' e.measurableSet_beyond fun c hc ↦ ?_
        by_cases hx : DifferentiableAt ℝ del (e.point c)
        · rw [indicator_of_mem (show e.point c ∈ {x | DifferentiableAt ℝ del x} from hx)]
          exact hBnd c hc hx
        · rw [indicator_of_notMem (show e.point c ∉ {x | DifferentiableAt ℝ del x} from hx)]
          simp
    _ ≤ ∫⁻ c in e.places ×ˢ e.kind.sect h, Bnd c :=
        lintegral_mono_set fun c hc ↦ ⟨hc.1, hc.2.1, hc.2.2.1.trans_le (e.cut_le _)⟩
    _ ≤ _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_le _

private theorem Edge.volume_places_le (e : Edge D rho h) : volume e.places ≤ ENNReal.ofReal e.length := by
  refine (measure_mono (sdiff_subset (s := Ioo 0 e.length))).trans ?_
  rw [Real.volume_Ioo, sub_zero]

private theorem EdgeKind.c1_pos (kap : EdgeKind) : 0 < kap.c1 := by
  cases kap <;> norm_num [EdgeKind.c1]

/-- Conduction beyond one edge. -/
theorem EdgedWalls.conduction_edge (W : EdgedWalls D rho h) (i : Fin W.num) (hk : 0 < k) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) :
    ∫⁻ x in (W.edge i).point '' (W.edge i).beyond,
        ENNReal.ofReal (‖gradient (trial k rho h (W.delta hrho hh (fun _ ↦ hsmall))) x‖ ^ 2)
      ≤ ENNReal.ofReal ((W.edge i).kind.c1 * (W.edge i).length / Gam k rho h ^ 2) := by
  have hS := Gam_pos k rho h hk hrho hh
  refine (W.lintegral_beyond_le i hrho hh hsmall _
    (fun c ↦ ENNReal.ofReal (1 / Gam k rho h ^ 2) * ENNReal.ofReal (prof k rho ((W.edge i).kind.dist c.2) ^ 2 *
      ((W.edge i).kind.dX c.2 ^ 2 + (W.edge i).kind.dS c.2 ^ 2) * (1 + rho * (W.edge i).kind.dist c.2))) ?_).trans ?_
  · intro c hc hd
    have hon := (W.edge i).frame c.1 hc.1
    have n1 : ‖(W.edge i).dirX c.1‖ = 1 := by simpa using hon.1 1
    have n2 : ‖(W.edge i).dirS c.1‖ = 1 := by simpa using hon.1 2
    have n3 : ⟪(W.edge i).dirX c.1, (W.edge i).dirS c.1⟫ = 0 := by
      simpa using hon.2 (show (1 : Fin 3) ≠ 2 by decide)
    rw [W.gradient_trial i hk hrho hh hsmall hc hd, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖-(prof k rho ((W.edge i).kind.dist c.2) / Gam k rho h) •
        ((W.edge i).kind.dX c.2 • (W.edge i).dirX c.1 + (W.edge i).kind.dS c.2 • (W.edge i).dirS c.1)‖ ^ 2
        = 1 / Gam k rho h ^ 2 * (prof k rho ((W.edge i).kind.dist c.2) ^ 2 *
          ((W.edge i).kind.dX c.2 ^ 2 + (W.edge i).kind.dS c.2 ^ 2)) := by
      rw [norm_smul, mul_pow, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, n1, n2, n3,
        norm_neg, Real.norm_eq_abs, sq_abs]
      simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
      ring
    rw [hnorm]
    have hv := (W.edge i).vol_le hrho hc
    calc _ ≤ 1 / Gam k rho h ^ 2 * (prof k rho ((W.edge i).kind.dist c.2) ^ 2 *
          ((W.edge i).kind.dX c.2 ^ 2 + (W.edge i).kind.dS c.2 ^ 2)) * (1 + rho * (W.edge i).kind.dist c.2) := by
          gcongr
      _ = _ := by ring
  · simp only
    rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (1 / Gam k rho h ^ 2) * ENNReal.ofReal (W.edge i).kind.c1 *
          ENNReal.ofReal (W.edge i).length := by
          gcongr
          · exact conduction_plane _ hk hrho hh
          · exact (W.edge i).volume_places_le
      _ = _ := by
          have hc1 := (W.edge i).kind.c1_pos
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

/-! ### The flow term: lines and segments to the wall -/

private theorem enorm_sub_le_lintegral {ff ff' : ℝ → ℝ} {aa bb : ℝ} (hab : aa ≤ bb) (hcont : ContinuousOn ff (Icc aa bb))
    (hder : ∀ q ∈ Ioo aa bb, HasDerivAt ff (ff' q) q) : ‖ff bb - ff aa‖ₑ ≤ ∫⁻ q in Ioo aa bb, ‖ff' q‖ₑ := by
  by_cases htop : ∫⁻ q in Ioo aa bb, ‖ff' q‖ₑ = ⊤
  · rw [htop]; exact le_top
  have hmeas : AEStronglyMeasurable ff' (volume.restrict (Ioo aa bb)) := by
    refine (aestronglyMeasurable_deriv ff _).congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with q hq using (hder q hq).deriv
  have hint : IntegrableOn ff' (Ioo aa bb) := ⟨hmeas, lt_top_iff_ne_top.mpr htop⟩
  have hint2 : IntervalIntegrable ff' volume aa bb := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hint
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hder hint2, intervalIntegral.integral_of_le hab,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact enorm_integral_le_lintegral_enorm _

/-- The derivative of `V · u` in the direction `V`. -/
private theorem abs_inner_deriv_le (uu : E3 → E3) (x vv : E3) (hdiv : divergence uu x = 0) :
    |⟪fderiv ℝ uu x vv, vv⟫| ≤ ‖vv‖ ^ 2 / √3 * √(2 * strainSq uu x) := by
  rcases eq_or_ne vv 0 with rfl | hvv
  · simp
  have hn : 0 < ‖vv‖ := norm_pos_iff.mpr hvv
  have hunit : ‖‖vv‖⁻¹ • vv‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have key := Real.abs_le_sqrt (sq_deriv_le_strainSq uu x _ hdiv hunit)
  have hin : ⟪fderiv ℝ uu x vv, vv⟫ = ‖vv‖ ^ 2 * ⟪fderiv ℝ uu x (‖vv‖⁻¹ • vv), ‖vv‖⁻¹ • vv⟫ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hsqrt : √(2 / 3 * strainSq uu x) = √(2 * strainSq uu x) / √3 := by
    rw [← Real.sqrt_div' _ (by norm_num)]
    congr 1
    ring
  rw [hin, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_assoc, ← hsqrt]
  gcongr

/-- `(1 - 2 h rho) ^ (-1/2)`. -/
private noncomputable def bLow (rho h : ℝ) : ℝ := √(1 / (1 - 2 * h * rho))

private theorem one_le_bLow (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) : 1 ≤ bLow rho h := by
  unfold bLow
  rw [Real.one_le_sqrt, one_le_div (by linarith)]
  have : 0 ≤ 2 * h * rho := by positivity
  linarith

/-- The volume elements at two points of the plane across an edge. -/
private theorem Edge.vol_compare (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    {r : ℝ} {p p' : ℝ × ℝ} (hp : (r, p) ∈ e.beyond) (hp' : (r, p') ∈ e.chart) (hle : e.kind = EdgeKind.rim → p'.2 ≤ p.2) :
    e.vol (r, p) ≤ (1 + rho * e.kind.dist p) * bLow rho h * √(e.vol (r, p')) := by
  have hv := e.vol_le hrho hp
  have hb := one_le_bLow hrho hh hsmall
  have hd := (e.kind.dist_beyond hp.2.1).1
  have hv' := e.vol_pos hrho hh hsmall hp'
  simp only at hv hd
  have h0 : 0 ≤ rho * e.kind.dist p := by positivity
  rcases e.shape with ⟨hcurv, -⟩ | ⟨hkind, hX, hS, hvol⟩
  · have hsq : (e.curvX r * p'.1 + e.curvS r * p'.2) ^ 2 ≤ (2 * h * rho) ^ 2 := by
      calc (e.curvX r * p'.1 + e.curvS r * p'.2) ^ 2
          ≤ (e.curvX r ^ 2 + e.curvS r ^ 2) * (p'.1 ^ 2 + p'.2 ^ 2) := by
            nlinarith [sq_nonneg (e.curvX r * p'.2 - e.curvS r * p'.1)]
        _ ≤ rho ^ 2 * (2 * h) ^ 2 := by
            apply mul_le_mul (hcurv r) hp'.2.2.1.le (by positivity) (by positivity)
        _ = _ := by ring
    have h1 := (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).1
    have h2 : 1 - 2 * h * rho ≤ e.vol (r, p') := by
      unfold Edge.vol
      simp only
      linarith
    have h3 : 1 ≤ bLow rho h * √(e.vol (r, p')) := by
      unfold bLow
      rw [← Real.sqrt_mul (by have : 0 < 1 - 2 * h * rho := by linarith
                              positivity), Real.one_le_sqrt, one_div_mul_eq_div, one_le_div (by linarith)]
      exact h2
    calc e.vol (r, p) ≤ (1 + rho * e.kind.dist p) * 1 := by rw [mul_one]; exact hv
      _ ≤ (1 + rho * e.kind.dist p) * (bLow rho h * √(e.vol (r, p'))) := by gcongr
      _ = _ := by ring
  · have h1 : 0 < p'.2 := by
      have := hp'.2.1
      rw [hkind] at this
      exact this
    have h2 : e.vol (r, p) ≤ e.vol (r, p') := by
      unfold Edge.vol
      simp only [hX]
      nlinarith [mul_nonneg (neg_nonneg.mpr (hS r)) (sub_nonneg.mpr (hle hkind))]
    have h3 : e.vol (r, p') ≤ 1 := by
      unfold Edge.vol
      simp only [hX]
      nlinarith [mul_nonneg (neg_nonneg.mpr (hS r)) h1.le]
    have h4 : e.vol (r, p') ≤ √(e.vol (r, p')) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    calc e.vol (r, p) ≤ 1 * 1 * √(e.vol (r, p')) := by rw [one_mul, one_mul]; exact h2.trans h4
      _ ≤ _ := by gcongr; linarith

/-- The root of the density of the dissipation in the coordinates of an edge. -/
private noncomputable def Edge.eps (e : Edge D rho h) (uu : E3 → E3) : ℝ × ℝ × ℝ → ℝ≥0∞ :=
  e.chart.indicator fun c ↦ ENNReal.ofReal (√(2 * strainSq uu (e.point c)) * √(e.vol c))

/-- The flow at a point beyond an edge, from its change along a line that ends at a wall. -/
private theorem EdgedWalls.flow_point (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ}
    (hc : (r, p) ∈ (W.edge i).beyond) (w1 w2 x0 s0 TT : ℝ) (hT : 0 < TT) (pp : ℝ → ℝ × ℝ)
    (hpp : ∀ q, pp q = (x0 + q * w1, s0 + q * w2)) (hin : ∀ q ∈ Ioo 0 TT, (r, pp q) ∈ (W.edge i).chart)
    (hrim : (W.edge i).kind = EdgeKind.rim → ∀ q ∈ Ioo 0 TT, (pp q).2 ≤ p.2)
    (hend : (pp 0 = p ∧ pp TT ∈ (W.edge i).kind.wall ∧ (pp TT).1 ^ 2 + (pp TT).2 ^ 2 < (2 * h) ^ 2) ∨
      (pp TT = p ∧ pp 0 ∈ (W.edge i).kind.wall ∧ (pp 0).1 ^ 2 + (pp 0).2 ^ 2 < (2 * h) ^ 2))
    (AA : ℝ) (hAA : 0 ≤ AA) :
    ENNReal.ofReal (|⟪u t ((W.edge i).point (r, p)), w1 • (W.edge i).dirX r + w2 • (W.edge i).dirS r⟫| *
        (AA * (W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal (AA * (1 + rho * (W.edge i).kind.dist p) * bLow rho h * ((w1 ^ 2 + w2 ^ 2) / √3)) *
        ∫⁻ q in Ioo 0 TT, (W.edge i).eps (u t) (r, pp q) := by
  set e := W.edge i with he
  have hr : r ∈ e.places := hc.1
  set vv := w1 • e.dirX r + w2 • e.dirS r with hvv
  have hon := e.frame r hr
  have n1 : ‖e.dirX r‖ = 1 := by simpa using hon.1 1
  have n2 : ‖e.dirS r‖ = 1 := by simpa using hon.1 2
  have n3 : ⟪e.dirX r, e.dirS r⟫ = 0 := by simpa using hon.2 (show (1 : Fin 3) ≠ 2 by decide)
  have hnorm : ‖vv‖ ^ 2 = w1 ^ 2 + w2 ^ 2 := by
    rw [hvv, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, n1, n2, n3]
    simp
  have hOm : ∀ {c}, c ∈ e.chart → e.point c ∈ D.Om := fun hc ↦ W.fluid i ⟨_, hc, rfl⟩
  have hwall : ∀ {q : ℝ × ℝ}, q ∈ e.kind.wall → q.1 ^ 2 + q.2 ^ 2 < (2 * h) ^ 2 →
      e.point (r, q) ∈ D.pos '' D.walls := fun h1 h2 ↦ W.wall i (r, _) hr h1 h2
  have hzero : ∀ {x}, x ∈ D.pos '' D.walls → u t x = 0 := by
    rintro x ⟨z, hz, rfl⟩
    exact hu.flow_wall t ht z hz
  have hXin : e.point (r, p) ∈ D.Om := hOm (e.beyond_subset_chart hh hc)
  have hends : e.point (r, pp 0) ∈ D.Om ∪ D.pos '' D.walls ∧ e.point (r, pp TT) ∈ D.Om ∪ D.pos '' D.walls := by
    rcases hend with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨Or.inl (h1 ▸ hXin), Or.inr (hwall h2 h3)⟩
    · exact ⟨Or.inr (hwall h2 h3), Or.inl (h1 ▸ hXin)⟩
  have hpath : ∀ q, e.point (r, pp q) = e.point (r, (x0, s0)) + q • vv := by
    intro q
    simp only [hpp, Edge.point, hvv]
    module
  set gam : ℝ → E3 := fun q ↦ e.point (r, pp q) with hgam
  have hgamder : ∀ q, HasDerivAt gam vv q := by
    intro q
    have h1 : gam = fun q ↦ e.point (r, (x0, s0)) + q • vv := funext hpath
    rw [h1]
    simpa using ((hasDerivAt_id q).smul_const vv).const_add (e.point (r, (x0, s0)))
  have hgamcont : Continuous gam := continuous_iff_continuousAt.mpr fun q ↦ (hgamder q).continuousAt
  have hmaps : MapsTo gam (Icc 0 TT) (D.Om ∪ D.pos '' D.walls) := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with h0 | h0
    · rw [← h0]; exact hends.1
    rcases eq_or_lt_of_le hq.2 with h1 | h1
    · rw [h1]; exact hends.2
    · exact Or.inl (hOm (hin q ⟨h0, h1⟩))
  have hcont : ContinuousOn (fun q ↦ ⟪u t (gam q), vv⟫) (Icc 0 TT) :=
    ((hu.flow_cont t ht).comp hgamcont.continuousOn hmaps).inner continuousOn_const
  have hder : ∀ q ∈ Ioo 0 TT, HasDerivAt (fun q ↦ ⟪u t (gam q), vv⟫) ⟪fderiv ℝ (u t) (gam q) vv, vv⟫ q := by
    intro q hq
    have hmem : gam q ∈ D.Om := hOm (hin q hq)
    have hdiff : DifferentiableAt ℝ (u t) (gam q) :=
      ((hu.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hmem)).differentiableAt one_ne_zero
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt q (hgamder q)
    simpa using h1.inner ℝ (hasDerivAt_const q vv)
  have hftc := enorm_sub_le_lintegral hT.le hcont hder
  have hval : ‖⟪u t (gam TT), vv⟫ - ⟪u t (gam 0), vv⟫‖ₑ = ENNReal.ofReal |⟪u t (e.point (r, p)), vv⟫| := by
    rw [Real.enorm_eq_ofReal_abs]
    congr 1
    rcases hend with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h4 : u t (gam TT) = 0 := hzero (hwall h2 h3)
      have h5 : gam 0 = e.point (r, p) := by rw [hgam]; simp only [h1]
      rw [h4, h5, inner_zero_left, zero_sub, abs_neg]
    · have h4 : u t (gam 0) = 0 := hzero (hwall h2 h3)
      have h5 : gam TT = e.point (r, p) := by rw [hgam]; simp only [h1]
      rw [h4, h5, inner_zero_left, sub_zero]
  rw [hval] at hftc
  have hvolpos := e.vol_pos hrho hh hsmall (e.beyond_subset_chart hh hc)
  rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  calc _ ≤ ENNReal.ofReal (AA * e.vol (r, p)) * ∫⁻ q in Ioo 0 TT, ‖⟪fderiv ℝ (u t) (gam q) vv, vv⟫‖ₑ := by gcongr
    _ = ∫⁻ q in Ioo 0 TT, ENNReal.ofReal (AA * e.vol (r, p)) * ‖⟪fderiv ℝ (u t) (gam q) vv, vv⟫‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ q in Ioo 0 TT, ENNReal.ofReal (AA * (1 + rho * e.kind.dist p) * bLow rho h * ((w1 ^ 2 + w2 ^ 2) / √3)) *
          e.eps (u t) (r, pp q) := by
        refine setLIntegral_mono' measurableSet_Ioo fun q hq ↦ ?_
        have hq' := hin q hq
        have hd := (e.kind.dist_beyond hc.2.1).1
        have hb := one_le_bLow hrho hh hsmall
        simp only at hd
        rw [Real.enorm_eq_ofReal_abs, Edge.eps, indicator_of_mem hq', ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := abs_inner_deriv_le (u t) (gam q) vv (hu.flow_div t ht _ (hOm hq'))
        have h2 := e.vol_compare hrho hh hsmall hc hq' fun hk ↦ hrim hk q hq
        rw [hnorm] at h1
        calc _ ≤ AA * ((1 + rho * e.kind.dist p) * bLow rho h * √(e.vol (r, pp q))) *
              ((w1 ^ 2 + w2 ^ 2) / √3 * √(2 * strainSq (u t) (gam q))) := by gcongr
          _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The flow term: the plane across an edge -/

private theorem ofReal_rpow_half (x : ℝ) : ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal √x := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos hx, ENNReal.zero_rpow_of_pos (by norm_num),
      ENNReal.ofReal_zero]

private theorem bLow_le_bfun (hrho : 0 ≤ rho) (hh : 0 < h) :
    bfun rho h = √(1 + rho * h) * bLow rho h ∧ bLow rho h ≤ bfun rho h := by
  have h0 : 0 ≤ rho * h := by positivity
  have h1 : bfun rho h = √(1 + rho * h) * bLow rho h := by
    unfold bfun bLow
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 : 1 ≤ √(1 + rho * h) := by rw [Real.one_le_sqrt]; linarith
  have h3 : 0 ≤ bLow rho h := Real.sqrt_nonneg _
  nlinarith

/-- The weight along the lines, `prof (1 + rho z) K` for `0 < z < h`. -/
private noncomputable def lineWeight (k rho h KK : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo 0 h).indicator fun z ↦ ENNReal.ofReal (prof k rho z * (1 + rho * z) * KK)

private theorem measurable_lineWeight (k rho h KK : ℝ) : Measurable (lineWeight k rho h KK) := by
  refine Measurable.indicator ?_ measurableSet_Ioo
  have := measurable_prof k rho
  fun_prop

private theorem lineMoment_le (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {KK : ℝ} (hKK : 0 ≤ KK) :
    lineMoment (lineWeight k rho h KK) ≤ ENNReal.ofReal (KK ^ 2 * ((1 + rho * h) * (π ^ 2 / 12 - log 2) / k ^ 2)) := by
  have hinner : ∀ z, 0 < z → ∫⁻ d in Ioi z, lineWeight k rho h KK d
      = ENNReal.ofReal KK * ∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d)) := by
    intro z hz
    have hset : Ioo 0 h ∩ Ioi z = Ioo z h := by
      ext d
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hz.trans h1, h2⟩, h1⟩
    unfold lineWeight
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, hset,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun d ↦ ?_
    rw [← ENNReal.ofReal_mul hKK, mul_comm]
  unfold lineMoment
  calc _ = ∫⁻ z in Ioi (0 : ℝ), (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal KK ^ 2 * (ENNReal.ofReal z *
            (∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))) ^ 2)) z := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        have hz' : 0 < z := hz
        rw [hinner z hz']
        by_cases hzh : z < h
        · rw [indicator_of_mem (show z ∈ Ioo 0 h from ⟨hz', hzh⟩)]
          ring
        · rw [indicator_of_notMem (show z ∉ Ioo 0 h from fun h1 ↦ hzh h1.2), Ioo_eq_empty hzh]
          simp
    _ = ENNReal.ofReal KK ^ 2 * ∫⁻ z in Ioo 0 h, ENNReal.ofReal z *
            (∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))) ^ 2 := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self, lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal KK ^ 2 * ENNReal.ofReal ((1 + rho * h) * (π ^ 2 / 12 - log 2) / k ^ 2) := by
        gcongr
        exact lintegral_lines k rho h hk hrho hh
    _ = _ := by rw [← ENNReal.ofReal_pow hKK, ← ENNReal.ofReal_mul (by positivity)]

/-- The constant of the lines. -/
private theorem line_constant (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) {NN cc : ℝ}
    (hNN : 0 ≤ NN) (hcc : 4 * √(NN * (π ^ 2 / 12 - log 2) / 3) ≤ cc) :
    (ENNReal.ofReal NN * lineMoment (lineWeight k rho h (bLow rho h / (Gam k rho h * √3)))) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (bfun rho h * cc / (4 * k * Gam k rho h)) := by
  have hS := Gam_pos k rho h hk hrho hh
  have hb : 0 ≤ bLow rho h := Real.sqrt_nonneg _
  have hb2 : 0 ≤ bfun rho h := Real.sqrt_nonneg _
  have h3 : 0 < √(3 : ℝ) := by positivity
  set KK := bLow rho h / (Gam k rho h * √3) with hKK
  have hK0 : 0 ≤ KK := by positivity
  calc _ ≤ (ENNReal.ofReal NN * ENNReal.ofReal (KK ^ 2 * ((1 + rho * h) * (π ^ 2 / 12 - log 2) / k ^ 2))) ^ (1 / 2 : ℝ) := by
        gcongr
        exact lineMoment_le hk hrho hh hK0
    _ = ENNReal.ofReal √((KK / k) ^ 2 * ((1 + rho * h) * (NN * (π ^ 2 / 12 - log 2)))) := by
        rw [← ENNReal.ofReal_mul hNN, ofReal_rpow_half]
        congr 2
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
          (bLow_le_bfun hrho hh).1, hKK]
        rw [Real.sqrt_div' _ (by norm_num)] at hcc
        have h5 : bLow rho h / (Gam k rho h * √3) / k * (√(1 + rho * h) * √(NN * (π ^ 2 / 12 - log 2)))
            = √(1 + rho * h) * bLow rho h / (4 * k * Gam k rho h) * (4 * (√(NN * (π ^ 2 / 12 - log 2)) / √3)) := by
          field_simp
        have h6 : √(1 + rho * h) * bLow rho h * cc / (4 * k * Gam k rho h)
            = √(1 + rho * h) * bLow rho h / (4 * k * Gam k rho h) * cc := by ring
        rw [h5, h6]
        gcongr

/-- The bound of the flow term beyond an edge, in the coordinates of the edge. -/
private noncomputable def Edge.flowBnd (e : Edge D rho h) (k : ℝ) (uu : E3 → E3) : ℝ × ℝ × ℝ → ℝ≥0∞ :=
  e.beyond.indicator fun c ↦ ENNReal.ofReal (|⟪uu (e.point c), e.kind.dX c.2 • e.dirX c.1 + e.kind.dS c.2 • e.dirS c.1⟫| *
    (prof k rho (e.kind.dist c.2) / Gam k rho h * e.vol c))

/-- Rims and square edges: the flow at a point beyond the edge. -/
private theorem EdgedWalls.flowBnd_lines (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ}
    (hc : (r, p) ∈ (W.edge i).beyond) (h1 : 0 < p.1) (h2 : 0 < p.2) (hdX : (W.edge i).kind.dX p = 1)
    (hdS : (W.edge i).kind.dS p = 1) (hdist : (W.edge i).kind.dist p = p.1 + p.2) {TT : ℝ} (hT : 0 < TT)
    (hT2 : TT ≤ max p.1 p.2) (hfluid : ∀ q ∈ Ioo 0 TT, (p.1 - q, p.2 - q) ∈ (W.edge i).kind.fluid)
    (hwall : (p.1 - TT, p.2 - TT) ∈ (W.edge i).kind.wall) :
    (W.edge i).flowBnd k (u t) (r, p)
      ≤ lineWeight k rho h (bLow rho h / (Gam k rho h * √3)) (p.1 + p.2) *
        ∫⁻ q in Ioo 0 TT, 2 * (W.edge i).eps (u t) (r, p.1 - q, p.2 - q) := by
  have hS := Gam_pos k rho h hk hrho hh
  have hsum : p.1 + p.2 < h := by
    have := hc.2.2.1.trans_le ((W.edge i).cut_le _)
    rwa [hdist] at this
  have hpr := prof_pos k rho (p.1 + p.2) hk hrho (by positivity)
  have hsq : ∀ q, 0 ≤ q → q ≤ TT → (p.1 - q) ^ 2 + (p.2 - q) ^ 2 < (2 * h) ^ 2 := by
    intro q hq0 hq1
    have hq2 : q < h := (hq1.trans hT2).trans_lt (max_lt (by linarith) (by linarith))
    have a1 : (p.1 - q) ^ 2 < h ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have a2 : (p.2 - q) ^ 2 < h ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    nlinarith
  have key := W.flow_point i hu hrho hh hsmall ht hc (-1) (-1) p.1 p.2 TT hT (fun q ↦ (p.1 - q, p.2 - q))
    (fun q ↦ by simp [sub_eq_add_neg])
    (fun q hq ↦ ⟨hc.1, hfluid q hq, hsq q hq.1.le hq.2.le, by have := hc.2.2.2; have := hq.1; simp only at *; linarith⟩)
    (fun _ q hq ↦ by have := hq.1; simp only; linarith)
    (Or.inl ⟨by simp, hwall, hsq TT hT.le le_rfl⟩) (prof k rho (p.1 + p.2) / Gam k rho h) (by positivity)
  have hin : ⟪u t ((W.edge i).point (r, p)), (-1 : ℝ) • (W.edge i).dirX r + (-1 : ℝ) • (W.edge i).dirS r⟫
      = -⟪u t ((W.edge i).point (r, p)), (1 : ℝ) • (W.edge i).dirX r + (1 : ℝ) • (W.edge i).dirS r⟫ := by
    rw [← inner_neg_right]
    congr 1
    module
  rw [hin, abs_neg] at key
  rw [Edge.flowBnd, indicator_of_mem hc]
  simp only [hdX, hdS, hdist] at key ⊢
  refine key.trans (le_of_eq ?_)
  rw [lineWeight, indicator_of_mem (show p.1 + p.2 ∈ Ioo 0 h from ⟨by positivity, hsum⟩),
    lintegral_const_mul' _ _ (by simp), ← mul_assoc]
  congr 1
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul' zero_le_two]
  congr 1
  field_simp
  norm_num

private theorem strainSq_measurable (uu : E3 → E3) : Measurable (strainSq uu) := by
  have h1 : ∀ i j : Fin 3, Measurable fun x ↦ fderiv ℝ uu x (EuclideanSpace.single j 1) i := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_fderiv_apply_const ℝ uu _)
  unfold strainSq strain
  fun_prop

private theorem Edge.measurable_eps (e : Edge D rho h) (uu : E3 → E3) : Measurable (e.eps uu) := by
  classical
  have hcont : ContinuousOn e.point e.chart := fun c hc ↦
    (e.hasFDerivAt_point hc.1).continuousAt.continuousWithinAt
  have hpt : Measurable (e.chart.piecewise e.point fun _ ↦ 0) :=
    hcont.measurable_piecewise continuousOn_const e.measurableSet_chart
  have hvol : Measurable e.vol := by
    have m1 := e.measurable_curvX
    have m2 := e.measurable_curvS
    unfold Edge.vol
    fun_prop
  have heq : e.eps uu = e.chart.indicator fun c ↦
      ENNReal.ofReal (√(2 * strainSq uu (e.chart.piecewise e.point (fun _ ↦ 0) c)) * √(e.vol c)) := by
    refine indicator_congr fun c hc ↦ ?_
    rw [piecewise_eq_of_mem _ _ _ hc]
  rw [heq]
  refine Measurable.indicator ?_ e.measurableSet_chart
  have m3 := (strainSq_measurable uu).comp hpt
  simp only [Function.comp_def] at m3
  fun_prop

/-- From the pointwise bound to the integral over the quadrant. -/
private theorem lintegral_sect_le_quadrant {kap : EdgeKind} (hkap : kap = EdgeKind.rim ∨ kap = EdgeKind.square)
    (Fun Gun : ℝ × ℝ → ℝ≥0∞) (hle : ∀ p ∈ kap.sect h, Fun p ≤ Gun p) :
    ∫⁻ p in kap.sect h, Fun p ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Gun (x, s) := by
  calc _ ≤ ∫⁻ p in kap.sect h, Gun p := setLIntegral_mono' (kap.measurableSet_sect h) hle
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), Gun p := by
        refine lintegral_mono_set fun p hp ↦ ?_
        rcases hkap with rfl | rfl
        · exact ⟨hp.1.1, hp.1.2⟩
        · exact ⟨hp.1.1, hp.1.2⟩
    _ ≤ _ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_le _

private theorem EdgedWalls.flow_plane_rim (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ}
    (hkind : (W.edge i).kind = EdgeKind.rim) :
    ∫⁻ p in (W.edge i).kind.sect h, (W.edge i).flowBnd k (u t) (r, p)
      ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
        (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ (W.edge i).eps (u t) (r, p) :=
    ((W.edge i).measurable_eps (u t)).comp measurable_prodMk_left
  refine (lintegral_sect_le_quadrant (Or.inl hkind) _
    (fun p ↦ lineWeight k rho h (bLow rho h / (Gam k rho h * √3)) (p.1 + p.2) *
        ∫⁻ q in Ioo 0 p.2, 2 * (W.edge i).eps (u t) (r, p.1 - q, p.2 - q)) ?_).trans
    ((rim_lines _ (measurable_lineWeight _ _ _ _) _ hmeas).trans ?_)
  · intro p hp
    by_cases hc : (r, p) ∈ (W.edge i).beyond
    · have hp1 := hp.1
      rw [hkind] at hp1
      obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp1
      refine W.flowBnd_lines i hu hk hrho hh hsmall ht hc h1 h2 (by rw [hkind]; rfl) (by rw [hkind]; rfl)
        (by rw [hkind]; exact add_comm _ _) h2 (le_max_right _ _) (fun q hq ↦ ?_) ?_
      · rw [hkind]
        exact sub_pos.mpr hq.2
      · rw [hkind]
        exact sub_self _
    · rw [Edge.flowBnd, indicator_of_notMem hc]
      exact zero_le
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    gcongr
    · refine line_constant hk hrho hh zero_le_two ?_
      rw [hkind]
      exact rim_c2
    · exact Measure.restrict_le_self

private theorem EdgedWalls.flow_plane_square (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ}
    (hkind : (W.edge i).kind = EdgeKind.square) :
    ∫⁻ p in (W.edge i).kind.sect h, (W.edge i).flowBnd k (u t) (r, p)
      ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
        (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ (W.edge i).eps (u t) (r, p) :=
    ((W.edge i).measurable_eps (u t)).comp measurable_prodMk_left
  refine (lintegral_sect_le_quadrant (Or.inr hkind) _
    (fun p ↦ lineWeight k rho h (bLow rho h / (Gam k rho h * √3)) (p.1 + p.2) *
        ∫⁻ q in Ioo 0 (max p.1 p.2), 2 * (W.edge i).eps (u t) (r, p.1 - q, p.2 - q)) ?_).trans
    ((square_lines _ (measurable_lineWeight _ _ _ _) _ hmeas).trans ?_)
  · intro p hp
    by_cases hc : (r, p) ∈ (W.edge i).beyond
    · have hp1 := hp.1
      rw [hkind] at hp1
      obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp1
      refine W.flowBnd_lines i hu hk hrho hh hsmall ht hc h1 h2 (by rw [hkind]; rfl) (by rw [hkind]; rfl)
        (by rw [hkind]; exact add_comm _ _) (lt_max_of_lt_left h1) le_rfl (fun q hq ↦ ?_) ?_
      · rw [hkind]
        rcases lt_max_iff.mp hq.2 with h3 | h3
        · exact Or.inl (sub_pos.mpr h3)
        · exact Or.inr (sub_pos.mpr h3)
      · rw [hkind]
        rcases le_total p.1 p.2 with h3 | h3
        · rw [max_eq_right h3]
          exact Or.inl ⟨sub_self _, sub_nonpos.mpr h3⟩
        · rw [max_eq_left h3]
          exact Or.inr ⟨sub_self _, sub_nonpos.mpr h3⟩
    · rw [Edge.flowBnd, indicator_of_notMem hc]
      exact zero_le
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    gcongr
    · refine line_constant hk hrho hh zero_le_three ?_
      rw [hkind, mul_div_cancel_left₀ _ three_ne_zero]
      exact square_c2
    · exact Measure.restrict_le_self

/-- The weight along the segments beyond a thin plate. -/
private noncomputable def plateWeight (k rho h KK : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (z * (prof k rho z * (1 + rho * z) * KK)))
      √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) *
    ENNReal.ofReal ((p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2))

private theorem measurable_plateWeight (k rho h KK : ℝ) : Measurable (plateWeight k rho h KK) := by
  have m1 := measurable_prof k rho
  have m2 : Measurable ((Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (z * (prof k rho z * (1 + rho * z) * KK)))) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioo
  have m3 : Measurable fun p : ℝ × ℝ ↦ √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) := by fun_prop
  exact (m2.comp m3).mul (by fun_prop)

private theorem lintegral_plateWeight (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (KK : ℝ) (hKK : 0 ≤ KK) :
    (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, plateWeight k rho h KK p ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (KK / k * √(gammaPlate * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
          (3 * π / 8 * (1 + 1 / gammaPlate ^ 4) + π / 4 / gammaPlate ^ 2))) := by
  have hg := gammaPlate_pos
  have hpi := pi_pos
  set NN := 3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2 with hNN
  set Th := 3 * π / 8 * (1 + 1 / gammaPlate ^ 4) + π / 4 / gammaPlate ^ 2 with hTh
  have hTh0 : 0 ≤ Th := by positivity
  set gg : ℝ → ℝ := fun z ↦ KK ^ 2 * (z * prof k rho z ^ 2 * (1 + rho * z) ^ 2 * z) with hgg
  have m1 := measurable_prof k rho
  have hmeas : Measurable ((Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z))) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hint : ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, plateWeight k rho h KK p ^ 2
      ≤ ENNReal.ofReal (gammaPlate * (KK ^ 2 * (NN / k ^ 2)) * Th) := by
    calc _ = ∫⁻ p in {p : ℝ × ℝ | 0 < p.1},
          (Ioo 0 h).indicator (fun z ↦ ENNReal.ofReal (gg z)) √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) *
          (fun z ↦ ENNReal.ofReal z ^ 2)
            ((p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2)) := by
          refine lintegral_congr fun p ↦ ?_
          rw [plateWeight, mul_pow]
          congr 1
          by_cases hz : √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ∈ Ioo 0 h
          · rw [indicator_of_mem hz, indicator_of_mem hz]
            have hz0 := hz.1
            have hpr := prof_pos k rho _ hk hrho hz0.le
            rw [← ENNReal.ofReal_pow (by positivity), hgg]
            congr 1
            ring
          · rw [indicator_of_notMem hz, indicator_of_notMem hz]
            simp
      _ = ENNReal.ofReal gammaPlate * (∫⁻ z in Ioo 0 h, ENNReal.ofReal (z * gg z)) * ENNReal.ofReal Th := by
          refine (lintegral_elliptic gammaPlate hg _ (fun z ↦ ENNReal.ofReal z ^ 2) hmeas (by fun_prop)).trans ?_
          rw [lintegral_Ioi_indicator, hTh, ← integral_angle_sq gammaPlate hg,
            ← lintegral_angle_eq gammaPlate (fun z ↦ z ^ 2) (by fun_prop) fun z _ ↦ sq_nonneg z]
          congr 1
          refine lintegral_congr fun beta ↦ ?_
          rw [ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal gammaPlate * (ENNReal.ofReal (KK ^ 2) *
            ∫⁻ z in Ioo 0 h, ENNReal.ofReal (z ^ 3 * prof k rho z ^ 2 * (1 + rho * z) ^ 2)) * ENNReal.ofReal Th := by
          congr 2
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity), hgg]
          congr 1
          ring
      _ ≤ ENNReal.ofReal gammaPlate * (ENNReal.ofReal (KK ^ 2) * ENNReal.ofReal (NN / k ^ 2)) * ENNReal.ofReal Th := by
          gcongr
          exact lintegral_plate k rho h hk hrho hh
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul' hTh0]
  calc _ ≤ ENNReal.ofReal (gammaPlate * (KK ^ 2 * (NN / k ^ 2)) * Th) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
        rw [ofReal_rpow_half]
        congr 1
        rw [show gammaPlate * (KK ^ 2 * (NN / k ^ 2)) * Th = (KK / k) ^ 2 * (gammaPlate * NN * Th) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The integral over the parameter of the segments. -/
private theorem lintegral_segments_eq :
    ∫⁻ tau in Ioo (0 : ℝ) 1, ENNReal.ofReal (gammaPlate / √(tau * |tau - (1 - gammaPlate ^ 2)|))
      = ENNReal.ofReal (gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate)))) := by
  obtain ⟨h1, h2⟩ := integral_segments gammaPlate gammaPlate_pos gammaPlate_lt_one
  rw [← h2, ENNReal.ofReal_mul gammaPlate_pos.le, ofReal_integral_eq_lintegral_ofReal h1
    (Eventually.of_forall fun tau ↦ by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun tau ↦ ?_
  rw [← ENNReal.ofReal_mul gammaPlate_pos.le, mul_one_div]

private theorem plate_constant (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) :
    ENNReal.ofReal (gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate)))) *
      (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, plateWeight k rho h (bLow rho h / (Gam k rho h * √3)) p ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (bfun rho h * EdgeKind.plate.c2 / (4 * k * Gam k rho h)) := by
  have hS := Gam_pos k rho h hk hrho hh
  have hb : 0 < bLow rho h := zero_lt_one.trans_le (one_le_bLow hrho hh hsmall)
  have hbf : 0 ≤ bfun rho h := Real.sqrt_nonneg _
  have h3 : 0 < √(3 : ℝ) := by positivity
  have hg := gammaPlate_pos
  have hg1 := gammaPlate_lt_one
  have hlog : 0 ≤ log ((1 + gammaPlate) / (1 - gammaPlate)) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have hY : 0 ≤ gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate))) := by positivity
  refine (mul_le_mul_right (lintegral_plateWeight hk hrho hh _ (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul hY]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := plate_c2
  rw [show (0.473 : ℝ) = gammaPlate from rfl] at key
  set XX := √(gammaPlate * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
          (3 * π / 8 * (1 + 1 / gammaPlate ^ 4) + π / 4 / gammaPlate ^ 2)) with hXX
  set YY := gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate))) with hYY
  calc YY * (bLow rho h / (Gam k rho h * √3) / k * XX) = bLow rho h / (4 * k * Gam k rho h) * (4 / √3 * XX * YY) := by
        field_simp
    _ ≤ bfun rho h / (4 * k * Gam k rho h) * 7.6 := by
        gcongr
        exact (bLow_le_bfun hrho hh).2
    _ = _ := by rw [EdgeKind.c2]; ring

/-- Thin plates: the flow at a point beyond the edge. -/
private theorem EdgedWalls.flowBnd_segments (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ}
    (hc : (r, p) ∈ (W.edge i).beyond) (hkind : (W.edge i).kind = EdgeKind.plate) (hp2 : p.2 ≠ 0) :
    (W.edge i).flowBnd k (u t) (r, p)
      ≤ plateWeight k rho h (bLow rho h / (Gam k rho h * √3)) p *
        ∫⁻ tau in Ioo (0 : ℝ) 1, (W.edge i).eps (u t) (r, segPoint gammaPlate tau p) := by
  have hS := Gam_pos k rho h hk hrho hh
  have hg := gammaPlate_pos
  have h1 : 0 < p.1 := by
    have := hc.2.1
    rw [hkind] at this
    exact this
  set dd := √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) with hdd
  have hdist : (W.edge i).kind.dist p = dd := by rw [hkind]; rfl
  have hdlt : dd < h := by
    have := hc.2.2.1.trans_le ((W.edge i).cut_le _)
    rwa [hdist] at this
  have hd0 : 0 < dd := by positivity
  have hdsq : dd ^ 2 = p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2 := sq_sqrt (by positivity)
  have hdX : (W.edge i).kind.dX p = p.1 / gammaPlate ^ 2 / dd := by rw [hkind]; rfl
  have hdS : (W.edge i).kind.dS p = p.2 / dd := by rw [hkind]; rfl
  have hpr := prof_pos k rho dd hk hrho hd0.le
  have hsq : ∀ tau : ℝ, 0 ≤ tau → tau ≤ 1 →
      (segPoint gammaPlate tau p).1 ^ 2 + (segPoint gammaPlate tau p).2 ^ 2 < (2 * h) ^ 2 := by
    intro tau h2 h3
    have a1 : (segPoint gammaPlate tau p).1 = p.1 / gammaPlate * (gammaPlate - (1 - tau) / gammaPlate) := by
      unfold segPoint
      field_simp
    have a2 : (gammaPlate - (1 - tau) / gammaPlate) ^ 2 ≤ 2 ^ 2 := by
      have b1 : (1 - tau) / gammaPlate ≤ 1 / gammaPlate := by gcongr; linarith
      have b2 : 0 ≤ (1 - tau) / gammaPlate := div_nonneg (by linarith) hg.le
      have b3 : 1 / gammaPlate ≤ 2.2 := by unfold gammaPlate; norm_num
      have b4 : gammaPlate = 0.473 := rfl
      refine sq_le_sq' ?_ ?_
      · linarith
      · linarith
    have a3 : (segPoint gammaPlate tau p).2 ^ 2 ≤ p.2 ^ 2 := by
      change (tau * p.2) ^ 2 ≤ p.2 ^ 2
      rw [mul_pow]
      have : tau ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg p.2]
    have a4 : (segPoint gammaPlate tau p).1 ^ 2 ≤ p.1 ^ 2 / gammaPlate ^ 2 * 2 ^ 2 := by
      rw [a1, mul_pow, div_pow]
      gcongr
    have a5 : dd ^ 2 < h ^ 2 := by nlinarith
    nlinarith [sq_nonneg p.2]
  have htop : ∀ tau ∈ Ioo (0 : ℝ) 1, tau * p.2 < (W.edge i).top r := by
    intro tau htau
    have a1 : |p.2| ≤ dd := Real.abs_le_sqrt (by have : 0 ≤ p.1 ^ 2 / gammaPlate ^ 2 := by positivity
                                                 linarith)
    have a2 : tau * p.2 ≤ |p.2| := by
      calc tau * p.2 ≤ tau * |p.2| := by have := htau.1; gcongr; exact le_abs_self _
        _ ≤ 1 * |p.2| := by gcongr; exact htau.2.le
        _ = _ := one_mul _
    rcases (W.edge i).shape with ⟨-, htop⟩ | ⟨hrim, -⟩
    · linarith [htop r]
    · rw [hkind] at hrim
      cases hrim
  have key := W.flow_point i hu hrho hh hsmall ht hc (p.1 / gammaPlate ^ 2) p.2 (p.1 * (1 - 1 / gammaPlate ^ 2)) 0 1
    one_pos (fun tau ↦ segPoint gammaPlate tau p)
    (fun tau ↦ by unfold segPoint; ext <;> simp only <;> ring)
    (fun tau htau ↦ ⟨hc.1, by rw [hkind]; exact Or.inr (mul_ne_zero htau.1.ne' hp2), hsq tau htau.1.le htau.2.le,
      htop tau htau⟩)
    (fun hrim ↦ by rw [hkind] at hrim; cases hrim)
    (Or.inr ⟨by simp [segPoint], by
      rw [hkind]
      refine ⟨by simp [segPoint], ?_⟩
      have b1 : 1 ≤ 1 / gammaPlate ^ 2 := by unfold gammaPlate; norm_num
      change p.1 * (1 - (1 - 0) / gammaPlate ^ 2) ≤ 0
      rw [sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith), hsq 0 le_rfl zero_le_one⟩)
    (prof k rho dd / Gam k rho h / dd) (by positivity)
  have hin : ⟪u t ((W.edge i).point (r, p)), (p.1 / gammaPlate ^ 2 / dd) • (W.edge i).dirX r +
        (p.2 / dd) • (W.edge i).dirS r⟫
      = ⟪u t ((W.edge i).point (r, p)), (p.1 / gammaPlate ^ 2) • (W.edge i).dirX r + p.2 • (W.edge i).dirS r⟫ / dd := by
    have hv : (p.1 / gammaPlate ^ 2 / dd) • (W.edge i).dirX r + (p.2 / dd) • (W.edge i).dirS r
        = dd⁻¹ • ((p.1 / gammaPlate ^ 2) • (W.edge i).dirX r + p.2 • (W.edge i).dirS r) := by module
    rw [hv, real_inner_smul_right]
    ring
  rw [Edge.flowBnd, indicator_of_mem hc]
  simp only [hdX, hdS, hdist] at key ⊢
  rw [hin, abs_div, abs_of_pos hd0]
  have hleft : ∀ aa vol : ℝ, aa / dd * (prof k rho dd / Gam k rho h * vol)
      = aa * (prof k rho dd / Gam k rho h / dd * vol) := fun aa vol ↦ by ring
  rw [hleft]
  refine key.trans (le_of_eq ?_)
  rw [plateWeight, ← hdd, indicator_of_mem (show dd ∈ Ioo 0 h from ⟨hd0, hdlt⟩), ← hdsq,
    ← ENNReal.ofReal_mul (by have := Real.sqrt_nonneg (1 / (1 - 2 * h * rho)); unfold bLow; positivity)]
  congr 2
  field_simp
  ring

private theorem EdgedWalls.flow_plane_plate (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) {r : ℝ}
    (hkind : (W.edge i).kind = EdgeKind.plate) :
    ∫⁻ p in (W.edge i).kind.sect h, (W.edge i).flowBnd k (u t) (r, p)
      ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
        (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmeas : Measurable fun p : ℝ × ℝ ↦ (W.edge i).eps (u t) (r, p) :=
    ((W.edge i).measurable_eps (u t)).comp measurable_prodMk_left
  have hnull : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ))
  set KK := bLow rho h / (Gam k rho h * √3)
  calc _ ≤ ∫⁻ p in (W.edge i).kind.sect h, plateWeight k rho h KK p *
          ∫⁻ tau in Ioo (0 : ℝ) 1, (W.edge i).eps (u t) (r, segPoint gammaPlate tau p) := by
        refine setLIntegral_mono_ae' ((W.edge i).kind.measurableSet_sect h) ?_
        filter_upwards [hnull] with p hp2 hp
        by_cases hc : (r, p) ∈ (W.edge i).beyond
        · exact W.flowBnd_segments i hu hk hrho hh hsmall ht hc hkind hp2
        · rw [Edge.flowBnd, indicator_of_notMem hc]
          exact zero_le
    _ ≤ ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, plateWeight k rho h KK p *
          ∫⁻ tau in Ioo (0 : ℝ) 1, (W.edge i).eps (u t) (r, segPoint gammaPlate tau p) := by
        refine lintegral_mono_set fun p hp ↦ ?_
        have hp1 := hp.1
        rw [hkind] at hp1
        exact hp1
    _ ≤ _ := by
        refine (plate_segments gammaPlate gammaPlate_pos gammaPlate_lt_one _ (measurable_plateWeight _ _ _ _) _
          hmeas).trans ?_
        rw [lintegral_segments_eq, hkind]
        gcongr
        exact plate_constant hk hrho hh hsmall

private theorem EdgedWalls.flow_plane (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ∫⁻ p in (W.edge i).kind.sect h, (W.edge i).flowBnd k (u t) (r, p)
      ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
        (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) := by
  rcases hkind : (W.edge i).kind with _ | _ | _
  · rw [← hkind]; exact W.flow_plane_rim i hu hk hrho hh hsmall ht hkind
  · rw [← hkind]; exact W.flow_plane_square i hu hk hrho hh hsmall ht hkind
  · rw [← hkind]; exact W.flow_plane_plate i hu hk hrho hh hsmall ht hkind

/-- The integral of `eps ^ 2` is the integral of the dissipation over the image of the chart. -/
private theorem EdgedWalls.lintegral_eps (W : EdgedWalls D rho h) (i : Fin W.num) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) (uu : E3 → E3) :
    ∫⁻ c, (W.edge i).eps uu c ^ 2
      = ∫⁻ x in (W.edge i).point '' (W.edge i).chart, ENNReal.ofReal (2 * strainSq uu x) := by
  rw [((W.edge i).lintegral_image hrho hh hsmall (W.injective hrho hh (fun _ ↦ hsmall) i) _ (W.edge i).measurableSet_chart subset_rfl _).2,
    ← lintegral_indicator (W.edge i).measurableSet_chart]
  refine lintegral_congr fun c ↦ ?_
  by_cases hc : c ∈ (W.edge i).chart
  · have hv := (W.edge i).vol_pos hrho hh hsmall hc
    have hs := strainSq_nonneg uu ((W.edge i).point c)
    rw [Edge.eps, indicator_of_mem hc, indicator_of_mem hc, ← ENNReal.ofReal_pow (by positivity), mul_pow,
      sq_sqrt (by positivity), sq_sqrt hv.le, ENNReal.ofReal_mul (by positivity)]
  · rw [Edge.eps, indicator_of_notMem hc, indicator_of_notMem hc]
    simp

/-- The Cauchy-Schwarz inequality along the edge. -/
private theorem lintegral_sqrt_le {pset : Set ℝ} {JJ : ℝ → ℝ≥0∞} (hJJ : Measurable JJ) :
    ∫⁻ r in pset, JJ r ^ (1 / 2 : ℝ) ≤ volume pset ^ (1 / 2 : ℝ) * (∫⁻ r, JJ r) ^ (1 / 2 : ℝ) := by
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict pset) hconj (f := fun _ ↦ 1)
    (g := fun r ↦ JJ r ^ (1 / 2 : ℝ)) aemeasurable_const (hJJ.pow_const _).aemeasurable
  have hsq : ∀ r, (JJ r ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = JJ r := by
    intro r
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, hsq, lintegral_const, Measure.restrict_apply_univ] at key
  refine key.trans ?_
  gcongr
  exact Measure.restrict_le_self

private theorem EdgeKind.c2_pos (kap : EdgeKind) : 0 < kap.c2 := by
  cases kap <;> norm_num [EdgeKind.c2]

/-- The flow term beyond one edge. -/
theorem EdgedWalls.flow_edge (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hk : 0 < k) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in (W.edge i).point '' (W.edge i).beyond,
        ENNReal.ofReal |⟪u t x, gradient (trial k rho h (W.delta hrho hh (fun _ ↦ hsmall))) x⟫|
      ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h) * √(W.edge i).length) *
        (∫⁻ x in (W.edge i).point '' (W.edge i).chart, ENNReal.ofReal (2 * strainSq (u t) x)) ^ (1 / 2 : ℝ) := by
  have hS := Gam_pos k rho h hk hrho hh
  have hb : 0 ≤ bfun rho h := Real.sqrt_nonneg _
  have hc2 := (W.edge i).kind.c2_pos
  have hmeas := (W.edge i).measurable_eps (u t)
  have hprod : ∫⁻ c, (W.edge i).eps (u t) c ^ 2 = ∫⁻ r, ∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2 :=
    lintegral_prod _ (hmeas.pow_const 2).aemeasurable
  refine (W.lintegral_beyond_le i hrho hh hsmall _ ((W.edge i).flowBnd k (u t)) ?_).trans ?_
  · intro c hc hd
    have hdist := ((W.edge i).kind.dist_beyond hc.2.1).1
    have hpr := prof_pos k rho _ hk hrho hdist.le
    rw [W.gradient_trial i hk hrho hh hsmall hc hd, Edge.flowBnd, indicator_of_mem hc, inner_smul_right,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_neg, abs_of_pos (div_pos hpr hS)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  · calc _ ≤ ∫⁻ r in (W.edge i).places, ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
          (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) :=
          lintegral_mono fun r ↦ W.flow_plane i hu hk hrho hh hsmall ht r
      _ = ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
          ∫⁻ r in (W.edge i).places, (∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
          (volume (W.edge i).places ^ (1 / 2 : ℝ) *
            (∫⁻ r, ∫⁻ p, (W.edge i).eps (u t) (r, p) ^ 2) ^ (1 / 2 : ℝ)) := by
          gcongr
          exact lintegral_sqrt_le (hmeas.pow_const 2).lintegral_prod_right'
      _ ≤ ENNReal.ofReal (bfun rho h * (W.edge i).kind.c2 / (4 * k * Gam k rho h)) *
          (ENNReal.ofReal √(W.edge i).length *
            (∫⁻ c, (W.edge i).eps (u t) c ^ 2) ^ (1 / 2 : ℝ)) := by
          rw [hprod, ← ofReal_rpow_half]
          gcongr
          exact (W.edge i).volume_places_le
      _ = _ := by
          rw [W.lintegral_eps i hrho hh hsmall, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end HeatLimit
