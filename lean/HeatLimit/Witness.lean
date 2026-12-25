-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # All hypotheses hold together: two explicit devices -/

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### The cube, its faces and the divergence theorem on it -/

/-- The point whose coordinate `i` is `a` and whose other two coordinates are `y`. -/
noncomputable def plc (i : Fin 3) (a : ℝ) (y : Fin 2 → ℝ) : E3 := WithLp.toLp 2 (i.insertNth a y : Fin 3 → ℝ)

/-- The open unit cube. -/
def cube : Set E3 := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- The closed unit cube. -/
def ccube : Set E3 := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The open unit square. -/
def sq : Set (Fin 2 → ℝ) := {y | ∀ j, y j ∈ Ioo (0 : ℝ) 1}

lemma plc_same (i : Fin 3) (a : ℝ) (y : Fin 2 → ℝ) : plc i a y i = a := by simp [plc]

lemma plc_succAbove (i : Fin 3) (a : ℝ) (y : Fin 2 → ℝ) (j : Fin 2) : plc i a y (i.succAbove j) = y j := by
  simp [plc]

lemma plc_mem_cube {i : Fin 3} {a : ℝ} {y : Fin 2 → ℝ} : plc i a y ∈ cube ↔ a ∈ Ioo (0 : ℝ) 1 ∧ y ∈ sq := by
  simp only [cube, sq, mem_ofPred_eq, Fin.forall_iff_succAbove i, plc_same, plc_succAbove]

lemma plc_mem_ccube {i : Fin 3} {a : ℝ} {y : Fin 2 → ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hy : y ∈ sq) :
    plc i a y ∈ ccube := by
  simp only [ccube, mem_ofPred_eq, Fin.forall_iff_succAbove i, plc_same, plc_succAbove]
  exact ⟨ha, fun j ↦ Ioo_subset_Icc_self (hy j)⟩

lemma plc_eq (i : Fin 3) (a b : ℝ) (y : Fin 2 → ℝ) :
    plc i a y = plc i b y + (a - b) • EuclideanSpace.single i 1 := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [plc_same]
  · simp [plc_succAbove]

lemma exists_plc (i : Fin 3) (x : E3) : plc i (x i) (fun j ↦ x (i.succAbove j)) = x := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [plc_same]
  · simp [plc_succAbove]

lemma cube_subset : cube ⊆ ccube := fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

lemma isOpen_cube : IsOpen cube := by
  simp only [cube, ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop)

lemma isOpen_sq : IsOpen sq := by
  simp only [sq, ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop)

lemma isCompact_ccube : IsCompact ccube := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  convert h1.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)

lemma convex_ccube : Convex ℝ ccube := by
  intro x hx y hy a b ha hb hab i
  simpa using (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab

lemma volume_cube : volume cube ≠ ⊤ := ((measure_mono cube_subset).trans_lt isCompact_ccube.measure_lt_top).ne

lemma volume_sq : volume sq ≠ ⊤ := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h2 : sq ⊆ Set.pi univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1 := fun y hy i _ ↦ Ioo_subset_Icc_self (hy i)
  exact ((measure_mono h2).trans_lt h1.measure_lt_top).ne

lemma continuous_plc (i : Fin 3) : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ plc i p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simpa using continuous_fst
  · simp only [Fin.insertNth_apply_succAbove]
    fun_prop

lemma plc_mp (i : Fin 3) : MeasurePreserving fun p : ℝ × (Fin 2 → ℝ) ↦ plc i p.1 p.2 :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).symm

lemma plc_emb (i : Fin 3) : MeasurableEmbedding fun p : ℝ × (Fin 2 → ℝ) ↦ plc i p.1 p.2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm.measurableEmbedding

lemma plc_mp_cube (i : Fin 3) : MeasurePreserving (fun p : ℝ × (Fin 2 → ℝ) ↦ plc i p.1 p.2)
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict sq)) (volume.restrict cube) := by
  have h1 := (plc_mp i).restrict_preimage isOpen_cube.measurableSet
  have h2 : (fun p : ℝ × (Fin 2 → ℝ) ↦ plc i p.1 p.2) ⁻¹' cube = Ioo (0 : ℝ) 1 ×ˢ sq := by
    ext p; simp [plc_mem_cube]
  rwa [h2, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1

lemma hasDerivAt_plc (i : Fin 3) (y : Fin 2 → ℝ) (a : ℝ) :
    HasDerivAt (fun r ↦ plc i r y) (EuclideanSpace.single i 1) a := by
  have h1 : (fun r ↦ plc i r y) = fun r ↦ plc i 0 y + (r - 0) • EuclideanSpace.single i (1 : ℝ) := by
    ext1 r; exact plc_eq i r 0 y
  rw [h1]
  simpa using (((hasDerivAt_id a).sub_const 0).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (plc i 0 y)

lemma ae_diff {H : E3 → E3} {C : ℝ≥0} (hH : LipschitzOnWith C H ccube) :
    ∀ᵐ x ∂volume.restrict cube, DifferentiableAt ℝ H x := by
  filter_upwards [(hH.mono cube_subset).ae_differentiableWithinAt isOpen_cube.measurableSet,
    ae_restrict_mem isOpen_cube.measurableSet] with x hx hmem
  exact hx.differentiableAt (isOpen_cube.mem_nhds hmem)

lemma integrable_partial {H : E3 → E3} {C : ℝ≥0} (hH : LipschitzOnWith C H ccube) (i : Fin 3) :
    IntegrableOn (fun x ↦ fderiv ℝ H x (EuclideanSpace.single i 1) i) cube := by
  have hm : Measurable fun x ↦ fderiv ℝ H x (EuclideanSpace.single i 1) i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable.comp (measurable_fderiv_apply_const ℝ H _)
  refine Measure.integrableOn_of_bounded (M := C) volume_cube hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_cube.measurableSet] with x hx
  have h1 := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_cube.mem_nhds hx) (hH.mono cube_subset)
  refine (PiLp.norm_apply_le _ i).trans (((fderiv ℝ H x).le_opNorm _).trans ?_)
  simpa using h1

lemma lip_line {H : E3 → E3} {C : ℝ≥0} (hH : LipschitzOnWith C H ccube) (i : Fin 3) {y : Fin 2 → ℝ} (hy : y ∈ sq) :
    LipschitzOnWith C (fun a ↦ H (plc i a y) i) (Icc (0 : ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have h1 := hH.dist_le_mul _ (plc_mem_ccube (i := i) ha hy) _ (plc_mem_ccube (i := i) hb hy)
  have h2 : dist (plc i a y) (plc i b y) = dist a b := by
    rw [plc_eq i a b y, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [Real.dist_eq]
  rw [h2] at h1
  refine le_trans ?_ h1
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le (H (plc i a y) - H (plc i b y)) i

lemma integral_partial {H : E3 → E3} {C : ℝ≥0} (hH : LipschitzOnWith C H ccube) (i : Fin 3) :
    ∫ x in cube, fderiv ℝ H x (EuclideanSpace.single i 1) i
      = ∫ y in sq, (H (plc i 1 y) i - H (plc i 0 y) i) := by
  have hint := integrable_partial hH i
  rw [← (plc_mp_cube i).integral_comp (plc_emb i)]
  have hint2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ H (plc i p.1 p.2) (EuclideanSpace.single i 1) i)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict sq)) :=
    ((plc_mp_cube i).integrable_comp_emb (plc_emb i)).2 hint
  rw [integral_prod_symm _ hint2]
  have hae := (plc_mp_cube i).quasiMeasurePreserving.ae (ae_diff hH)
  have hae2 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict sq)
    (ν := volume.restrict (Ioo (0 : ℝ) 1))).quasiMeasurePreserving.ae hae)
  refine integral_congr_ae ?_
  filter_upwards [hae2, ae_restrict_mem isOpen_sq.measurableSet] with y hy hmem
  have h1 : ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) 1), fderiv ℝ H (plc i a y) (EuclideanSpace.single i 1) i
      = deriv (fun r ↦ H (plc i r y) i) a := by
    filter_upwards [hy] with a ha
    have h2 := (DifferentiableAt.hasFDerivAt ha).comp_hasDerivAt a (hasDerivAt_plc i y a)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt a h2).deriv.symm
  have h3 := (show LipschitzOnWith C (fun a ↦ H (plc i a y) i) (uIcc (0 : ℝ) 1) by
    rw [uIcc_of_le zero_le_one]; exact lip_line hH i hmem).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [integral_congr_ae h1, ← h3, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma lip_bounded {E : Type*} [NormedAddCommGroup E] {f : E3 → E} (hf : ContinuousOn f ccube) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ccube, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_ccube.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- The product of a Lipschitz function and a smooth field is Lipschitz on the closed cube. -/
lemma lip_smul {w : E3 → ℝ} {C : ℝ≥0} (hw : LipschitzWith C w) {F : E3 → E3} (hF : ContDiff ℝ 1 F) :
    ∃ K, LipschitzOnWith K (fun x ↦ w x • F x) ccube := by
  obtain ⟨K1, hK1⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero convex_ccube isCompact_ccube
  obtain ⟨B1, hB1, hb1⟩ := lip_bounded hw.continuous.continuousOn
  obtain ⟨B2, hB2, hb2⟩ := lip_bounded hF.continuous.continuousOn
  refine ⟨Real.toNNReal (B1 * K1 + C * B2), LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have h1 : w x • F x - w y • F y = w x • (F x - F y) + (w x - w y) • F y := by
    rw [smul_sub, sub_smul]; abel
  have h2 := hK1.norm_sub_le hx hy
  have h3 : ‖w x - w y‖ ≤ C * ‖x - y‖ := hw.norm_sub_le x y
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, dist_eq_norm]
  have h4 := mul_le_mul (hb1 x hx) h2 (norm_nonneg _) hB1
  have h5 := mul_le_mul h3 (hb2 y hy) (norm_nonneg _) (by positivity)
  linarith

/-- The set of the six faces. -/
abbrev Face : Type := Fin 3 × Bool

/-- The boundary points: a face and a point in the plane. -/
abbrev Bdry : Type := Face × (Fin 2 → ℝ)

/-- The coordinate of a face. -/
noncomputable def side (b : Bool) : ℝ := if b then 1 else 0

/-- The direction of the outer normal. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The place of a boundary point. -/
noncomputable def bpos (z : Bdry) : E3 := plc z.1.1 (side z.1.2) z.2

/-- The outer normal. -/
noncomputable def bnormal (z : Bdry) : E3 := sgn z.1.2 • EuclideanSpace.single z.1.1 1

/-- The area. -/
noncomputable def bsurf : Measure Bdry := ∑ k : Face, (volume.restrict sq).map (Prod.mk k)

lemma measurable_bpos : Measurable bpos := by
  refine measurable_from_prod_countable_right fun k ↦ ?_
  exact ((continuous_plc k.1).comp ((continuous_const (y := side k.2)).prodMk continuous_id)).measurable

lemma measurable_bnormal : Measurable bnormal :=
  (measurable_of_countable fun k : Face ↦ (sgn k.2 • EuclideanSpace.single k.1 1 : E3)).comp measurable_fst

lemma norm_bnormal (z : Bdry) : ‖bnormal z‖ = 1 := by
  rcases z with ⟨⟨i, b⟩, y⟩
  cases b <;> simp [bnormal, sgn]

lemma ae_bsurf {p : Bdry → Prop} (hp : ∀ k, ∀ y ∈ sq, p (k, y)) : ∀ᵐ z ∂bsurf, p z := by
  rw [bsurf, ae_finsetSum_measure_iff]
  intro k _
  rw [(measurableEmbedding_prodMk_left k).ae_map_iff]
  filter_upwards [ae_restrict_mem isOpen_sq.measurableSet] with y hy
  exact hp k y hy

lemma inner_bnormal (v : E3) (z : Bdry) : ⟪v, bnormal z⟫ = sgn z.1.2 * v z.1.1 := by
  rw [bnormal, inner_smul_right, EuclideanSpace.inner_single_right]
  simp

lemma bpos_inside {z : Bdry} (hz : z.2 ∈ sq) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : bpos z - s • bnormal z ∈ cube := by
  rcases z with ⟨⟨i, b⟩, y⟩
  have h1 : bpos ((i, b), y) - s • bnormal ((i, b), y) = plc i (side b - s * sgn b) y := by
    rw [plc_eq i _ (side b) y, bpos, bnormal, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  rw [h1, plc_mem_cube]
  refine ⟨?_, hz⟩
  obtain ⟨h2, h3⟩ := hs
  cases b <;> simp only [side, sgn] <;> constructor <;> norm_num <;> linarith

lemma bpos_frontier {z : Bdry} (hz : z.2 ∈ sq) : bpos z ∈ frontier cube := by
  rw [isOpen_cube.frontier_eq]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · have h1 : Continuous fun s : ℝ ↦ bpos z - s • bnormal z := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_smul, sub_zero] at h2
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using bpos_inside hz hs
  · obtain ⟨⟨i, b⟩, y⟩ := z
    have h2 := (plc_mem_cube.1 h1).1
    cases b <;> simp [side] at h2

/-- The divergence theorem on the cube for fields that are Lipschitz on the closed cube. -/
lemma divThm_cube {H : E3 → E3} {C : ℝ≥0} (hH : LipschitzOnWith C H ccube) :
    IntegrableOn (divergence H) cube ∧ Integrable (fun z ↦ ⟪H (bpos z), bnormal z⟫) bsurf ∧
      ∫ x in cube, divergence H x = ∫ z, ⟪H (bpos z), bnormal z⟫ ∂bsurf := by
  have hcomp : ∀ k : Face, Integrable (fun y ↦ ⟪H (bpos (k, y)), bnormal (k, y)⟫) (volume.restrict sq) := by
    intro k
    obtain ⟨B, hB, hb⟩ := lip_bounded hH.continuousOn
    have hside : side k.2 ∈ Icc (0 : ℝ) 1 := by cases k.2 <;> simp [side]
    have hcont : ContinuousOn (fun y ↦ ⟪H (bpos (k, y)), bnormal (k, y)⟫) sq := by
      refine ContinuousOn.inner (𝕜 := ℝ) ?_
        (show ContinuousOn (fun _ ↦ bnormal (k, 0)) sq from continuousOn_const)
      refine hH.continuousOn.comp
        ((continuous_plc k.1).comp ((continuous_const (y := side k.2)).prodMk continuous_id)).continuousOn ?_
      exact fun y hy ↦ plc_mem_ccube hside hy
    refine IntegrableOn.of_bound volume_sq.lt_top (hcont.aestronglyMeasurable isOpen_sq.measurableSet) B ?_
    · filter_upwards [ae_restrict_mem isOpen_sq.measurableSet] with y hy
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_bnormal, mul_one]
      exact hb _ (plc_mem_ccube hside hy)
  have hall : ∀ k ∈ (Finset.univ : Finset Face), Integrable (fun z ↦ ⟪H (bpos z), bnormal z⟫)
      ((volume.restrict sq).map (Prod.mk k)) := fun k _ ↦
    (measurableEmbedding_prodMk_left (β := Fin 2 → ℝ) k).integrable_map_iff.2 (hcomp k)
  have hsum : Integrable (fun z ↦ ⟪H (bpos z), bnormal z⟫) bsurf := by
    unfold bsurf; exact integrable_finsetSum_measure.2 hall
  refine ⟨?_, hsum, ?_⟩
  · exact integrable_finsetSum _ fun i _ ↦ integrable_partial hH i
  · unfold divergence bsurf
    rw [integral_finsetSum _ fun i _ ↦ integrable_partial hH i, integral_finsetSum_measure hall]
    simp_rw [(measurableEmbedding_prodMk_left _).integral_map]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_partial hH i, Fintype.sum_bool, ← integral_add (hcomp (i, true)) (hcomp (i, false))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [inner_bnormal, bpos, side, sgn]
    simp
    ring

/-! ### The flow and the temperature -/

/-- The flow: it turns in horizontal planes. -/
noncomputable def flow (x : E3) : E3 :=
  !₂[x 2 * (1 - x 2) * (x 0 * (1 - x 0)) ^ 2 * (2 * (x 1 * (1 - x 1)) * (1 - 2 * x 1)),
    -(x 2 * (1 - x 2) * (x 1 * (1 - x 1)) ^ 2 * (2 * (x 0 * (1 - x 0)) * (1 - 2 * x 0))), 0]

lemma flow_0 (x : E3) :
    flow x 0 = x 2 * (1 - x 2) * (x 0 * (1 - x 0)) ^ 2 * (2 * (x 1 * (1 - x 1)) * (1 - 2 * x 1)) := rfl

lemma flow_1 (x : E3) :
    flow x 1 = -(x 2 * (1 - x 2) * (x 1 * (1 - x 1)) ^ 2 * (2 * (x 0 * (1 - x 0)) * (1 - 2 * x 0))) := rfl

lemma flow_2 (x : E3) : flow x 2 = 0 := rfl

lemma contDiff_flow : ContDiff ℝ 1 flow := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, flow_0]; fun_prop
  · simp only [Fin.mk_one, flow_1]; fun_prop
  · simp only [Fin.reduceFinMk, flow_2]; fun_prop

lemma flow_zero {x : E3} (i : Fin 3) (hx : x i = 0 ∨ x i = 1) : flow x = 0 := by
  ext k
  fin_cases i <;> fin_cases k <;> rcases hx with hx | hx <;> simp at hx <;> simp [flow, hx]

lemma flow_bpos (z : Bdry) : flow (bpos z) = 0 := by
  refine flow_zero z.1.1 ?_
  rw [bpos, plc_same, side]
  cases z.1.2 <;> simp

lemma partial_eq {F : E3 → E3} (hF : ContDiff ℝ 1 F) (x : E3) (i j : Fin 3) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ F (x + s • EuclideanSpace.single j 1) i) d 0) :
    fderiv ℝ F x (EuclideanSpace.single j 1) i = d := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have h2 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using (hF.differentiable one_ne_zero x).hasFDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1)).unique hd

lemma hasDerivAt_bump (a : ℝ) : HasDerivAt (fun s : ℝ ↦ (a + s) * (1 - (a + s))) (1 - 2 * a) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
  convert h1.mul (h1.const_sub 1) using 1
  ring

lemma flow_partial_0 (x : E3) : fderiv ℝ flow x (EuclideanSpace.single 0 1) 0
    = x 2 * (1 - x 2) * (2 * (x 0 * (1 - x 0)) * (1 - 2 * x 0)) * (2 * (x 1 * (1 - x 1)) * (1 - 2 * x 1)) := by
  refine partial_eq contDiff_flow x 0 0 ?_
  simp only [flow_0]
  simp
  convert (((hasDerivAt_bump (x 0)).pow 2).const_mul (x 2 * (1 - x 2))).mul_const
    (2 * (x 1 * (1 - x 1)) * (1 - 2 * x 1)) using 1
  simp

lemma flow_partial_1 (x : E3) : fderiv ℝ flow x (EuclideanSpace.single 1 1) 1
    = -(x 2 * (1 - x 2) * (2 * (x 1 * (1 - x 1)) * (1 - 2 * x 1)) * (2 * (x 0 * (1 - x 0)) * (1 - 2 * x 0))) := by
  refine partial_eq contDiff_flow x 1 1 ?_
  simp only [flow_1]
  simp
  convert ((((hasDerivAt_bump (x 1)).pow 2).const_mul (x 2 * (1 - x 2))).mul_const
    (2 * (x 0 * (1 - x 0)) * (1 - 2 * x 0))).neg using 1
  simp

lemma flow_partial_2 (x : E3) : fderiv ℝ flow x (EuclideanSpace.single 2 1) 2 = 0 := by
  refine partial_eq contDiff_flow x 2 2 ?_
  simp only [flow_2]
  exact hasDerivAt_const _ _

lemma div_flow (x : E3) : divergence flow x = 0 := by
  rw [divergence, Fin.sum_univ_three, flow_partial_0, flow_partial_1, flow_partial_2]
  ring

lemma continuous_strainSq : Continuous (strainSq flow) := by
  have h1 : ∀ i j : Fin 3, Continuous fun x ↦ fderiv ℝ flow x (EuclideanSpace.single j 1) i := fun i j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      ((contDiff_flow.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  unfold strainSq strain
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (((h1 i j).add (h1 j i)).div_const 2).pow 2

lemma integrable_cont {f : E3 → ℝ} (hf : Continuous f) : IntegrableOn f cube :=
  (hf.continuousOn.integrableOn_compact isCompact_ccube).mono_set cube_subset

lemma power_pos : 0 < ∫ x in cube, strainSq flow x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ strainSq_nonneg _ x)
    (integrable_cont continuous_strainSq)]
  refine (continuous_strainSq.isOpen_support.inter isOpen_cube).measure_pos volume ⟨!₂[1 / 4, 1 / 4, 1 / 2], ?_, ?_⟩
  · refine ne_of_gt ?_
    have h1 : 0 < strain flow !₂[1 / 4, 1 / 4, 1 / 2] 0 0 ^ 2 := by
      refine pow_pos ?_ 2
      rw [strain, flow_partial_0]
      simp
      norm_num
    refine h1.trans_le ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j, strain flow !₂[1 / 4, 1 / 4, 1 / 2] i j ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0))
    exact Finset.single_le_sum (f := fun j ↦ strain flow !₂[1 / 4, 1 / 4, 1 / 2] 0 j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  · intro i
    fin_cases i <;> simp <;> norm_num

/-- The temperature: `1 - x₃` or `1`. -/
def temp (be : ℝ) (x : E3) : ℝ := 1 - be * x 2

lemma contDiff_temp (be : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (temp be) := by unfold temp; fun_prop

lemma lip_temp (be : ℝ) : LipschitzWith ‖be‖₊ (temp be) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : temp be x - temp be y = -(be * (x - y) 2) := by simp [temp]; ring
  rw [Real.dist_eq, h1, abs_neg, abs_mul, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 2) (abs_nonneg _)

lemma grad_temp (be : ℝ) (x : E3) : gradient (temp be) x = (-be) • EuclideanSpace.single 2 1 := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).const_mul be).const_sub 1
  refine h1.congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_single_left]

lemma grad_temp_eq (be : ℝ) : gradient (temp be) = fun _ ↦ (-be) • EuclideanSpace.single 2 1 :=
  funext (grad_temp be)

lemma memLp_cont {E : Type*} [NormedAddCommGroup E] {f : E3 → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict cube) := by
  obtain ⟨C, -, hC⟩ := lip_bounded hf.continuousOn
  have : IsFiniteMeasure (volume.restrict cube) := ⟨by simpa using volume_cube.lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem isOpen_cube.measurableSet] with x hx
  exact hC x (cube_subset hx)

/-! ### The devices -/

/-- The bottom of the cube. -/
abbrev bottom : Face := (2, false)

lemma restrict_bsurf (k : Face) {A : Set (Fin 2 → ℝ)} (hsub : A ⊆ sq) (hA : MeasurableSet A) :
    bsurf.restrict {z | z.1 = k ∧ z.2 ∈ A} = (volume.restrict A).map (Prod.mk k) := by
  ext s hs
  rw [Measure.restrict_apply hs, bsurf, Measure.finsetSum_apply, Finset.sum_eq_single k]
  · rw [(measurableEmbedding_prodMk_left k).map_apply, (measurableEmbedding_prodMk_left k).map_apply,
      Measure.restrict_apply' isOpen_sq.measurableSet, Measure.restrict_apply' hA]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub h.2⟩⟩
  · intro k' _ hk
    rw [(measurableEmbedding_prodMk_left k').map_apply]
    convert measure_empty (μ := volume.restrict sq)
    ext y
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma bpos_bottom (y : Fin 2 → ℝ) (s : ℝ) : bpos (bottom, y) - s • bnormal (bottom, y) = plc 2 s y := by
  rw [plc_eq 2 s 0 y, bpos, bnormal]
  simp [side, sgn]

/-- The cube whose bottom is heated on the part `A`, whose faces `K` are cold and whose other walls are insulated. -/
noncomputable abbrev dev (A : Set (Fin 2 → ℝ)) (hA : MeasurableSet A) (hsub : A ⊆ sq) (h0 : volume A ≠ 0)
    (K : Set Face) (hK : bottom ∉ K) : Device where
  Om := cube
  isOpen_Om := isOpen_cube
  volume_Om := volume_cube
  Bd := Bdry
  measBd := inferInstance
  surf := bsurf
  pos := bpos
  measurable_pos := measurable_bpos
  normal := bnormal
  measurable_normal := measurable_bnormal
  norm_normal := norm_bnormal
  inward := ae_bsurf fun k y hy ↦ by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using bpos_inside (z := (k, y)) hy hs
  on_boundary := ae_bsurf fun k y hy ↦ bpos_frontier hy
  G := {z | z.1 = bottom ∧ z.2 ∈ A}
  inward_heated := fun z hz ↦ by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using bpos_inside (hsub hz.2) hs
  Ins := {z | z.2 ∈ sq ∧ ¬ (z.1 = bottom ∧ z.2 ∈ A) ∧ z.1 ∉ K}
  Cold := {z | z.1 ∈ K ∧ z.2 ∈ sq}
  Op := ∅
  measurable_G := (measurable_fst (measurableSet_singleton bottom)).inter (measurable_snd hA)
  measurable_Ins := (measurable_snd isOpen_sq.measurableSet).inter
    (((measurable_fst (measurableSet_singleton bottom)).inter (measurable_snd hA)).compl.inter
      (measurable_fst K.toFinite.measurableSet.compl))
  measurable_Cold := (measurable_fst K.toFinite.measurableSet).inter (measurable_snd isOpen_sq.measurableSet)
  measurable_Op := MeasurableSet.empty
  disjoint_G_Ins := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.1 h1
  disjoint_G_Cold := Set.disjoint_left.2 fun _ h1 h2 ↦ hK (h1.1 ▸ h2.1)
  disjoint_G_Op := disjoint_empty _
  disjoint_Ins_Cold := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.2 h2.1
  disjoint_Ins_Op := disjoint_empty _
  disjoint_Cold_Op := disjoint_empty _
  covers := ae_bsurf fun k y hy ↦ by
    by_cases h1 : k = bottom ∧ y ∈ A
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : k ∈ K
      · exact Or.inl (Or.inr ⟨h2, hy⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h1, h2⟩))
  area_ne_top := by
    rw [← Measure.restrict_apply_univ, restrict_bsurf bottom hsub hA,
      (measurableEmbedding_prodMk_left bottom).map_apply, preimage_univ, Measure.restrict_apply_univ]
    exact ((measure_mono hsub).trans_lt volume_sq.lt_top).ne
  area_ne_zero := by
    rw [← Measure.restrict_apply_univ, restrict_bsurf bottom hsub hA,
      (measurableEmbedding_prodMk_left bottom).map_apply, preimage_univ, Measure.restrict_apply_univ]
    exact h0

section Dev

variable {A : Set (Fin 2 → ℝ)} {hA : MeasurableSet A} {hsub : A ⊆ sq} {h0 : volume A ≠ 0} {K : Set Face}
  {hK : bottom ∉ K}

lemma walls_dev : (dev A hA hsub h0 K hK).walls = {z | z.2 ∈ sq} := by
  ext z
  simp only [Device.walls, mem_union, mem_ofPred_eq]
  constructor
  · rintro ((h1 | h1) | h1)
    exacts [hsub h1.2, h1.1, h1.2]
  · intro h1
    by_cases h2 : z.1 = bottom ∧ z.2 ∈ A
    · exact Or.inl (Or.inl h2)
    · by_cases h3 : z.1 ∈ K
      · exact Or.inr ⟨h3, h1⟩
      · exact Or.inl (Or.inr ⟨h1, h2, h3⟩)

lemma divThm_dev {H : E3 → E3} (hH : ∃ C, LipschitzOnWith C H ccube) {Fn : Bdry → ℝ}
    (hFn : ∀ z, Fn z = ⟪H (bpos z), bnormal z⟫) : (dev A hA hsub h0 K hK).DivThm H Fn := by
  obtain ⟨C, hC⟩ := hH
  obtain rfl : Fn = fun z ↦ ⟪H (bpos z), bnormal z⟫ := funext hFn
  exact divThm_cube hC

lemma normalDeriv_temp (be : ℝ) (z : Bdry) :
    (dev A hA hsub h0 K hK).normalDeriv (temp be) z = ⟪(-be) • EuclideanSpace.single 2 1, bnormal z⟫ := by
  rw [Device.normalDeriv, grad_temp_eq]
  exact tendsto_const_nhds.limUnder_eq

lemma isRegular_dev (be : ℝ) : IsRegular (dev A hA hsub h0 K hK) (fun _ ↦ flow) (fun _ ↦ temp be) where
  trace t _ := ae_of_all _ fun z _ ↦ by
    have h1 : Continuous fun s : ℝ ↦ temp be (bpos z - s • bnormal z) :=
      (contDiff_temp be (n := 0)).continuous.comp (by fun_prop)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  trace_flow t _ := ae_of_all _ fun z hz ↦ absurd hz (notMem_empty z)
  normal_limit t _ := ae_of_all _ fun z ↦ ⟨_, by simp only [grad_temp]; exact tendsto_const_nhds⟩
  div_grad t _ w hw := divThm_dev (by
    obtain ⟨⟨C, hC⟩, -⟩ := hw
    simp only [grad_temp]
    exact lip_smul hC contDiff_const) fun z ↦ by
      rw [normalDeriv_temp, grad_temp]; exact (real_inner_smul_left _ _ _).symm
  div_grad_self t _ := divThm_dev (by
    simp only [grad_temp]
    exact lip_smul (lip_temp be) contDiff_const) fun z ↦ by
      rw [normalDeriv_temp, grad_temp]; exact (real_inner_smul_left _ _ _).symm
  div_flow t _ w hw := divThm_dev (by
    obtain ⟨⟨C, hC⟩, -⟩ := hw
    exact lip_smul hC contDiff_flow) fun z ↦ by simp [flow_bpos]
  div_carried t _ w hw := divThm_dev (by
    obtain ⟨⟨C, hC⟩, -⟩ := hw
    simp only [mul_smul]
    exact lip_smul hC ((contDiff_temp be).smul contDiff_flow)) fun z ↦ by simp [flow_bpos]
  div_carried_self t _ := divThm_dev (by
    simp only [pow_two, mul_smul]
    exact lip_smul (lip_temp be) ((contDiff_temp be).smul contDiff_flow)) fun z ↦ by simp [flow_bpos]
  temp_sq t _ := memLp_cont (contDiff_temp be (n := 0)).continuous
  flow_sq t _ := memLp_cont contDiff_flow.continuous
  grad_sq t _ := by rw [grad_temp_eq]; exact memLp_cont continuous_const
  strain_sq t _ := integrable_cont continuous_strainSq
  time_weight w _ tau _ := by simp
  time_self tau _ := by simp
  bounded := ⟨_, fun t _ ↦ le_rfl⟩

lemma isHeatFlow_dev {be : ℝ} (h : (be = 0 ∧ K = ∅) ∨ (be = 1 ∧ A = sq ∧ K = {(2, true)})) :
    IsHeatFlow (dev A hA hsub h0 K hK) 1 (fun _ ↦ flow) (fun _ ↦ temp be) := by
  refine ⟨fun _ ↦ ∅, ?_⟩
  exact {
    flow_smooth := fun t _ ↦ contDiff_flow.contDiffOn
    flow_cont := fun t _ ↦ contDiff_flow.continuous.continuousOn
    flow_div := fun t _ x _ ↦ div_flow x
    flow_wall := fun t _ z _ ↦ flow_bpos z
    temp_smooth := fun t _ ↦ (contDiff_temp be).contDiffOn
    temp_cont := fun t _ ↦ (contDiff_temp be (n := 0)).continuous.continuousOn
    temp_time := fun t _ x _ ↦ differentiableAt_const _
    heat := fun t _ x _ ↦ by
      rw [grad_temp_eq]
      simp [divergence, inner_smul_right, EuclideanSpace.inner_single_right, flow_2]
    heated := fun t _ z hz ↦ by
      have h1 : bpos z 2 = 0 := by
        obtain ⟨⟨i, b⟩, y⟩ := z
        obtain ⟨h2, -⟩ := hz
        simp only [bottom, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        simp [bpos, plc_same, side]
      rw [unitTemp, indicator_of_mem hz]
      show temp be (bpos z) = 1
      simp [temp, h1]
    insulated := fun t _ ↦ ae_of_all _ fun z hz ↦ by
      rw [normalDeriv_temp, inner_bnormal]
      rcases h with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩
      · simp
      · obtain ⟨⟨i, b⟩, y⟩ := z
        obtain ⟨h1, h2, h3⟩ := hz
        have h4 : i ≠ 2 := by
          rintro rfl
          cases b
          · exact h2 ⟨rfl, h1⟩
          · exact h3 rfl
        simp [h4]
    cold := fun t _ z hz ↦ by
      rw [unitTemp, indicator_of_notMem (fun h1 : z ∈ {z : Bdry | z.1 = bottom ∧ z.2 ∈ A} ↦ hK (h1.1 ▸ hz.1))]
      show temp be (bpos z) = 0
      rcases h with ⟨-, rfl⟩ | ⟨rfl, -, rfl⟩
      · exact absurd hz.1 (notMem_empty _)
      · obtain ⟨⟨i, b⟩, y⟩ := z
        obtain ⟨h1, -⟩ := hz
        simp only [mem_singleton_iff, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp [temp, bpos, plc_same, side]
    inlet := fun t _ z hz ↦ absurd hz (notMem_empty z)
    outlet := fun t _ ↦ ae_of_all _ fun z hz ↦ absurd hz (notMem_empty z)
    regular := isRegular_dev be }

lemma bpos_bottom_two (y : Fin 2 → ℝ) : bpos (bottom, y) 2 = 0 := by simp [bpos, plc_same, side]

lemma dist_low (x p : E3) : |x 2 - p 2| ≤ dist x p := by
  rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - p) 2

lemma infDist_low (x : E3) : |x 2| ≤ Metric.infDist x (dev A hA hsub h0 K hK).heatedPlace := by
  obtain ⟨y0, hy0⟩ := nonempty_of_measure_ne_zero h0
  have hne : (dev A hA hsub h0 K hK).heatedPlace.Nonempty := ⟨bpos (bottom, y0), (bottom, y0), ⟨rfl, hy0⟩, rfl⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro _ ⟨⟨k, y⟩, ⟨h1, -⟩, rfl⟩
  obtain rfl : k = bottom := h1
  have h2 := dist_low x (bpos (bottom, y))
  rwa [bpos_bottom_two, sub_zero] at h2

/-- The points above `A` up to the height `l`. -/
def above (A : Set (Fin 2 → ℝ)) (l : ℝ) : Set E3 := {x | x 2 ∈ Ioo 0 l ∧ (fun j ↦ x (Fin.succAbove 2 j)) ∈ A}

lemma plc_mem_above {l s : ℝ} {y : Fin 2 → ℝ} : plc 2 s y ∈ above A l ↔ s ∈ Ioo 0 l ∧ y ∈ A := by
  simp only [above, mem_ofPred_eq, plc_same, plc_succAbove]

lemma measurable_above {l : ℝ} (hA : MeasurableSet A) : MeasurableSet (above A l) := by
  have h1 : ∀ i : Fin 3, Measurable fun x : E3 ↦ x i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable
  exact (h1 2 measurableSet_Ioo).inter ((measurable_pi_iff.2 fun j ↦ h1 _) hA)

lemma above_subset {l : ℝ} (hsub : A ⊆ sq) (hl1 : l ≤ 1) : above A l ⊆ cube := by
  intro x hx
  rw [← exists_plc 2 x] at hx ⊢
  rw [plc_mem_above] at hx
  exact plc_mem_cube.2 ⟨⟨hx.1.1, hx.1.2.trans_le hl1⟩, hsub hx.2⟩

lemma lintegral_above {l : ℝ} (hA : MeasurableSet A) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in above A l, F x = ∫⁻ y in A, ∫⁻ s in Ioo 0 l, F (plc 2 s y) := by
  have h1 := (plc_mp 2).restrict_preimage (measurable_above (l := l) hA)
  have h2 : (fun p : ℝ × (Fin 2 → ℝ) ↦ plc 2 p.1 p.2) ⁻¹' above A l = Ioo 0 l ×ˢ A := by
    ext p; simp [plc_mem_above]
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [← h1.lintegral_comp hF]
  exact lintegral_prod_symm' _ (hF.comp (continuous_plc 2).measurable)

/-- The normal coordinates above `A`. -/
noncomputable def facesDev (A : Set (Fin 2 → ℝ)) (hA : MeasurableSet A) (hsub : A ⊆ sq) (h0 : volume A ≠ 0)
    (K : Set Face) (hK : bottom ∉ K) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) : Faces (dev A hA hsub h0 K hK) 0 l where
  kap1 := fun _ ↦ 0
  kap2 := fun _ ↦ 0
  len := fun _ ↦ l
  near := above A l
  measurable_kap1 := measurable_const
  measurable_kap2 := measurable_const
  measurable_len := measurable_const
  measurable_near := measurable_above hA
  kap1_ge := by simp
  kap2_ge := by simp
  len_pos := fun _ _ ↦ hl
  len_le := fun _ _ ↦ le_rfl
  volume_pos := by simp
  near_subset := above_subset hsub hl1
  mem_near := by
    rintro ⟨k, y⟩ ⟨h1, h2⟩ s hs
    obtain rfl : k = bottom := h1
    show bpos (bottom, y) - s • bnormal (bottom, y) ∈ above A l
    rw [bpos_bottom]
    exact plc_mem_above.2 ⟨hs, h2⟩
  tube := by
    intro F hF
    rw [lintegral_above hA hF]
    show _ = ∫⁻ z in {z : Bdry | z.1 = bottom ∧ z.2 ∈ A}, _ ∂bsurf
    rw [restrict_bsurf bottom hsub hA, (measurableEmbedding_prodMk_left _).lintegral_map]
    refine lintegral_congr fun y ↦ lintegral_congr fun s ↦ ?_
    show _ = F (bpos (bottom, y) - s • bnormal (bottom, y)) * _
    rw [bpos_bottom]
    simp

end Dev

lemma isMean_const (c : ℝ) : IsMean (fun _ ↦ c) c := by
  refine ⟨fun _ _ ↦ intervalIntegrable_const, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with tau htau
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-! ### The first device -/

lemma volume_sq_ne : volume sq ≠ 0 :=
  (isOpen_sq.measure_pos volume ⟨fun _ ↦ 1 / 2, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩).ne'

/-- The cube with a warm bottom and a cold top. -/
noncomputable abbrev devWalls : Device :=
  dev sq isOpen_sq.measurableSet subset_rfl volume_sq_ne {(2, true)} (by simp)

lemma dist_plc (s : ℝ) (y : Fin 2 → ℝ) : dist (plc 2 s y) (plc 2 0 y) = |s| := by
  rw [plc_eq 2 s 0 y, dist_eq_norm, add_sub_cancel_left, norm_smul]
  simp

/-- The heated bottom of the first device. -/
noncomputable def wallsDev : Walls devWalls 0 1 where
  __ := facesDev sq isOpen_sq.measurableSet subset_rfl volume_sq_ne {(2, true)} (by simp) one_pos le_rfl
  dist_eq := by
    rintro ⟨k, y⟩ ⟨h1, h2⟩ s hs
    obtain rfl : k = bottom := h1
    show Metric.infDist (bpos (bottom, y) - s • bnormal (bottom, y)) devWalls.heatedPlace = s
    rw [bpos_bottom]
    have hs0 : 0 < s := hs.1
    have hmem : plc 2 0 y ∈ devWalls.heatedPlace := ⟨(bottom, y), ⟨rfl, h2⟩, by simp [bpos, side]⟩
    apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_plc, abs_of_pos hs0]
    · refine le_trans ?_ (infDist_low _)
      rw [plc_same, abs_of_pos hs0]
  apart := by
    rintro ⟨k, y⟩ (⟨h1, -⟩ | h1)
    · obtain rfl : k = (2, true) := h1
      refine le_trans ?_ (infDist_low _)
      simp [bpos, plc_same, side]
    · exact absurd h1 (notMem_empty _)
  covered := by
    filter_upwards [ae_restrict_mem isOpen_cube.measurableSet] with x hx _
    show x ∈ above sq 1
    rw [← exists_plc 2 x] at hx ⊢
    exact plc_mem_above.2 (plc_mem_cube.1 hx)

lemma powerRate_flow_pos (D : Device) (hD : D.Om = cube) (t : ℝ) : 0 < powerRate D 1 (fun _ ↦ flow) t := by
  rw [powerRate, hD]
  have := power_pos
  positivity

lemma heatRate_walls (t : ℝ) : 0 < heatRate devWalls 1 (fun _ ↦ temp 1) t := by
  have h1 : ∫ z in devWalls.G, devWalls.normalDeriv (temp 1) z ∂devWalls.surf
      = ∫ _ in devWalls.G, (1 : ℝ) ∂devWalls.surf := by
    refine setIntegral_congr_fun devWalls.measurable_G ?_
    rintro ⟨k, y⟩ ⟨h2, -⟩
    obtain rfl : k = bottom := h2
    simp only [normalDeriv_temp, inner_bnormal]
    simp [sgn]
  rw [heatRate, h1, one_mul, setIntegral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos devWalls.area_ne_zero devWalls.area_ne_top

/-! ### The second device -/

/-- One half of the open unit square. -/
def half : Set (Fin 2 → ℝ) := {y | y ∈ sq ∧ y 0 < 1 / 2}

lemma isOpen_half : IsOpen half := isOpen_sq.inter (isOpen_Iio.preimage (continuous_apply 0))

lemma half_subset : half ⊆ sq := fun _ hy ↦ hy.1

lemma volume_half_ne : volume half ≠ 0 :=
  (isOpen_half.measure_pos volume ⟨fun _ ↦ 1 / 4, fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num⟩).ne'

/-- The cube whose bottom is warm on one half. -/
noncomputable abbrev devHalf : Device :=
  dev half isOpen_half.measurableSet half_subset volume_half_ne ∅ (by simp)

lemma plc_two_0 (s : ℝ) (y : Fin 2 → ℝ) : plc 2 s y 0 = y 0 := plc_succAbove 2 s y 0

lemma plc_two_1 (s : ℝ) (y : Fin 2 → ℝ) : plc 2 s y 1 = y 1 := plc_succAbove 2 s y 1

lemma plc_one_0 (s : ℝ) (y : Fin 2 → ℝ) : plc 1 s y 0 = y 0 := plc_succAbove 1 s y 0

lemma plc_one_2 (s : ℝ) (y : Fin 2 → ℝ) : plc 1 s y 2 = y 1 := plc_succAbove 1 s y 1

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma mem_sq_iff {a b : ℝ} : ![a, b] ∈ sq ↔ a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 := by
  simp only [sq, mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma plc_two_surj (x : E3) : plc 2 (x 2) ![x 0, x 1] = x :=
  ext3 (plc_two_0 _ _) (plc_two_1 _ _) (plc_same _ _ _)

/-- The edge between the warm and the insulated half of the bottom. -/
noncomputable def rimEdge : Edge devHalf 0 (1 / 8) where
  kind := EdgeKind.rim
  length := 1
  length_pos := one_pos
  base := fun r ↦ plc 1 r ![1 / 2, 0]
  dirE := fun _ ↦ EuclideanSpace.single 1 1
  dirX := fun _ ↦ EuclideanSpace.single 0 1
  dirS := fun _ ↦ EuclideanSpace.single 2 1
  curvX := fun _ ↦ 0
  curvS := fun _ ↦ 0
  top := fun _ ↦ 1
  corners := ∅
  startHeated := false
  endHeated := false
  top_pos := fun _ _ ↦ one_pos
  measurable_curvX := measurable_const
  measurable_curvS := measurable_const
  measurable_top := measurable_const
  continuousOn_top := continuousOn_const
  frame := fun _ _ ↦ by
    have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).comp ![1, 0, 2] (by decide)
    convert h1 using 1
    ext1 i
    fin_cases i <;> rfl
  hasDerivAt_base := fun r _ ↦ hasDerivAt_plc 1 _ r
  hasDerivAt_dirX := fun r _ ↦ by simpa using hasDerivAt_const r _
  hasDerivAt_dirS := fun r _ ↦ by simpa using hasDerivAt_const r _
  shape := Or.inl ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

lemma rim_point (c : ℝ × ℝ × ℝ) : rimEdge.point c = plc 2 c.2.2 ![1 / 2 + c.2.1, c.1] := by
  show plc 1 c.1 ![1 / 2, 0] + c.2.1 • EuclideanSpace.single 0 1 + c.2.2 • EuclideanSpace.single 2 1 = _
  apply ext3
  · simp [plc_two_0, plc_one_0]
  · simp [plc_two_1, plc_same]
  · simp [plc_one_2, plc_same]

lemma rim_places {r : ℝ} : r ∈ rimEdge.places ↔ r ∈ Ioo (0 : ℝ) 1 := by simp [Edge.places, rimEdge]

lemma rim_base_dist (r r' : ℝ) : dist (rimEdge.base r') (rimEdge.base r) = |r' - r| := by
  have hsub : rimEdge.base r' - rimEdge.base r = (r' - r) • EuclideanSpace.single 1 (1 : ℝ) := by
    apply ext3
    · simp [rimEdge, plc_one_0]
    · simp [rimEdge, plc_same]
    · simp [rimEdge, plc_one_2]
  simp [dist_eq_norm, hsub, norm_smul]

lemma rim_alone : rimEdge.Alone where
  corners := rfl
  curv_le _ := by simp [rimEdge]
  plane r _ r' _ _ ho := by
    have hsub : rimEdge.base r' - rimEdge.base r = (r' - r) • EuclideanSpace.single 1 (1 : ℝ) := by
      apply ext3
      · simp [rimEdge, plc_one_0]
      · simp [rimEdge, plc_same]
      · simp [rimEdge, plc_one_2]
    change ⟪rimEdge.base r' - rimEdge.base r, EuclideanSpace.single 1 (1 : ℝ)⟫ = 0 at ho
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq] at ho
    simp at ho
    linarith
  piece r _ r' _ hd t ht := by
    rw [rim_base_dist] at hd ⊢
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith)] at hd; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)] at hd; rw [abs_of_nonpos (by linarith)]; linarith

lemma dist_sq_ge_coords (x y : E3) : (x 0 - y 0) ^ 2 + (x 2 - y 2) ^ 2 ≤ dist x y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 1 - y 1)]

lemma infDist_half_ge_beyond {x : E3} (hx0 : 1 / 2 < x 0) (hx2 : 0 < x 2) :
    (x 0 - 1 / 2) ^ 2 + x 2 ^ 2 ≤ Metric.infDist x devHalf.heatedPlace ^ 2 := by
  have hne : devHalf.heatedPlace.Nonempty :=
    ⟨bpos (bottom, ![1 / 4, 1 / 2]), ⟨(bottom, ![1 / 4, 1 / 2]),
      ⟨rfl, mem_sq_iff.2 ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by norm_num⟩, rfl⟩⟩
  have hle : √((x 0 - 1 / 2) ^ 2 + x 2 ^ 2) ≤ Metric.infDist x devHalf.heatedPlace := by
    refine (Metric.le_infDist hne).2 ?_
    rintro _ ⟨⟨k, y⟩, ⟨h1, h2, h3⟩, rfl⟩
    obtain rfl : k = bottom := h1
    have hy0 : bpos (bottom, y) 0 < 1 / 2 := by simpa [bpos, side, plc_two_0] using h3
    have hy2 : bpos (bottom, y) 2 = 0 := bpos_bottom_two y
    refine Real.sqrt_le_iff.2 ⟨dist_nonneg, ?_⟩
    have h4 := dist_sq_ge_coords x (bpos (bottom, y))
    rw [hy2, sub_zero] at h4
    nlinarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

lemma isOpen_above_half : IsOpen (above half (1 / 8)) := by
  have heq : above half (1 / 8) = {x : E3 | (0 < x 0 ∧ x 0 < 1 / 2) ∧ (0 < x 1 ∧ x 1 < 1) ∧ (0 < x 2 ∧ x 2 < 1 / 8)} := by
    ext x
    constructor
    · intro hx
      rw [← plc_two_surj x] at hx
      obtain ⟨h2, hsq, h0⟩ := plc_mem_above.1 hx
      obtain ⟨hx0, hx1⟩ := mem_sq_iff.1 hsq
      exact ⟨⟨hx0.1, h0⟩, hx1, h2⟩
    · rintro ⟨⟨h0a, h0b⟩, h1, h2⟩
      rw [← plc_two_surj x]
      exact plc_mem_above.2 ⟨h2, mem_sq_iff.2 ⟨⟨h0a, by linarith⟩, h1⟩, h0b⟩
  rw [heq]
  have c0 : Continuous fun x : E3 ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have c1 : Continuous fun x : E3 ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have c2 : Continuous fun x : E3 ↦ x 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  exact ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)).inter
    (((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)).inter
      ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const)))

lemma ae_coord_ne : ∀ᵐ x : E3 ∂volume.restrict cube, x 0 ≠ 1 / 2 := by
  refine ae_restrict_of_ae ?_
  have h1 : ∀ᵐ y : Fin 3 → ℝ, y 0 ≠ 1 / 2 := Measure.ae_eval_ne (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0 (1 / 2)
  exact (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae h1

/-- The heated wall of the second device, with its edge. -/
noncomputable def edgesDev : EdgedWalls devHalf 0 (1 / 8) where
  __ := facesDev half isOpen_half.measurableSet half_subset volume_half_ne ∅ (by simp)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  dist_eq := by
    rintro ⟨k, y⟩ ⟨h1, h2⟩ s hs
    obtain rfl : k = bottom := h1
    show Metric.infDist (bpos (bottom, y) - s • bnormal (bottom, y)) devHalf.heatedPlace = s
    rw [bpos_bottom]
    have hs0 : 0 < s := hs.1
    have hmem : plc 2 0 y ∈ devHalf.heatedPlace := ⟨(bottom, y), ⟨rfl, h2⟩, by simp [bpos, side]⟩
    apply le_antisymm
    · refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_plc, abs_of_pos hs0]
    · refine le_trans ?_ (infDist_low _)
      rw [plc_same, abs_of_pos hs0]
  apart := by
    rintro z (⟨h1, -⟩ | h1)
    · exact absurd h1 (notMem_empty _)
    · exact absurd h1 (notMem_empty _)
  num := 1
  edge := fun _ ↦ rimEdge
  geom := fun _ ↦ Or.inl rim_alone
  fluid := by
    rintro - _ ⟨⟨r, x, s⟩, ⟨h1, h2, h3, -⟩, rfl⟩
    rw [rim_places] at h1
    have h4 : 0 < s := h2
    norm_num at h3
    rw [rim_point]
    refine plc_mem_cube.2 ⟨⟨h4, ?_⟩, mem_sq_iff.2 ⟨⟨?_, ?_⟩, h1⟩⟩ <;> dsimp only <;>
      nlinarith [sq_nonneg x, sq_nonneg s]
  wall := by
    rintro - ⟨r, x, s⟩ h1 h2 h3
    rw [rim_places] at h1
    obtain rfl : s = 0 := h2
    norm_num at h3
    rw [rim_point, walls_dev]
    refine ⟨(bottom, ![1 / 2 + x, r]), mem_sq_iff.2 ⟨⟨?_, ?_⟩, h1⟩, by simp [bpos, side]⟩ <;> nlinarith [sq_nonneg x]
  heatedFace := by
    rintro - r h1 x ⟨h2, h3⟩
    rw [rim_places] at h1
    rw [rim_point]
    refine ⟨(bottom, ![1 / 2 + x, r]), ⟨rfl, mem_sq_iff.2 ⟨⟨?_, ?_⟩, h1⟩, ?_⟩, by simp [bpos, side]⟩
    · linarith
    · linarith
    · show 1 / 2 + x < 1 / 2
      linarith
  heatedSide := by
    rintro - h1
    exact absurd h1 (by simp [rimEdge])
  insulatedSide := by
    rintro - - r h1 x ⟨h2, h3⟩
    rw [rim_places] at h1
    rw [rim_point]
    refine ⟨(bottom, ![1 / 2 + x, r]), ⟨mem_sq_iff.2 ⟨⟨?_, ?_⟩, h1⟩, ?_, notMem_empty _⟩, by simp [bpos, side]⟩
    · linarith
    · linarith
    · rintro ⟨-, -, h4⟩
      have h5 : 1 / 2 + x < 1 / 2 := h4
      linarith
  start_heated _ h := absurd h (by simp [rimEdge])
  end_heated _ h := absurd h (by simp [rimEdge])
  separate := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  near_open _ := isOpen_above_half
  near_edge := by
    rintro - r _ x hx hd
    rw [← plc_two_surj x] at hx
    obtain ⟨h2, hsq, h0⟩ := plc_mem_above.1 hx
    obtain ⟨hx0, hx1⟩ := mem_sq_iff.1 hsq
    have hbase0 : rimEdge.base r 0 = 1 / 2 := by simp [rimEdge, plc_one_0]
    have hbase2 : rimEdge.base r 2 = 0 := by simp [rimEdge, plc_one_2]
    have hsqd : (x 0 - 1 / 2) ^ 2 + x 2 ^ 2 ≤ dist x (rimEdge.base r) ^ 2 := by
      have h1 := dist_sq_ge_coords x (rimEdge.base r)
      rwa [hbase0, hbase2, sub_zero] at h1
    refine ⟨(x 1, x 0 - 1 / 2, x 2), ⟨rim_places.2 hx1, h2.1, hsqd.trans_lt (by nlinarith [dist_nonneg (x := x) (y := rimEdge.base r)]),
      by change x 2 < 1; linarith [h2.2]⟩, ?_, hsqd, ?_⟩
    · rw [rim_point]; simp only [add_sub_cancel]; exact plc_two_surj x
    · have h0' : x 0 < 1 / 2 := h0
      have hpl : rimEdge.kind.planar (x 0 - 1 / 2, x 2) = x 2 := by
        show x 2 + max (x 0 - 1 / 2) 0 = x 2
        rw [max_eq_right (by linarith), add_zero]
      rw [hpl]
      refine (min_le_left _ _).trans ?_
      have h3 := infDist_low (A := half) (K := ∅) x (hA := isOpen_half.measurableSet) (hsub := half_subset)
        (h0 := volume_half_ne) (hK := by simp)
      rwa [abs_of_pos h2.1] at h3
  covered := by
    filter_upwards [ae_restrict_mem isOpen_cube.measurableSet, ae_coord_ne] with x hx hne hd
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    rcases lt_or_gt_of_ne hne with h3 | h3
    · left
      have hlow := infDist_low (A := half) (K := ∅) x (hA := isOpen_half.measurableSet) (hsub := half_subset)
        (h0 := volume_half_ne) (hK := by simp)
      rw [abs_of_pos h2.1] at hlow
      show x ∈ above half (1 / 8)
      rw [← plc_two_surj x]
      exact plc_mem_above.2 ⟨⟨h2.1, hlow.trans_lt hd⟩, mem_sq_iff.2 ⟨h0, h1⟩, h3⟩
    · right
      have hsq := infDist_half_ge_beyond h3 h2.1
      refine ⟨0, (x 1, x 0 - 1 / 2, x 2), ⟨rim_places.2 h1, h2.1,
        hsq.trans_lt (by nlinarith [Metric.infDist_nonneg (x := x) (s := devHalf.heatedPlace)]),
        by change x 2 < 1; exact h2.2⟩, ?_, ⟨by linarith, h2.1⟩, hsq, Or.inr (by simp [Edge.cut, rimEdge])⟩
      rw [rim_point]; simp only [add_sub_cancel]; exact plc_two_surj x

end HeatLimit

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- The hypotheses of Theorem 3.2 hold together, with a heat and a power that are positive: a unit cube with a warm
bottom, a cold top and insulated sides, in which the fluid turns in horizontal planes and `T = 1 - x₃`. -/
theorem witness_walls : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (Walls D 0 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P :=
  ⟨devWalls, fun _ ↦ flow, fun _ ↦ temp 1, heatRate devWalls 1 (fun _ ↦ temp 1) 0,
    powerRate devWalls 1 (fun _ ↦ flow) 0,
    ⟨wallsDev⟩, isHeatFlow_dev (Or.inr ⟨rfl, rfl, rfl⟩), isMean_const _, isMean_const _, heatRate_walls 0,
    powerRate_flow_pos _ rfl 0⟩

/-- The hypotheses of Theorems 4.1 and 5.2 hold together, with a rim and a positive power: a cube whose bottom is warm
on one half, all other walls are insulated, the same flow and `T = 1`. -/
theorem witness_edges : ∃ (D : Device) (h : ℝ) (W : EdgedWalls D 0 h) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    0 < W.num ∧ JointCase D 1 1 0 h 0.60 1.18 W u T q P ∧ (∀ t x, T t x = 1) ∧ 0 < P := by
  refine ⟨devHalf, 1 / 8, edgesDev, fun _ ↦ flow, fun _ ↦ temp 0, heatRate devHalf 1 (fun _ ↦ temp 0) 0,
    powerRate devHalf 1 (fun _ ↦ flow) 0, one_pos, ?_, fun _ _ ↦ by simp [temp], powerRate_flow_pos _ rfl 0⟩
  exact {
    alpha_pos := one_pos
    mu_pos := one_pos
    rho_nonneg := le_rfl
    h_pos := by norm_num
    height := Or.inl le_rfl
    flow := isHeatFlow_dev (Or.inl ⟨rfl, rfl⟩)
    temp_mem := fun _ t _ x _ ↦ by simp [temp]
    heat_mean := isMean_const _
    power_mean := isMean_const _
    c1_pos := by norm_num
    c2_pos := by norm_num
    c1_ge := fun _ ↦ le_rfl
    c2_ge := fun _ ↦ le_rfl }

end HeatLimit
