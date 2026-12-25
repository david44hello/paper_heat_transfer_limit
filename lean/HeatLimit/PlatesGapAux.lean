-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.PlatesGapFlow

/-! # Two plates: coordinates, the normals of a plate, and the device in which the plates are exchanged -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {base : Set (ℝ × ℝ)} {z0 sg b : ℝ}

/-! ### Coordinates -/

/-- The point with the coordinates `(p.1, p.2, s)`. -/
noncomputable def gapPt (p : ℝ × ℝ) (s : ℝ) : E3 := WithLp.toLp 2 ![p.1, p.2, s]

theorem gapPt_zero (p : ℝ × ℝ) (s : ℝ) : gapPt p s 0 = p.1 := rfl

theorem gapPt_one (p : ℝ × ℝ) (s : ℝ) : gapPt p s 1 = p.2 := rfl

theorem gapPt_two (p : ℝ × ℝ) (s : ℝ) : gapPt p s 2 = s := rfl

/-- Space as the product of the height and the plane. -/
noncomputable def gapEquiv : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

theorem gapEquiv_apply (y : E3) : gapEquiv y = (y 2, (y 0, y 1)) := rfl

theorem measurePreserving_gapEquiv : MeasurePreserving gapEquiv := by
  have m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have m2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have m3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact m3.comp (m2.comp m1)

theorem gapEquiv_symm (s : ℝ) (p : ℝ × ℝ) : gapEquiv.symm (s, p) = gapPt p s := by
  apply gapEquiv.injective
  rw [MeasurableEquiv.apply_symm_apply, gapEquiv_apply, gapPt_zero, gapPt_one, gapPt_two]

theorem measurable_coord (i : Fin 3) : Measurable fun x : E3 ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

theorem measurable_plane : Measurable fun x : E3 ↦ (x 0, x 1) := (measurable_coord 0).prodMk (measurable_coord 1)

theorem measurable_gapPt : Measurable fun c : (ℝ × ℝ) × ℝ ↦ gapPt c.1 c.2 := by
  have h1 : (fun c : (ℝ × ℝ) × ℝ ↦ gapPt c.1 c.2) = fun c ↦ gapEquiv.symm (c.2, c.1) := by
    ext1 c; rw [gapEquiv_symm]
  rw [h1]
  exact gapEquiv.symm.measurable.comp (measurable_snd.prodMk measurable_fst)

/-- Fubini on a set `base × I`. -/
theorem lintegral_base_prod (hbase : MeasurableSet base) {I : Set ℝ} (hI : MeasurableSet I) {F : E3 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in {x : E3 | (x 0, x 1) ∈ base ∧ x 2 ∈ I}, F x = ∫⁻ p in base, ∫⁻ s in I, F (gapPt p s) := by
  have hms : MeasurableSet {x : E3 | (x 0, x 1) ∈ base ∧ x 2 ∈ I} :=
    (measurable_plane hbase).inter (measurable_coord 2 hI)
  have h0 : MeasurePreserving gapEquiv.symm := measurePreserving_gapEquiv.symm gapEquiv
  have h1 := h0.restrict_preimage hms
  have h2 : gapEquiv.symm ⁻¹' {x : E3 | (x 0, x 1) ∈ base ∧ x 2 ∈ I} = I ×ˢ base := by
    ext ⟨s, p⟩
    simp only [mem_preimage, gapEquiv_symm, mem_ofPred_eq, gapPt_zero, gapPt_one, gapPt_two, mem_prod]
    exact and_comm
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [← h1.lintegral_comp hF]
  refine (lintegral_prod_symm' (fun c ↦ F (gapEquiv.symm c)) (hF.comp gapEquiv.symm.measurable)).trans ?_
  simp only [gapEquiv_symm]

/-- A plane at a fixed height has the volume 0. -/
theorem volume_plane (cc : ℝ) : volume {x : E3 | x 2 = cc} = 0 := by
  have h1 : {x : E3 | x 2 = cc} = gapEquiv ⁻¹' ({cc} ×ˢ univ) := by
    ext x; simp [gapEquiv_apply]
  rw [h1, measurePreserving_gapEquiv.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-! ### The points above and below a plate -/

/-- The points at heights between 0 and `b` above (`sg = 1`) or below (`sg = -1`) the plate `base` at the height
`z0`. -/
def slab (base : Set (ℝ × ℝ)) (z0 sg b : ℝ) : Set E3 := {x | (x 0, x 1) ∈ base ∧ sg * (x 2 - z0) ∈ Ioo 0 b}

/-- The distance from the plane of the plate. -/
def gapHgt (z0 sg : ℝ) (x : E3) : ℝ := sg * (x 2 - z0)

theorem measurable_gapHgt : Measurable (gapHgt z0 sg) := ((measurable_coord 2).sub_const z0).const_mul sg

theorem measurableSet_slab (hbase : MeasurableSet base) : MeasurableSet (slab base z0 sg b) :=
  (measurable_plane hbase).inter (measurable_gapHgt measurableSet_Ioo)

theorem coord_sub_le (x y : E3) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  have h1 := PiLp.norm_apply_le (x - y) i
  rwa [← dist_eq_norm, Real.norm_eq_abs] at h1

theorem abs_sg (hsg : sg = 1 ∨ sg = -1) : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp

theorem sg_mul_self (hsg : sg = 1 ∨ sg = -1) : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num

theorem gapHgt_lipschitz (hsg : sg = 1 ∨ sg = -1) : LipschitzWith 1 (gapHgt z0 sg) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : gapHgt z0 sg x - gapHgt z0 sg y = sg * (x 2 - y 2) := by unfold gapHgt; ring
  rw [Real.dist_eq, h1, abs_mul, abs_sg hsg, NNReal.coe_one]
  exact mul_le_mul_of_nonneg_left (coord_sub_le x y 2) zero_le_one

theorem gapHgt_le_dist (hsg : sg = 1 ∨ sg = -1) {x y : E3} (hy : y 2 = z0) : gapHgt z0 sg x ≤ dist x y := by
  have h1 : gapHgt z0 sg x ≤ |sg * (x 2 - y 2)| := by rw [hy]; exact le_abs_self _
  refine h1.trans ?_
  rw [abs_mul, abs_sg hsg, one_mul]
  exact coord_sub_le x y 2

/-- The point at the height `s` over a point of the plate. -/
theorem plate_point {y : D.Bd} (h2 : D.pos y 2 = z0) (hn : D.normal y = -(sg • EuclideanSpace.single 2 1)) (s : ℝ) :
    D.pos y - s • D.normal y = gapPt (D.pos y 0, D.pos y 1) (z0 + sg * s) := by
  ext i
  fin_cases i
  · simp [hn, gapPt]
  · simp [hn, gapPt]
  · simp [hn, gapPt, h2, mul_comm]

theorem gapHgt_gapPt (hsg : sg = 1 ∨ sg = -1) (p : ℝ × ℝ) (s : ℝ) : gapHgt z0 sg (gapPt p (z0 + sg * s)) = s := by
  rw [gapHgt, gapPt_two, add_sub_cancel_left, ← mul_assoc, sg_mul_self hsg, one_mul]

/-- The heights over a plate, as a change of variables on the line. -/
theorem lintegral_height (hsg : sg = 1 ∨ sg = -1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in {r : ℝ | sg * (r - z0) ∈ Ioo 0 b}, f r = ∫⁻ s in Ioo 0 b, f (z0 + sg * s) := by
  have h1 : MeasurePreserving fun s : ℝ ↦ z0 + sg * s := by
    rcases hsg with rfl | rfl
    · simpa using measurePreserving_add_left (volume : Measure ℝ) z0
    · simpa [sub_eq_add_neg] using Measure.measurePreserving_sub_left (volume : Measure ℝ) z0
  have h2 : MeasurableSet {r : ℝ | sg * (r - z0) ∈ Ioo 0 b} :=
    (measurable_id.sub_const z0).const_mul sg measurableSet_Ioo
  rw [← h1.setLIntegral_comp_preimage h2 hf]
  congr 2
  ext s
  simp only [mem_preimage, mem_ofPred_eq, add_sub_cancel_left, ← mul_assoc, sg_mul_self hsg, one_mul]

/-- The integral over the slab, along the normals of the plate. -/
theorem lintegral_slab (hbase : MeasurableSet base) (hsg : sg = 1 ∨ sg = -1) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in slab base z0 sg b, F x = ∫⁻ p in base, ∫⁻ s in Ioo 0 b, F (gapPt p (z0 + sg * s)) := by
  have h2 : MeasurableSet {r : ℝ | sg * (r - z0) ∈ Ioo 0 b} :=
    (measurable_id.sub_const z0).const_mul sg measurableSet_Ioo
  have h1 := lintegral_base_prod hbase h2 hF
  rw [slab]
  refine h1.trans (lintegral_congr fun p ↦ ?_)
  exact lintegral_height hsg (hF.comp (measurable_gapPt.comp (measurable_const.prodMk measurable_id)))

/-- A plate in the sense of `G`: its place, its normal and its area. -/
structure IsPlate (D : Device) (base : Set (ℝ × ℝ)) (z0 sg b : ℝ) : Prop where
  measurable_base : MeasurableSet base
  side : sg = 1 ∨ sg = -1
  height_pos : 0 < b
  slab_subset : slab base z0 sg b ⊆ D.Om
  place : ∀ y ∈ D.G, (D.pos y 0, D.pos y 1) ∈ base ∧ D.pos y 2 = z0
  norm_eq : ∀ y ∈ D.G, D.normal y = -(sg • EuclideanSpace.single 2 1)
  area_eq : (D.surf.restrict D.G).map (fun z ↦ (D.pos z 0, D.pos z 1)) = volume.restrict base

theorem IsPlate.point (S : IsPlate D base z0 sg b) {y : D.Bd} (hy : y ∈ D.G) (s : ℝ) :
    D.pos y - s • D.normal y = gapPt (D.pos y 0, D.pos y 1) (z0 + sg * s) :=
  plate_point (S.place y hy).2 (S.norm_eq y hy) s

theorem IsPlate.gapHgt_point (S : IsPlate D base z0 sg b) {y : D.Bd} (hy : y ∈ D.G) (s : ℝ) :
    gapHgt z0 sg (D.pos y - s • D.normal y) = s := by
  rw [S.point hy, gapHgt_gapPt S.side]

/-- The normals of a plate. -/
noncomputable def IsPlate.faces (S : IsPlate D base z0 sg b) : Faces D 0 b where
  kap1 := fun _ ↦ 0
  kap2 := fun _ ↦ 0
  len := fun _ ↦ b
  near := slab base z0 sg b
  measurable_kap1 := measurable_const
  measurable_kap2 := measurable_const
  measurable_len := measurable_const
  measurable_near := measurableSet_slab S.measurable_base
  kap1_ge := fun _ _ ↦ by simp
  kap2_ge := fun _ _ ↦ by simp
  len_pos := fun _ _ ↦ S.height_pos
  len_le := fun _ _ ↦ le_rfl
  volume_pos := fun _ _ _ _ ↦ by simp
  near_subset := S.slab_subset
  mem_near := fun y hy s hs ↦ by
    have h1 := S.gapHgt_point hy s
    refine ⟨?_, ?_⟩
    · rw [S.point hy]; exact (S.place y hy).1
    · have h2 : sg * ((D.pos y - s • D.normal y) 2 - z0) = s := h1
      rw [h2]; exact hs
  tube := fun F hF ↦ by
    have hg : Measurable fun p : ℝ × ℝ ↦ ∫⁻ s in Ioo 0 b, F (gapPt p (z0 + sg * s)) := by
      refine Measurable.lintegral_prod_right' (f := fun c : (ℝ × ℝ) × ℝ ↦ F (gapPt c.1 (z0 + sg * c.2))) ?_
      exact hF.comp (measurable_gapPt.comp
        (measurable_fst.prodMk (measurable_const.add (measurable_snd.const_mul sg))))
    have hpl : Measurable fun z : D.Bd ↦ (D.pos z 0, D.pos z 1) := measurable_plane.comp D.measurable_pos
    rw [lintegral_slab S.measurable_base S.side hF, ← S.area_eq, lintegral_map hg hpl]
    refine setLIntegral_congr_fun D.measurable_G fun y hy ↦ ?_
    refine lintegral_congr fun s ↦ ?_
    simp only [S.point hy, zero_mul, sub_zero, mul_one, ENNReal.ofReal_one]

/-! ### The device in which a part of the cold wall takes the place of `G` -/

/-- The same region, with the part `C1` of the cold wall as heated wall and with `G` as cold wall. -/
def coldDevice (D : Device) (C1 : Set D.Bd) (hm : MeasurableSet C1) (hsub : C1 ⊆ D.Cold)
    (hnull : D.surf (D.Cold \ C1) = 0) (hin : ∀ z ∈ D.Cold, ∀ᶠ s in 𝓝[>] (0 : ℝ), D.pos z - s • D.normal z ∈ D.Om)
    (hfin : D.surf D.Cold ≠ ⊤) (h0 : D.surf D.Cold ≠ 0) : Device where
  Om := D.Om
  isOpen_Om := D.isOpen_Om
  volume_Om := D.volume_Om
  Bd := D.Bd
  measBd := D.measBd
  surf := D.surf
  pos := D.pos
  measurable_pos := D.measurable_pos
  normal := D.normal
  measurable_normal := D.measurable_normal
  norm_normal := D.norm_normal
  inward := D.inward
  on_boundary := D.on_boundary
  G := C1
  inward_heated := fun z hz ↦ hin z (hsub hz)
  Ins := D.Ins
  Cold := D.G
  Op := D.Op
  measurable_G := hm
  measurable_Ins := D.measurable_Ins
  measurable_Cold := D.measurable_G
  measurable_Op := D.measurable_Op
  disjoint_G_Ins := (D.disjoint_Ins_Cold.symm).mono_left hsub
  disjoint_G_Cold := (D.disjoint_G_Cold.symm).mono_left hsub
  disjoint_G_Op := D.disjoint_Cold_Op.mono_left hsub
  disjoint_Ins_Cold := D.disjoint_G_Ins.symm
  disjoint_Ins_Op := D.disjoint_Ins_Op
  disjoint_Cold_Op := D.disjoint_G_Op
  covers := by
    have h1 : ∀ᵐ z ∂D.surf, z ∉ D.Cold \ C1 := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [D.covers, h1] with z hz hz1
    rcases hz with ((h | h) | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl (by_contra fun h2 ↦ hz1 ⟨h, h2⟩)))
    · exact Or.inr h
  area_ne_top := ((measure_mono hsub).trans_lt hfin.lt_top).ne
  area_ne_zero := fun h1 ↦ h0 (by
    have h2 : D.surf D.Cold ≤ D.surf (D.Cold \ C1) + D.surf C1 := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro z hz
      by_cases h3 : z ∈ C1
      · exact Or.inr h3
      · exact Or.inl ⟨hz, h3⟩
    rw [hnull, h1, add_zero] at h2
    exact le_antisymm h2 zero_le)

end HeatLimit
