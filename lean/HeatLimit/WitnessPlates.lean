-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Witness
import all HeatLimit.Witness

/-! # The hypotheses of Proposition 6.6 hold together -/

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! The device `devWalls` is private to `HeatLimit.Witness`, so everything about it stands before the public section. -/

lemma mem_sq_pair {y : Fin 2 → ℝ} : y ∈ sq ↔ (y 0, y 1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  simp only [sq, mem_ofPred_eq, Fin.forall_fin_two, mem_prod]

/-- The places of the bottom and of the top. -/
lemma place_face (b : Bool) : bpos '' {z | z.1 = (2, b) ∧ z.2 ∈ sq}
    = {x : E3 | (x 0, x 1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ x 2 = side b} := by
  ext x
  constructor
  · rintro ⟨⟨k, y⟩, ⟨h1, h2⟩, rfl⟩
    obtain rfl : k = (2, b) := h1
    refine ⟨?_, plc_same _ _ _⟩
    show (plc 2 (side b) y 0, plc 2 (side b) y 1) ∈ _
    rw [plc_two_0, plc_two_1]
    exact mem_sq_pair.1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨((2, b), ![x 0, x 1]), ⟨rfl, mem_sq_iff.2 (mem_prod.1 h1)⟩, ?_⟩
    show plc 2 (side b) ![x 0, x 1] = x
    rw [← h2, plc_two_surj]

/-- The area on the bottom and on the top is the area in the plane. -/
lemma area_face (b : Bool) : (bsurf.restrict {z | z.1 = (2, b) ∧ z.2 ∈ sq}).map (fun z ↦ (bpos z 0, bpos z 1))
    = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have h1 : ∀ i : Fin 3, Measurable fun z : Bdry ↦ bpos z i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable.comp measurable_bpos
  have h2 := (volume_preserving_finTwoArrow ℝ).restrict_preimage
    ((measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).prod (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
  have h3 : MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = sq := by
    ext y; exact mem_sq_pair.symm
  have h4 : (fun z : Bdry ↦ (bpos z 0, bpos z 1)) ∘ Prod.mk (2, b) = MeasurableEquiv.finTwoArrow := by
    ext1 y; exact Prod.ext (plc_two_0 (side b) y) (plc_two_1 (side b) y)
  rw [h3] at h2
  rw [restrict_bsurf (2, b) subset_rfl isOpen_sq.measurableSet,
    Measure.map_map ((h1 0).prodMk (h1 1)) (measurableEmbedding_prodMk_left _).measurable, h4, h2.map_eq]

lemma cold_devWalls : devWalls.Cold = {z : Bdry | z.1 = (2, true) ∧ z.2 ∈ sq} := by
  ext z; simp

/-- The unit cube with a warm bottom, a cold top and insulated sides is a gap between two plates. -/
theorem plateGap_devWalls : Nonempty (PlateGap devWalls 1) := by
  refine ⟨{
    base := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    measurable_base := measurableSet_Ioo.prod measurableSet_Ioo
    height_pos := one_pos
    region := ?_
    no_openings := rfl
    hot_place := (place_face false).trans (by simp [side])
    cold_place := ?_
    hot_normal := ?_
    cold_normal := ?_
    side_normal := ?_
    hot_area := area_face false
    cold_area := ?_ }⟩
  · ext x
    simp [cube, Fin.forall_fin_succ, and_assoc]
  · rw [cold_devWalls]
    exact (place_face true).trans (by simp [side])
  · rintro ⟨k, y⟩ ⟨h1, -⟩
    obtain rfl : k = bottom := h1
    show bnormal (bottom, y) = _
    simp [bnormal, sgn]
  · rintro ⟨k, y⟩ hz
    rw [cold_devWalls] at hz
    obtain rfl : k = (2, true) := hz.1
    show bnormal ((2, true), y) = _
    simp [bnormal, sgn]
  · rintro ⟨⟨i, b⟩, y⟩ ⟨h1, h2, h3⟩
    have h4 : i ≠ 2 := by
      rintro rfl
      cases b
      · exact h2 ⟨rfl, h1⟩
      · exact h3 rfl
    show bnormal ((i, b), y) 2 = 0
    simp [bnormal, h4.symm]
  · rw [cold_devWalls]
    exact area_face true

end HeatLimit

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- The hypotheses of Proposition 6.6 hold together, with a heat and a power that are positive. -/
theorem witness_plates : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (PlateGap D 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P :=
  ⟨devWalls, fun _ ↦ flow, fun _ ↦ temp 1, heatRate devWalls 1 (fun _ ↦ temp 1) 0,
    powerRate devWalls 1 (fun _ ↦ flow) 0,
    plateGap_devWalls, isHeatFlow_dev (Or.inr ⟨rfl, rfl, rfl⟩), isMean_const _, isMean_const _, heatRate_walls 0,
    powerRate_flow_pos _ rfl 0⟩

end HeatLimit
