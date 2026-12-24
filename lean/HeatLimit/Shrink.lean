-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs

/-! # Walls without edges as a special case, and a smaller height `h'` in place of `h` (Theorem 5.2, step 1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h : ℝ}

/-- Walls without edges: `delta` is the distance from `G`. -/
noncomputable def Walls.toEdged (W : Walls D rho h) : EdgedWalls D rho h where
  toFaces := W.toFaces
  num := 0
  edge i := i.elim0
  injective i := i.elim0
  fluid i := i.elim0
  wall i := i.elim0
  heatedFace i := i.elim0
  heatedSide i := i.elim0
  insulatedSide i := i.elim0
  separate i := i.elim0
  delta x := Metric.infDist x D.heatedPlace
  delta_lipschitz := ⟨1, Metric.lipschitz_infDist_pt _⟩
  delta_near := W.dist_eq
  delta_le y hy _ _ := Eventually.of_forall fun _ ↦ Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)
  delta_beyond i := i.elim0
  apart := W.apart
  covered := by
    filter_upwards [W.covered] with x hx hlt
    exact Or.inl (hx hlt)

theorem Walls.toEdged_totalLength (W : Walls D rho h) : W.toEdged.totalLength = 0 := by
  unfold EdgedWalls.totalLength
  exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i

/-- The same edge, used up to a smaller height. -/
def Edge.shrink (e : Edge D rho h) {hp : ℝ} (hle : hp ≤ h) : Edge D rho hp :=
  { e with
    shape := by
      rcases e.shape with h1 | h1
      · exact Or.inl ⟨h1.1, fun r ↦ le_trans (by linarith) (h1.2 r)⟩
      · exact Or.inr h1 }

theorem Edge.shrink_chart (e : Edge D rho h) {hp : ℝ} (hle : hp ≤ h) (h0 : 0 < hp) :
    (e.shrink hle).chart ⊆ e.chart := by
  intro c hc
  refine ⟨hc.1, hc.2.1, lt_of_lt_of_le hc.2.2.1 ?_, hc.2.2.2⟩
  nlinarith

theorem Edge.shrink_cut (e : Edge D rho h) {hp : ℝ} (hle : hp ≤ h) (r : ℝ) :
    (e.shrink hle).cut r = min hp (e.cut r) := by
  have h1 : (e.shrink hle).cut r
      = min hp (min (if e.startHeated then r else hp) (if e.endHeated then e.length - r else hp)) := rfl
  rw [h1, Edge.cut]
  refine eq_of_forall_lt_iff fun z ↦ ?_
  cases e.startHeated <;> cases e.endHeated <;> simp only [Bool.false_eq_true, ite_false, ite_true, lt_min_iff] <;>
    constructor <;> intro hz <;> refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
    first | exact hz.1 | exact hz.2.1 | exact hz.2.2 | exact hz.2.2.1 | exact hz.2.2.2 | linarith [hz.1]

theorem Edge.shrink_beyond (e : Edge D rho h) {hp : ℝ} (hle : hp ≤ h) (c : ℝ × ℝ × ℝ) :
    c ∈ (e.shrink hle).beyond ↔ c ∈ e.beyond ∧ e.kind.dist c.2 < hp := by
  have h1 : c ∈ (e.shrink hle).beyond ↔
      c.1 ∈ e.places ∧ c.2 ∈ e.kind.beyond ∧ e.kind.dist c.2 < (e.shrink hle).cut c.1 ∧ c.2.2 < e.top c.1 := Iff.rfl
  rw [h1, e.shrink_cut hle, lt_min_iff]
  constructor
  · rintro ⟨a1, a2, ⟨a3, a4⟩, a5⟩; exact ⟨⟨a1, a2, a4, a5⟩, a3⟩
  · rintro ⟨⟨a1, a2, a4, a5⟩, a3⟩; exact ⟨a1, a2, ⟨a3, a4⟩, a5⟩

/-- "All hypotheses hold with `h'` in place of `h`." -/
noncomputable def EdgedWalls.shrink (W : EdgedWalls D rho h) {hp : ℝ} (hle : hp ≤ h) (h0 : 0 < hp) :
    EdgedWalls D rho hp where
  kap1 := W.kap1
  kap2 := W.kap2
  len y := min (W.len y) hp
  near := W.near ∩ {x | W.delta x < hp}
  measurable_kap1 := W.measurable_kap1
  measurable_kap2 := W.measurable_kap2
  measurable_len := W.measurable_len.min measurable_const
  measurable_near := by
    obtain ⟨C, hC⟩ := W.delta_lipschitz
    exact W.measurable_near.inter (measurableSet_lt hC.continuous.measurable measurable_const)
  kap1_ge := W.kap1_ge
  kap2_ge := W.kap2_ge
  len_pos y hy := lt_min (W.len_pos y hy) h0
  len_le y _ := min_le_right _ _
  volume_pos y hy s hs := W.volume_pos y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  near_subset := inter_subset_left.trans W.near_subset
  mem_near y hy s hs := by
    have hs' : s ∈ Ioo 0 (W.len y) := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    refine ⟨W.mem_near y hy s hs', ?_⟩
    change W.delta _ < hp
    rw [W.delta_near y hy s hs']
    exact hs.2.trans_le (min_le_right _ _)
  tube F hF := by
    obtain ⟨C, hC⟩ := W.delta_lipschitz
    have hset : MeasurableSet {x : E3 | W.delta x < hp} := measurableSet_lt hC.continuous.measurable measurable_const
    rw [inter_comm, ← setLIntegral_indicator hset, W.tube _ (hF.indicator hset)]
    refine setLIntegral_congr_fun D.measurable_G fun y hy ↦ ?_
    have hI : Ioo 0 (min (W.len y) hp) = Iio hp ∩ Ioo 0 (W.len y) := by
      ext s; simp only [mem_Ioo, mem_inter_iff, mem_Iio, lt_min_iff]; tauto
    rw [hI, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hd := W.delta_near y hy s hs
    by_cases hlt : s < hp
    · rw [indicator_of_mem (show D.pos y - s • D.normal y ∈ {x | W.delta x < hp} by simpa [hd] using hlt),
        indicator_of_mem (show s ∈ Iio hp from hlt)]
    · rw [indicator_of_notMem (show D.pos y - s • D.normal y ∉ {x | W.delta x < hp} by simpa [hd] using hlt),
        indicator_of_notMem (show s ∉ Iio hp from hlt), zero_mul]
  num := W.num
  edge i := (W.edge i).shrink hle
  injective i := (W.injective i).mono ((W.edge i).shrink_chart hle h0)
  fluid i := (image_mono ((W.edge i).shrink_chart hle h0)).trans (W.fluid i)
  wall i c h1 h2 h3 := W.wall i c h1 h2 (h3.trans_le (by nlinarith))
  heatedFace i r hr x hx := W.heatedFace i r hr x ⟨by linarith [hx.1], hx.2⟩
  heatedSide i hk r hr s hs := W.heatedSide i hk r hr s ⟨by linarith [hs.1], hs.2⟩
  insulatedSide i hk r hr x hx := W.insulatedSide i hk r hr x ⟨hx.1, by linarith [hx.2]⟩
  separate i j hij := (W.separate i j hij).mono (image_mono ((W.edge i).shrink_chart hle h0))
    (image_mono ((W.edge j).shrink_chart hle h0))
  delta := W.delta
  delta_lipschitz := W.delta_lipschitz
  delta_near y hy s hs := W.delta_near y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  delta_le y hy s hs := W.delta_le y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  delta_beyond i c hc := W.delta_beyond i c (((W.edge i).shrink_beyond hle c).1 hc).1
  apart z hz := hle.trans (W.apart z hz)
  covered := by
    filter_upwards [W.covered] with x hx hlt
    rcases hx (hlt.trans_le hle) with h1 | ⟨i, c, hc, rfl⟩
    · exact Or.inl ⟨h1, hlt⟩
    · refine Or.inr ⟨i, c, ((W.edge i).shrink_beyond hle c).2 ⟨hc, ?_⟩, rfl⟩
      rwa [← W.delta_beyond i c hc]

theorem EdgedWalls.shrink_totalLength (W : EdgedWalls D rho h) {hp : ℝ} (hle : hp ≤ h) (h0 : 0 < hp) :
    (W.shrink hle h0).totalLength = W.totalLength := rfl

end HeatLimit
