-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs
public import HeatLimit.OwnSteps

/-! # Walls without edges as a special case, and a smaller height `h'` in place of `h` (Theorem 5.2, step 1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h : ℝ}

/-- Walls without edges: `num = 0`. -/
noncomputable def Walls.toEdged (W : Walls D rho h) : EdgedWalls D rho h where
  toFaces := W.toFaces
  dist_eq := W.dist_eq
  apart := W.apart
  num := 0
  edge i := i.elim0
  geom i := i.elim0
  fluid i := i.elim0
  wall i := i.elim0
  heatedFace i := i.elim0
  heatedSide i := i.elim0
  insulatedSide i := i.elim0
  start_heated i := i.elim0
  end_heated i := i.elim0
  separate i := i.elim0
  near_open h0 := absurd h0 (lt_irrefl 0)
  near_edge i := i.elim0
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

/-- Fermat's theorem on a compact interval: if `‖base t - base r‖²` has no interior critical point on `uIcc r q`,
it is bounded by its value at `q`. -/
private theorem dist_le_of_no_crit {base dirE : ℝ → E3} {r q : ℝ}
    (hder : ∀ t ∈ uIcc r q, HasDerivAt base (dirE t) t)
    (hcrit : ∀ t ∈ Ioo (min r q) (max r q), ⟪base r - base t, dirE t⟫ = 0 → base t = base r) :
    ∀ t ∈ uIcc r q, dist (base t) (base r) ≤ dist (base q) (base r) := by
  let f : ℝ → ℝ := fun t ↦ ‖base t - base r‖ ^ 2
  have hcont : ContinuousOn f (uIcc r q) := by
    intro t ht
    exact (((hder t ht).continuousAt.sub continuousAt_const).norm.pow 2).continuousWithinAt
  have hne : (uIcc r q).Nonempty := ⟨r, left_mem_uIcc⟩
  obtain ⟨tmax, htmax, hmax⟩ := isCompact_uIcc.exists_isMaxOn hne hcont
  have hbound : f tmax ≤ f q := by
    rcases eq_or_ne tmax r with rfl | hne_r
    · simp only [f, sub_self, norm_zero, sq, mul_zero]; positivity
    · rcases eq_or_ne tmax q with rfl | hne_q
      · exact le_rfl
      · have hmem_oo : tmax ∈ Ioo (min r q) (max r q) := by
          have h1 : min r q ≤ tmax ∧ tmax ≤ max r q := htmax
          refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
          · intro heq; rcases min_choice r q with hm | hm
            · rw [hm] at heq; exact hne_r heq.symm
            · rw [hm] at heq; exact hne_q heq.symm
          · intro heq; rcases max_choice r q with hm | hm
            · rw [hm] at heq; exact hne_r heq
            · rw [hm] at heq; exact hne_q heq
        have hloc : IsLocalMax f tmax := hmax.isLocalMax (Ioo_mem_nhds hmem_oo.1 hmem_oo.2 |>
          Filter.mem_of_superset <| Ioo_subset_Icc_self)
        have hfder : HasDerivAt f (2 * ⟪base tmax - base r, dirE tmax⟫) tmax := by
          have hsub : HasDerivAt (fun t ↦ base t - base r) (dirE tmax) tmax := (hder tmax htmax).sub_const _
          have hsq := hsub.inner ℝ hsub
          have heq : (fun t ↦ ⟪base t - base r, base t - base r⟫) = f := by
            funext t; exact real_inner_self_eq_norm_sq _
          rw [heq] at hsq
          convert hsq using 1
          rw [real_inner_comm (dirE tmax)]
          ring
        have hzero : 2 * ⟪base tmax - base r, dirE tmax⟫ = 0 := hloc.hasDerivAt_eq_zero hfder
        have hinner : ⟪base r - base tmax, dirE tmax⟫ = 0 := by
          rw [show base r - base tmax = -(base tmax - base r) by abel, inner_neg_left]; linarith
        have hbase := hcrit tmax hmem_oo hinner
        simp only [f, hbase, sub_self, norm_zero, sq, mul_zero]; positivity
  intro t ht
  have hsq : ‖base t - base r‖ ^ 2 ≤ ‖base q - base r‖ ^ 2 := (hmax ht).trans hbound
  rw [dist_eq_norm, dist_eq_norm]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem Edge.Alone.shrink {e : Edge D rho h} (H : e.Alone) {hp : ℝ} (hle : hp ≤ h) : (e.shrink hle).Alone where
  corners := H.corners
  curv_le := H.curv_le
  plane r hr r' hr' hd ho := H.plane r hr r' hr' (hd.trans_le (by linarith)) ho
  piece r hr r' hr' hd t ht := by
    have hd_h : dist (e.base r') (e.base r) < 4 * h := hd.trans_le (by linarith)
    have hsub : uIcc r r' ⊆ Ioo 0 e.length := convex_Ioo 0 e.length |>.ordConnected.uIcc_subset hr hr'
    have hle_d := dist_le_of_no_crit (base := e.base) (dirE := e.dirE) (r := r) (q := r')
      (fun u hu ↦ e.hasDerivAt_base u ⟨hsub hu, by simp [H.corners]⟩)
      (fun u hu ho ↦ by
        have hu_u : u ∈ uIcc r r' := Ioo_subset_Icc_self hu
        have hu_I : u ∈ Ioo 0 e.length := hsub hu_u
        have hdu : dist (e.base u) (e.base r) < 4 * h := H.piece r hr r' hr' hd_h u hu_u
        rw [dist_comm] at hdu
        have heq := H.plane u hu_I r hr hdu ho
        rw [heq])
      t ht
    exact hle_d.trans_lt hd

theorem Edge.ClosedAlone.shrink {e : Edge D rho h} (H : e.ClosedAlone) {hp : ℝ} (hle : hp ≤ h) :
    (e.shrink hle).ClosedAlone where
  arc := H.arc
  corners := H.corners
  periodic := H.periodic
  plane r r' hd ho := H.plane r r' (hd.trans_le (by linarith)) ho
  piece r r' hd := by
    have hd_h : dist (e.base r') (e.base r) < 4 * h := hd.trans_le (by linarith)
    obtain ⟨n, hn⟩ := H.piece r r' hd_h
    refine ⟨n, fun t ht ↦ ?_⟩
    have hper : Function.Periodic e.base e.length := fun u ↦ (H.periodic u).1
    have hq_base : e.base (r' + n * e.length) = e.base r' := hper.int_mul n r'
    have hle_d := dist_le_of_no_crit (base := e.base) (dirE := e.dirE) (r := r) (q := r' + n * e.length)
      (fun u _ ↦ (H.arc (u - 1) (u + 1)).hasDerivAt_base u ⟨by linarith, by linarith⟩)
      (fun u hu ho ↦ by
        have hdu : dist (e.base u) (e.base r) < 4 * h := hn u (Ioo_subset_Icc_self hu)
        rw [dist_comm] at hdu
        obtain ⟨m, hm⟩ := H.plane u r hdu ho
        have hm' : u = r + (-m : ℤ) * e.length := by push_cast; linarith
        rw [hm', hper.int_mul (-m) r])
      t ht
    rw [hq_base] at hle_d
    exact hle_d.trans_lt hd

theorem Edge.Duct.shrink {e : Edge D rho h} (H : e.Duct) {hp : ℝ} (hle : hp ≤ h) : (e.shrink hle).Duct where
  kind := H.kind
  cont := H.cont
  dirX := H.dirX
  inj := H.inj
  foot := H.foot

/-- "All hypotheses hold with `h'` in place of `h`." -/
noncomputable def EdgedWalls.shrink (W : EdgedWalls D rho h) {hp : ℝ} (hle : hp ≤ h) (h0 : 0 < hp) :
    EdgedWalls D rho hp where
  kap1 := W.kap1
  kap2 := W.kap2
  len y := min (W.len y) hp
  near := W.near ∩ {x | Metric.infDist x D.heatedPlace < hp}
  measurable_kap1 := W.measurable_kap1
  measurable_kap2 := W.measurable_kap2
  measurable_len := W.measurable_len.min measurable_const
  measurable_near := W.measurable_near.inter
    (measurableSet_lt (Metric.continuous_infDist_pt _).measurable measurable_const)
  kap1_ge := W.kap1_ge
  kap2_ge := W.kap2_ge
  len_pos y hy := lt_min (W.len_pos y hy) h0
  len_le y _ := min_le_right _ _
  volume_pos y hy s hs := W.volume_pos y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  near_subset := inter_subset_left.trans W.near_subset
  mem_near y hy s hs := by
    have hs' : s ∈ Ioo 0 (W.len y) := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    refine ⟨W.mem_near y hy s hs', ?_⟩
    change Metric.infDist _ _ < hp
    rw [W.dist_eq y hy s hs']
    exact hs.2.trans_le (min_le_right _ _)
  tube F hF := by
    have hset : MeasurableSet {x : E3 | Metric.infDist x D.heatedPlace < hp} :=
      measurableSet_lt (Metric.continuous_infDist_pt _).measurable measurable_const
    rw [inter_comm, ← setLIntegral_indicator hset, W.tube _ (hF.indicator hset)]
    refine setLIntegral_congr_fun D.measurable_G fun y hy ↦ ?_
    have hI : Ioo 0 (min (W.len y) hp) = Iio hp ∩ Ioo 0 (W.len y) := by
      ext s; simp only [mem_Ioo, mem_inter_iff, mem_Iio, lt_min_iff]; tauto
    rw [hI, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hd := W.dist_eq y hy s hs
    by_cases hlt : s < hp
    · rw [indicator_of_mem (show D.pos y - s • D.normal y ∈ {x | Metric.infDist x D.heatedPlace < hp} by simpa [hd] using hlt),
        indicator_of_mem (show s ∈ Iio hp from hlt)]
    · rw [indicator_of_notMem (show D.pos y - s • D.normal y ∉ {x | Metric.infDist x D.heatedPlace < hp} by simpa [hd] using hlt),
        indicator_of_notMem (show s ∉ Iio hp from hlt), zero_mul]
  dist_eq y hy s hs := W.dist_eq y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  apart z hz := hle.trans (W.apart z hz)
  num := W.num
  edge i := (W.edge i).shrink hle
  geom i := by
    rcases W.geom i with hA | ⟨hC, hs, he⟩ | ⟨hD, hs, he⟩
    · exact Or.inl (hA.shrink hle)
    · exact Or.inr (Or.inl ⟨hC.shrink hle, hs, he⟩)
    · exact Or.inr (Or.inr ⟨hD.shrink hle, hs, he⟩)
  fluid i := (image_mono ((W.edge i).shrink_chart hle h0)).trans (W.fluid i)
  wall i c h1 h2 h3 := W.wall i c h1 h2 (h3.trans_le (by nlinarith))
  heatedFace i r hr x hx := W.heatedFace i r hr x ⟨by linarith [hx.1], hx.2⟩
  heatedSide i hk r hr s hs := W.heatedSide i hk r hr s ⟨by linarith [hs.1], hs.2⟩
  insulatedSide i hk r hr x hx := W.insulatedSide i hk r hr x ⟨hx.1, by linarith [hx.2]⟩
  start_heated i hst c hc := W.start_heated i hst c ((W.edge i).shrink_chart hle h0 hc)
  end_heated i hen c hc := W.end_heated i hen c ((W.edge i).shrink_chart hle h0 hc)
  separate i j hij r hr r' hr' := (by linarith : 4 * hp ≤ 4 * h).trans (W.separate i j hij r hr r' hr')
  near_open hnum := (W.near_open hnum).inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  near_edge i r hr x hx hd := by
    have hd' : dist x ((W.edge i).base r) < 2 * hp := hd
    obtain ⟨c', hc', hpt, hsq, hmin⟩ := W.near_edge i r hr x hx.1 (hd'.trans_le (by linarith))
    refine ⟨c', ⟨hc'.1, hc'.2.1, hsq.trans_lt (by nlinarith [dist_nonneg (x := x) (y := (W.edge i).base r), hd']), hc'.2.2.2⟩,
      hpt, hsq, ?_⟩
    have hcut : ((W.edge i).shrink hle).cut c'.1 ≤ (W.edge i).cut c'.1 := by
      rw [(W.edge i).shrink_cut hle]; exact min_le_right _ _
    exact (min_le_min_left _ hcut).trans hmin
  covered := by
    filter_upwards [W.covered] with x hx hlt
    rcases hx (hlt.trans_le hle) with h1 | ⟨i, c, hc, hpt, hbey, hsq, hcut⟩
    · exact Or.inl ⟨h1, hlt⟩
    · refine Or.inr ⟨i, c, ⟨hc.1, hc.2.1, hsq.trans_lt (by nlinarith [Metric.infDist_nonneg (x := x) (s := D.heatedPlace)]),
        hc.2.2.2⟩, hpt, hbey, hsq, ?_⟩
      rw [(W.edge i).shrink_cut hle]
      rcases hcut with hcut | hcut
      · rcases le_or_gt hp ((W.edge i).cut c.1) with hle' | hgt'
        · exact Or.inr (min_eq_left hle')
        · exact Or.inl (by rw [min_eq_right hgt'.le]; exact hcut)
      · exact Or.inr (by rw [hcut, min_eq_left hle])

theorem EdgedWalls.shrink_totalLength (W : EdgedWalls D rho h) {hp : ℝ} (hle : hp ≤ h) (h0 : 0 < hp) :
    (W.shrink hle h0).totalLength = W.totalLength := rfl

end HeatLimit
