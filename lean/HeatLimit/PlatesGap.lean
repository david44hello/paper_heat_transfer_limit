-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
public import HeatLimit.PlatesGapAux
public import HeatLimit.PlatesGapHalf

/-! # Proposition 6.6: two plates -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {H : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P : ℝ}

/-! ### The two plates -/

private theorem PlateGap.hot_mem (S : PlateGap D H) {y : D.Bd} (hy : y ∈ D.G) :
    (D.pos y 0, D.pos y 1) ∈ S.base ∧ D.pos y 2 = 0 := by
  have h1 : D.pos y ∈ D.heatedPlace := mem_image_of_mem D.pos hy
  rw [S.hot_place] at h1
  exact h1

private theorem PlateGap.cold_mem (S : PlateGap D H) {y : D.Bd} (hy : y ∈ D.Cold) :
    (D.pos y 0, D.pos y 1) ∈ S.base ∧ D.pos y 2 = H := by
  have h1 : D.pos y ∈ D.pos '' D.Cold := mem_image_of_mem D.pos hy
  rw [S.cold_place] at h1
  exact h1

private theorem PlateGap.mem_Om (S : PlateGap D H) {x : E3} :
    x ∈ D.Om ↔ (x 0, x 1) ∈ S.base ∧ 0 < x 2 ∧ x 2 < H := by
  rw [S.region]; exact Iff.rfl

private theorem mem_lower {base : Set (ℝ × ℝ)} {b : ℝ} {x : E3} :
    x ∈ slab base 0 1 b ↔ (x 0, x 1) ∈ base ∧ 0 < x 2 ∧ x 2 < b := by
  have h1 : x ∈ slab base 0 1 b ↔ (x 0, x 1) ∈ base ∧ 0 < 1 * (x 2 - 0) ∧ 1 * (x 2 - 0) < b := Iff.rfl
  rw [h1, one_mul, sub_zero]

private theorem mem_upper {base : Set (ℝ × ℝ)} {b : ℝ} {x : E3} :
    x ∈ slab base H (-1) b ↔ (x 0, x 1) ∈ base ∧ H - b < x 2 ∧ x 2 < H := by
  have h1 : x ∈ slab base H (-1) b ↔ (x 0, x 1) ∈ base ∧ 0 < -1 * (x 2 - H) ∧ -1 * (x 2 - H) < b := Iff.rfl
  rw [h1]
  constructor
  · rintro ⟨h2, h3, h4⟩; exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h2, h3, h4⟩; exact ⟨h2, by linarith, by linarith⟩

/-- The hot plate, with its normals up to the height `b`. -/
private theorem PlateGap.hotPlate (S : PlateGap D H) {b : ℝ} (hb : 0 < b) (hbH : b ≤ H) :
    IsPlate D S.base 0 1 b where
  measurable_base := S.measurable_base
  side := Or.inl rfl
  height_pos := hb
  slab_subset := fun x hx ↦ by
    have h1 := mem_lower.1 hx
    exact S.mem_Om.2 ⟨h1.1, h1.2.1, h1.2.2.trans_le hbH⟩
  place := fun y hy ↦ S.hot_mem hy
  norm_eq := fun y hy ↦ by rw [S.hot_normal y hy, one_smul]
  area_eq := S.hot_area

/-- The hot plate satisfies (H4) and (H5) with `h = H`. -/
theorem PlateGap.walls (S : PlateGap D H) : Nonempty (Walls D 0 H) := by
  have hpl := S.hotPlate S.height_pos le_rfl
  have hinf : ∀ x : E3, 0 ≤ x 2 → (x 0, x 1) ∈ S.base → Metric.infDist x D.heatedPlace = x 2 := by
    intro x h0 hx
    have hfoot : gapPt (x 0, x 1) 0 ∈ D.heatedPlace := by
      rw [S.hot_place]; exact ⟨hx, rfl⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem hfoot).trans (le_of_eq ?_)
      have h1 : x - gapPt (x 0, x 1) 0 = EuclideanSpace.single 2 (x 2) := by
        ext i
        fin_cases i <;> simp [gapPt]
      rw [dist_eq_norm, h1, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg h0]
    · refine (Metric.le_infDist ⟨_, hfoot⟩).2 fun y hy ↦ ?_
      rw [S.hot_place] at hy
      have h1 := coord_sub_le x y 2
      rw [hy.2, sub_zero] at h1
      exact (le_abs_self _).trans h1
  have hlow : ∀ x : E3, x 2 = H → H ≤ Metric.infDist x D.heatedPlace := by
    intro x hx
    have hne : D.heatedPlace.Nonempty := by
      by_contra h1
      have h2 : D.G = ∅ := image_eq_empty.1 (not_nonempty_iff_eq_empty.1 h1)
      exact D.area_ne_zero (by rw [h2, measure_empty])
    refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
    rw [S.hot_place] at hy
    have h1 := coord_sub_le x y 2
    rw [hy.2, sub_zero, hx] at h1
    exact (le_abs_self _).trans h1
  refine ⟨{ hpl.faces with dist_eq := ?_, apart := ?_, covered := ?_ }⟩
  · intro y hy s hs
    have h1 := (hpl.faces.mem_near y hy s hs)
    have h2 := mem_lower.1 h1
    rw [hinf _ h2.2.1.le h2.1]
    have h3 := hpl.gapHgt_point hy s
    rwa [gapHgt, one_mul, sub_zero] at h3
  · intro z hz
    rcases hz with hz | hz
    · exact hlow _ (S.cold_mem hz).2
    · rw [S.no_openings] at hz; exact absurd hz (notMem_empty z)
  · filter_upwards [ae_restrict_mem D.isOpen_Om.measurableSet] with x hx _
    exact mem_lower.2 (S.mem_Om.1 hx)

/-! ### Proposition 6.6 -/

private theorem PlateGap.surf_G (S : PlateGap D H) : D.surf D.G = volume S.base := by
  have hm : Measurable fun z : D.Bd ↦ (D.pos z 0, D.pos z 1) := measurable_plane.comp D.measurable_pos
  have h1 := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) S.hot_area
  simpa [Measure.map_apply hm MeasurableSet.univ] using h1

private theorem PlateGap.surf_Cold (S : PlateGap D H) : D.surf D.Cold = volume S.base := by
  have hm : Measurable fun z : D.Bd ↦ (D.pos z 0, D.pos z 1) := measurable_plane.comp D.measurable_pos
  have h1 := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) S.cold_area
  simpa [Measure.map_apply hm MeasurableSet.univ] using h1

private theorem PlateGap.inward_cold (S : PlateGap D H) :
    ∀ z ∈ D.Cold, ∀ᶠ s in 𝓝[>] (0 : ℝ), D.pos z - s • D.normal z ∈ D.Om := by
  intro z hz
  have h1 := S.cold_mem hz
  have hn : D.normal z = -((-1 : ℝ) • EuclideanSpace.single 2 1) := by rw [S.cold_normal z hz, neg_one_smul, neg_neg]
  filter_upwards [Ioo_mem_nhdsGT S.height_pos] with s hs
  rw [plate_point h1.2 hn]
  exact S.mem_Om.2 ⟨h1.1, by rw [gapPt_two]; linarith [hs.2], by rw [gapPt_two]; linarith [hs.1]⟩

/-- The device for the upper half of the gap: heated wall is the part `C1` of the cold plate. -/
private def PlateGap.flip (S : PlateGap D H) {C1 : Set D.Bd} (hm : MeasurableSet C1) (hsub : C1 ⊆ D.Cold)
    (hnull : D.surf (D.Cold \ C1) = 0) : Device :=
  coldDevice D C1 hm hsub hnull S.inward_cold (by rw [S.surf_Cold, ← S.surf_G]; exact D.area_ne_top)
    (by rw [S.surf_Cold, ← S.surf_G]; exact D.area_ne_zero)

private theorem ae_eq_part {C1 : Set D.Bd} (hsub : C1 ⊆ D.Cold) (hnull : D.surf (D.Cold \ C1) = 0) :
    C1 =ᵐ[D.surf] D.Cold :=
  hsub.eventuallyLE.antisymm (ae_le_set.2 hnull)

private theorem PlateGap.flip_area (S : PlateGap D H) {C1 : Set D.Bd} (hm : MeasurableSet C1) (hsub : C1 ⊆ D.Cold)
    (hnull : D.surf (D.Cold \ C1) = 0) : (S.flip hm hsub hnull).area = D.area := by
  have h1 : (S.flip hm hsub hnull).area = (D.surf C1).toReal := rfl
  rw [h1, Device.area, measure_congr (ae_eq_part hsub hnull), S.surf_Cold, S.surf_G]

/-- The cold plate, with its normals down to the depth `b`. -/
private theorem PlateGap.coldPlate (S : PlateGap D H) {C1 : Set D.Bd} (hm : MeasurableSet C1) (hsub : C1 ⊆ D.Cold)
    (hnull : D.surf (D.Cold \ C1) = 0) {b : ℝ} (hb : 0 < b) (hbH : b ≤ H) :
    IsPlate (S.flip hm hsub hnull) S.base H (-1) b where
  measurable_base := S.measurable_base
  side := Or.inr rfl
  height_pos := hb
  slab_subset := fun x hx ↦ by
    have h1 := mem_upper.1 hx
    exact S.mem_Om.2 ⟨h1.1, by linarith [h1.2.1], h1.2.2⟩
  place := fun y hy ↦ S.cold_mem (hsub hy)
  norm_eq := fun y hy ↦ by
    rw [neg_one_smul, neg_neg]
    exact S.cold_normal y (hsub hy)
  area_eq := by
    have h1 : D.surf.restrict C1 = D.surf.restrict D.Cold := Measure.restrict_congr_set (ae_eq_part hsub hnull)
    have h2 : (D.surf.restrict C1).map (fun z ↦ (D.pos z 0, D.pos z 1)) = volume.restrict S.base := by
      rw [h1]; exact S.cold_area
    exact h2

private theorem PlateGap.flip_flow (S : PlateGap D H) {C1 : Set D.Bd} (hm : MeasurableSet C1) (hsub : C1 ⊆ D.Cold)
    (hnull : D.surf (D.Cold \ C1) = 0) (hu : IsFlow D u) : IsFlow (S.flip hm hsub hnull) u := by
  have hwalls : ∀ z : D.Bd, z ∈ (S.flip hm hsub hnull).walls → z ∈ D.walls := by
    rintro z ((h | h) | h)
    · exact Or.inr (hsub h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  refine ⟨hu.flow_smooth, fun t ht ↦ (hu.flow_cont t ht).mono ?_, hu.flow_div, fun t ht z hz ↦
    hu.flow_wall t ht z (hwalls z hz)⟩
  exact union_subset_union le_rfl (image_mono fun z hz ↦ hwalls z hz)

/-- The weight: it falls from 1 to 1/2 above the hot plate and from 1/2 to 0 below the cold plate. -/
noncomputable def gapWeight (k H : ℝ) (x : E3) : ℝ :=
  1 / 2 + (trial k 0 (H / 2) (gapHgt 0 1) x - trial k 0 (H / 2) (gapHgt H (-1)) x) / 2

private theorem gapWeight_isWeight {k : ℝ} (hk : 0 < k) (hH : 0 < H) : IsWeight (gapWeight k H) := by
  obtain ⟨⟨C1, h1⟩, B1, b1⟩ := trial_isWeight (delta := gapHgt 0 1) hk (le_refl 0) (half_pos hH)
    ⟨1, gapHgt_lipschitz (Or.inl rfl)⟩
  obtain ⟨⟨C2, h2⟩, B2, b2⟩ := trial_isWeight (delta := gapHgt H (-1)) hk (le_refl 0) (half_pos hH)
    ⟨1, gapHgt_lipschitz (Or.inr rfl)⟩
  refine ⟨⟨C1 + C2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩, 1 / 2 + (B1 + B2) / 2, fun x ↦ ?_⟩
  · have e1 := h1.dist_le_mul x y
    have e2 := h2.dist_le_mul x y
    have e3 : 0 ≤ ((C1 : ℝ) + C2) * dist x y := by positivity
    rw [Real.dist_eq, abs_le] at e1 e2
    rw [Real.dist_eq, NNReal.coe_add, abs_le]
    unfold gapWeight
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · have e1 := abs_le.1 (b1 x)
    have e2 := abs_le.1 (b2 x)
    rw [abs_le]
    unfold gapWeight
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

private theorem gapWeight_lower {k : ℝ} (hk : 0 < k) (hH : 0 < H) {x : E3} (hx : x 2 ≤ H / 2) :
    gapWeight k H x = 1 / 2 + 1 / 2 * trial k 0 (H / 2) (gapHgt 0 1) x := by
  have h1 : trial k 0 (H / 2) (gapHgt H (-1)) x = 0 :=
    trial_of_le hk le_rfl (half_pos hH) (by unfold gapHgt; linarith)
  rw [gapWeight, h1]; ring

private theorem gapWeight_upper {k : ℝ} (hk : 0 < k) (hH : 0 < H) {x : E3} (hx : H / 2 ≤ x 2) :
    gapWeight k H x = 1 / 2 + -1 / 2 * trial k 0 (H / 2) (gapHgt H (-1)) x := by
  have h1 : trial k 0 (H / 2) (gapHgt 0 1) x = 0 :=
    trial_of_le hk le_rfl (half_pos hH) (by unfold gapHgt; linarith)
  rw [gapWeight, h1]; ring

private theorem gapWeight_hot {k : ℝ} (hk : 0 < k) (hH : 0 < H) {x : E3} (hx : x 2 = 0) : gapWeight k H x = 1 := by
  have h0 : gapHgt 0 1 x = 0 := by rw [gapHgt, hx]; norm_num
  rw [gapWeight_lower hk hH (by rw [hx]; positivity),
    trial_of_mem hk le_rfl (half_pos hH) h0.ge (h0.le.trans (half_pos hH).le), h0, Gam_flat]
  norm_num

private theorem gapWeight_cold {k : ℝ} (hk : 0 < k) (hH : 0 < H) {x : E3} (hx : x 2 = H) : gapWeight k H x = 0 := by
  have h0 : gapHgt H (-1) x = 0 := by rw [gapHgt, hx]; norm_num
  rw [gapWeight_upper hk hH (by rw [hx]; linarith),
    trial_of_mem hk le_rfl (half_pos hH) h0.ge (h0.le.trans (half_pos hH).le), h0, Gam_flat]
  norm_num

/-- The two halves fill the gap up to volume zero. -/
private theorem PlateGap.ae_halves (S : PlateGap D H) :
    D.Om =ᵐ[volume] (slab S.base 0 1 (H / 2) ∪ slab S.base H (-1) (H / 2) : Set E3) := by
  have hH := S.height_pos
  have h1 : ∀ᵐ x : E3, x ∉ {x : E3 | x 2 = H / 2} := measure_eq_zero_iff_ae_notMem.1 (volume_plane (H / 2))
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [h1] with x hx
  rw [mem_union, S.mem_Om, mem_lower, mem_upper]
  constructor
  · rintro ⟨h2, h3, h4⟩
    rcases lt_or_gt_of_ne (show x 2 ≠ H / 2 from hx) with h5 | h5
    · exact Or.inl ⟨h2, h3, h5⟩
    · exact Or.inr ⟨h2, by linarith, h4⟩
  · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
    · exact ⟨h2, h3, by linarith⟩
    · exact ⟨h2, by linarith, h4⟩

private theorem PlateGap.integral_halves (S : PlateGap D H) {f : E3 → ℝ} (hf : IntegrableOn f D.Om) :
    ∫ x in D.Om, f x = (∫ x in slab S.base 0 1 (H / 2), f x) + ∫ x in slab S.base H (-1) (H / 2), f x := by
  have hH := S.height_pos
  have hlow := (S.hotPlate (half_pos hH) (by linarith)).slab_subset
  have hup : slab S.base H (-1) (H / 2) ⊆ D.Om := fun x hx ↦ by
    have h1 := mem_upper.1 hx
    exact S.mem_Om.2 ⟨h1.1, by linarith [h1.2.1], h1.2.2⟩
  have hdisj : Disjoint (slab S.base 0 1 (H / 2)) (slab S.base H (-1) (H / 2)) := by
    refine disjoint_left.2 fun x h1 h2 ↦ ?_
    linarith [(mem_lower.1 h1).2.2, (mem_upper.1 h2).2.1]
  rw [setIntegral_congr_set S.ae_halves, setIntegral_union hdisj (measurableSet_slab S.measurable_base)
    (hf.mono_set hlow) (hf.mono_set hup)]

/-- The elementary inequality for the two halves. -/
private theorem gap_arith {qq oo a1 a2 s1 s2 g1 g2 i1 i2 st GG k tt : ℝ} (halpha : 0 < alpha) (hmu : 0 < mu)
    (hk : 0 < k) (htt : 0 < tt) (hoo : 0 ≤ oo) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hbal : qq + 1 / 2 * oo + alpha * (a1 + a2) = alpha * (g1 + g2) - 2 * (i1 + i2) + st)
    (hg1 : g1 ≤ GG / (4 * tt ^ 2)) (hg2 : g2 ≤ GG / (4 * tt ^ 2))
    (hi1 : -i1 ≤ 1 / (4 * k * tt) * √a1 * √s1) (hi2 : -i2 ≤ 1 / (4 * k * tt) * √a2 * √s2) :
    qq ≤ alpha * GG / (2 * tt ^ 2) + 1 / (48 * mu * alpha * k ^ 2 * tt ^ 2) * (3 * mu * (s1 + s2)) + st := by
  have key : ∀ aa ss : ℝ, 0 ≤ aa → 0 ≤ ss →
      2 * (1 / (4 * k * tt) * √aa * √ss) ≤ alpha * aa + ss / (16 * alpha * k ^ 2 * tt ^ 2) := by
    intro aa ss haa hss
    have e1 := Real.sq_sqrt haa
    have e2 := Real.sq_sqrt hss
    set xx := √aa
    set yy := √ss
    rw [← e1, ← e2]
    have h1 : 0 ≤ alpha * (xx - yy / (4 * alpha * k * tt)) ^ 2 := by positivity
    have h2 : alpha * (xx - yy / (4 * alpha * k * tt)) ^ 2
        = alpha * xx ^ 2 + yy ^ 2 / (16 * alpha * k ^ 2 * tt ^ 2) - 2 * (1 / (4 * k * tt) * xx * yy) := by
      field_simp
      ring
    linarith
  have k1 := key a1 s1 ha1 hs1
  have k2 := key a2 s2 ha2 hs2
  have e3 : 1 / (48 * mu * alpha * k ^ 2 * tt ^ 2) * (3 * mu * (s1 + s2))
      = s1 / (16 * alpha * k ^ 2 * tt ^ 2) + s2 / (16 * alpha * k ^ 2 * tt ^ 2) := by
    field_simp
    ring
  have e4 : alpha * GG / (2 * tt ^ 2) = alpha * (GG / (4 * tt ^ 2) + GG / (4 * tt ^ 2)) := by
    field_simp
    ring
  have e5 : alpha * (g1 + g2) ≤ alpha * (GG / (4 * tt ^ 2) + GG / (4 * tt ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add hg1 hg2) halpha.le
  rw [e3, e4]
  linarith

/-- The inequality at one moment, with both plates. -/
private theorem PlateGap.instant (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t
      ≤ alpha * (D.area * (k * (tanh (k * (H / 2)) - tanh (k * (H / 2)) ^ 3 / 3))) / (2 * tanh (k * (H / 2)) ^ 2)
        + 1 / (48 * mu * alpha * k ^ 2 * tanh (k * (H / 2)) ^ 2) * powerRate D mu u t
        + storage D T (gapWeight k H) t := by
  have hH := S.height_pos
  have hH2 : 0 < H / 2 := half_pos hH
  have hle2 : H / 2 ≤ H := by linarith
  have hw := gapWeight_isWeight (H := H) hk hH
  obtain ⟨In, hW⟩ := id hF
  have hbal := balance hF hw 0 (fun z hz ↦ gapWeight_hot hk hH (S.hot_mem hz).2)
    (fun z hz ↦ gapWeight_cold hk hH (S.cold_mem hz).2)
    (fun z hz ↦ by rw [S.no_openings] at hz; exact absurd hz (notMem_empty z)) ht
  have hO := carriedOutSq_nonneg hF ht
  obtain ⟨j1, j2, j3⟩ := integrable_terms hF hw ht
  have j4 : IntegrableOn (fun x ↦ 2 / 3 * strainSq (u t) x) D.Om := (hW.regular.strain_sq t ht).const_mul _
  have hTsm := hW.temp_smooth t ht
  -- the lower half
  have hpl := S.hotPlate hH2 hle2
  have hlowmem : ∀ x ∈ slab S.base 0 1 (H / 2), x 2 < H / 2 := fun x hx ↦ (mem_lower.1 hx).2.2
  have low := hpl.faces.half_estimate (k := k) (ww := gapWeight k H) (delta := gapHgt 0 1) hW.toIsFlow (Or.inl rfl) hk hH2
    hTsm
    (fun y hy ↦ by
      refine hpl.faces.continuousOn_normal hTsm.continuousOn hy ?_
      have h1 : ContinuousWithinAt (T t) (D.Om ∪ D.heatedPlace) (D.pos y) :=
        hW.temp_cont t ht _ (Or.inr (mem_image_of_mem D.pos hy))
      refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Continuous fun s : ℝ ↦ D.pos y - s • D.normal y := by fun_prop
        have h3 := h2.tendsto 0
        rw [zero_smul, sub_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [D.inward_heated y hy] with s hs using Or.inl hs)
    (fun y hy ↦ by rw [hW.heated t ht y hy, unitTemp, indicator_of_mem hy]; norm_num)
    ⟨1, gapHgt_lipschitz (Or.inl rfl)⟩ (fun y hy s _ ↦ hpl.gapHgt_point hy s)
    (fun y hy s _ ↦ Eventually.of_forall fun x ↦ gapHgt_le_dist (Or.inl rfl) (S.hot_mem hy).2)
    (fun x hx ↦ gapWeight_lower hk hH (hlowmem x hx).le)
    (fun x hx ↦ by
      have h1 : gapWeight k H =ᶠ[𝓝 x] fun y ↦ 1 / 2 + 1 / 2 * trial k 0 (H / 2) (gapHgt 0 1) y := by
        filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually_lt
          continuousAt_const (hlowmem x hx)] with y hy
        exact gapWeight_lower hk hH (le_of_lt hy)
      rw [h1.gradient_eq, gradient_affine])
    ht (j1.mono_set hpl.slab_subset) (j2.mono_set hpl.slab_subset) (j3.mono_set hpl.slab_subset)
    (j4.mono_set hpl.slab_subset)
  -- the upper half
  set good : Set D.Bd := {z | z ∈ D.G ∪ D.Cold ∪ D.Op →
    Tendsto (fun s : ℝ ↦ T t (D.pos z - s • D.normal z)) (𝓝[>] 0) (𝓝 (T t (D.pos z)))} with hgood
  have hbad : D.surf goodᶜ = 0 := mem_ae_iff.1 (hW.regular.trace t ht)
  set C1 : Set D.Bd := D.Cold \ toMeasurable D.surf goodᶜ with hC1
  have hm : MeasurableSet C1 := D.measurable_Cold.diff (measurableSet_toMeasurable _ _)
  have hsub : C1 ⊆ D.Cold := sdiff_subset
  have hnull : D.surf (D.Cold \ C1) = 0 := by
    refine measure_mono_null (t := toMeasurable D.surf goodᶜ) ?_ (by rw [measure_toMeasurable, hbad])
    intro z hz
    by_contra h1
    exact hz.2 ⟨hz.1, h1⟩
  have hgoodC : ∀ z ∈ C1, Tendsto (fun s : ℝ ↦ T t (D.pos z - s • D.normal z)) (𝓝[>] 0) (𝓝 (T t (D.pos z))) := by
    intro z hz
    have h1 : z ∈ good := by
      by_contra h2
      exact hz.2 (subset_toMeasurable _ _ h2)
    exact h1 (Or.inl (Or.inr hz.1))
  have hzero : ∀ z ∈ D.Cold, T t (D.pos z) = 0 := by
    intro z hz
    have h1 : z ∉ D.G := fun h2 ↦ disjoint_left.1 D.disjoint_G_Cold h2 hz
    rw [hW.cold t ht z hz, unitTemp, indicator_of_notMem h1]
  have hcl := S.coldPlate hm hsub hnull hH2 hle2
  have hupmem : ∀ x ∈ slab S.base H (-1) (H / 2), H / 2 < x 2 := fun x hx ↦ by linarith [(mem_upper.1 hx).2.1]
  have up := hcl.faces.half_estimate (k := k) (ww := gapWeight k H) (delta := gapHgt H (-1)) (temp := T t)
    (S.flip_flow hm hsub hnull hW.toIsFlow) (Or.inr rfl) hk hH2 hTsm
    (fun y hy ↦ hcl.faces.continuousOn_normal hTsm.continuousOn hy (hgoodC y hy))
    (fun y hy ↦ (hzero y (hsub hy)).trans (by norm_num))
    ⟨1, gapHgt_lipschitz (Or.inr rfl)⟩ (fun y hy s _ ↦ hcl.gapHgt_point hy s)
    (fun y hy s _ ↦ Eventually.of_forall fun x ↦ gapHgt_le_dist (Or.inr rfl) (S.cold_mem (hsub hy)).2)
    (fun x hx ↦ gapWeight_upper hk hH (hupmem x hx).le)
    (fun x hx ↦ by
      have h1 : gapWeight k H =ᶠ[𝓝 x] fun y ↦ 1 / 2 + -1 / 2 * trial k 0 (H / 2) (gapHgt H (-1)) y := by
        filter_upwards [continuousAt_const.eventually_lt
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt (hupmem x hx)] with y hy
        exact gapWeight_upper hk hH (le_of_lt hy)
      rw [h1.gradient_eq, gradient_affine])
    ht (j1.mono_set hcl.slab_subset) (j2.mono_set hcl.slab_subset) (j3.mono_set hcl.slab_subset)
    (j4.mono_set hcl.slab_subset)
  rw [S.flip_area hm hsub hnull] at up
  have hnear1 : hpl.faces.near = slab S.base 0 1 (H / 2) := rfl
  have hnear2 : hcl.faces.near = slab S.base H (-1) (H / 2) := rfl
  rw [hnear1] at low
  rw [hnear2] at up
  have htt : 0 < tanh (k * (H / 2)) := tanh_pos' (by positivity)
  have hpow : powerRate D mu u t = 3 * mu * ((∫ x in slab S.base 0 1 (H / 2), 2 / 3 * strainSq (u t) x)
      + ∫ x in slab S.base H (-1) (H / 2), 2 / 3 * strainSq (u t) x) := by
    rw [← S.integral_halves j4, integral_const_mul, powerRate]
    ring
  rw [S.integral_halves j1, S.integral_halves j2, S.integral_halves j3] at hbal
  rw [hpow]
  exact gap_arith halpha hmu hk htt hO (integral_nonneg fun x ↦ by positivity) (integral_nonneg fun x ↦ by positivity)
    (integral_nonneg fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg _ _))
    (integral_nonneg fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg _ _))
    (by simpa using hbal) low.1 up.1 low.2 up.2

/-- Proposition 6.6 with any number `P` that is not smaller than the power `P1`. -/
theorem proposition_6_6_le (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    (hq : IsMean (heatRate D alpha T) q) {P1 : ℝ} (hP : IsMean (powerRate D mu u) P1) (hle : P1 ≤ P) (hPpos : 0 < P) {N2 : ℝ}
    (hN2 : N2 = (P * H ^ 3 / (64 * mu * alpha ^ 2 * D.area)) ^ (1 / 3 : ℝ)) :
    q * H / (alpha * D.area) ≤ N2 * (cosh N2 / sinh N2) ^ 2 := by
  have hA := area_pos D
  have hH := S.height_pos
  have hN : 0 < N2 := by rw [hN2]; exact Real.rpow_pos_of_pos (by positivity) _
  have hcube : N2 ^ 3 = P * H ^ 3 / (64 * mu * alpha ^ 2 * D.area) := by
    rw [hN2, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hk : 0 < 2 * N2 / H := by positivity
  have harg : 2 * N2 / H * (H / 2) = N2 := by field_simp
  have htt : 0 < tanh N2 := tanh_pos' hN
  have hmain := mean_le (cc := 0)
    (aa := alpha * (D.area * (2 * N2 / H * (tanh N2 - tanh N2 ^ 3 / 3))) / (2 * tanh N2 ^ 2))
    (bb := 1 / (48 * mu * alpha * (2 * N2 / H) ^ 2 * tanh N2 ^ 2)) hq hP (storage_mean hF (gapWeight_isWeight (H := H) hk hH)) le_rfl
    (fun t _ ↦ powerRate_nonneg hmu t)
    (fun t ht ↦ by
      have h1 := S.instant halpha hmu hF hk ht
      rw [harg] at h1
      rw [zero_mul, add_zero]
      exact h1)
  rw [zero_mul, add_zero] at hmain
  replace hmain := hmain.trans (add_le_add_right (mul_le_mul_of_nonneg_left hle (by positivity)) _)
  have hPeq : P = 64 * mu * alpha ^ 2 * D.area * N2 ^ 3 / H ^ 3 := by rw [hcube]; field_simp
  have e1 : 1 / (48 * mu * alpha * (2 * N2 / H) ^ 2 * tanh N2 ^ 2) * P
      = alpha * D.area * N2 / (H * tanh N2 ^ 2) * (1 / 3) := by
    rw [hPeq]; field_simp; ring
  have e2 : alpha * (D.area * (2 * N2 / H * (tanh N2 - tanh N2 ^ 3 / 3))) / (2 * tanh N2 ^ 2)
      = alpha * D.area * N2 / (H * tanh N2 ^ 2) * (tanh N2 - tanh N2 ^ 3 / 3) := by
    field_simp
  rw [e1, e2, ← mul_add] at hmain
  have h3 : q ≤ alpha * D.area * N2 / (H * tanh N2 ^ 2) := by
    refine hmain.trans (mul_le_of_le_one_right (by positivity) ?_)
    linarith [sub_cube_le htt.le]
  have hcoth : cosh N2 / sinh N2 = 1 / tanh N2 := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [hcoth, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right h3 hH.le).trans (le_of_eq ?_)
  field_simp

/-- Proposition 6.6: both plates are used, and any forces drive the fluid. -/
theorem proposition_6_6 (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) {N2 : ℝ}
    (hN2 : N2 = (P * H ^ 3 / (64 * mu * alpha ^ 2 * D.area)) ^ (1 / 3 : ℝ)) :
    q * H / (alpha * D.area) ≤ N2 * (cosh N2 / sinh N2) ^ 2 :=
  proposition_6_6_le S halpha hmu hF hq hP le_rfl hPpos hN2

end HeatLimit
