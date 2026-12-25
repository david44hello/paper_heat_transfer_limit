-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs

/-! # The trial functions fit together at the borders beyond an edge (Theorem 4.1, step 1), in the plane across it -/

@[expose] public section

namespace HeatLimit

open Set

namespace EdgeKind

/-- It has a Lipschitz constant, so there is no jump at the borders `x = 0` and `s = 0`. -/
theorem planar_lipschitz (kd : EdgeKind) : ∃ C, LipschitzWith C kd.planar := by
  have hfst : LipschitzWith 1 fun p : ℝ × ℝ ↦ max p.1 0 := by
    simpa using LipschitzWith.prod_fst.max_const (0 : ℝ)
  have hsnd : LipschitzWith 1 fun p : ℝ × ℝ ↦ max p.2 0 := by
    simpa using LipschitzWith.prod_snd.max_const (0 : ℝ)
  cases kd with
  | rim => exact ⟨1 + 1, LipschitzWith.prod_snd.add hfst⟩
  | square => exact ⟨1 + 1, hsnd.add hfst⟩
  | plate =>
    have hg : 0 < gammaPlate := by norm_num [gammaPlate]
    -- the norm of the vector `(s, max x 0 / γ)`
    let vec : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[p.2, max p.1 0 / gammaPlate]
    have hval : ∀ p : ℝ × ℝ, planar plate p = ‖vec p‖ := by
      intro p
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [planar, vec, div_pow, sq_abs]
    refine ⟨Real.toNNReal (1 + 1 / gammaPlate), LipschitzWith.of_dist_le_mul fun p r ↦ ?_⟩
    rw [hval, hval, Real.coe_toNNReal _ (by positivity)]
    refine (dist_norm_norm_le _ _).trans ?_
    have h1 : |p.2 - r.2| ≤ Dist.dist p r := by rw [← Real.dist_eq]; exact le_max_right _ _
    have h2 : |max p.1 0 - max r.1 0| ≤ Dist.dist p r := by
      have := hfst.dist_le_mul p r; rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h3 : √(‖(vec p - vec r) 0‖ ^ 2 + ‖(vec p - vec r) 1‖ ^ 2) ≤ ‖(vec p - vec r) 0‖ + ‖(vec p - vec r) 1‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg ((vec p - vec r) 0), norm_nonneg ((vec p - vec r) 1)]
    refine h3.trans ?_
    have e0 : ‖(vec p - vec r) 0‖ = |p.2 - r.2| := by simp [vec]
    have e1 : ‖(vec p - vec r) 1‖ = |max p.1 0 - max r.1 0| / gammaPlate := by
      have : (vec p - vec r) 1 = (max p.1 0 - max r.1 0) / gammaPlate := by simp [vec, sub_div]
      rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hg]
    rw [e0, e1, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    gcongr

/-- Beyond the edge it is `d`. -/
theorem planar_beyond (kd : EdgeKind) {p : ℝ × ℝ} (hp : p ∈ kd.beyond) : kd.planar p = kd.dist p := by
  cases kd with
  | rim => simp [planar, EdgeKind.dist, max_eq_left hp.1.le]
  | square => simp [planar, EdgeKind.dist, max_eq_left hp.1.le, max_eq_left hp.2.le]
  | plate =>
    have h1 : 0 < p.1 := hp
    simp [planar, EdgeKind.dist, max_eq_left h1.le]

/-- Over the face `s = 0`, `x < 0` it is the height, for a thin plate on both sides. -/
theorem planar_face (kd : EdgeKind) {p : ℝ × ℝ} (hx : p.1 ≤ 0) (hs : kd ≠ plate → 0 ≤ p.2) :
    kd.planar p = |p.2| := by
  cases kd with
  | rim => simp [planar, max_eq_right hx, abs_of_nonneg (hs (by simp))]
  | square => simp [planar, max_eq_right hx, abs_of_nonneg (hs (by simp)), hs]
  | plate => simp [planar, max_eq_right hx, Real.sqrt_sq_eq_abs]

/-- Over the second face of a square edge, `x = 0`, `s < 0`, it is the distance `x` from this face. -/
theorem planar_side {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hs : p.2 ≤ 0) : planar square p = p.1 := by
  simp [planar, max_eq_right hs, max_eq_left hx]

end EdgeKind

end HeatLimit
