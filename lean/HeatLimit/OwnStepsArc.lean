-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Fit
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- Three orthonormal vectors of `E3` are a basis. -/
theorem frame_expand {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (v : E3) :
    v = ⟪x, v⟫ • x + ⟪y, v⟫ • y + ⟪z, v⟫ • z := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by
    first
      | simp
      | rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![x, y, z]) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have h := (OrthonormalBasis.mk hf hsp).sum_repr' v
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h
  first
    | exact h.symm
    | simpa using h.symm

theorem frame_norm {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) : ‖x‖ = 1 := by
  have h := hf.1 0
  exact h

theorem frame_inner_one {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) : ⟪x, y⟫ = 0 := by
  have h := hf.2 (show (0 : Fin 3) ≠ 1 by decide)
  exact h

theorem frame_inner_two {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) : ⟪x, z⟫ = 0 := by
  have h := hf.2 (show (0 : Fin 3) ≠ 2 by decide)
  exact h

/-- What is left of `e` without its parts along `y` and `z` is its part along `x`. -/
theorem frame_proj {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (e : E3) :
    e - ⟪e, y⟫ • y - ⟪e, z⟫ • z = ⟪e, x⟫ • x := by
  have h := frame_expand hf e
  have cx : ⟪x, e⟫ = ⟪e, x⟫ := real_inner_comm e x
  have cy : ⟪y, e⟫ = ⟪e, y⟫ := real_inner_comm e y
  have cz : ⟪z, e⟫ = ⟪e, z⟫ := real_inner_comm e z
  rw [cx, cy, cz] at h
  rw [sub_sub, sub_eq_iff_eq_add, ← add_assoc]
  exact h

/-- The theorem of Pythagoras for a unit vector in the frame. -/
theorem frame_sq {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) {e : E3} (he : ‖e‖ = 1) :
    ⟪e, x⟫ ^ 2 = 1 - ⟪e, y⟫ ^ 2 - ⟪e, z⟫ ^ 2 := by
  have h := frame_expand hf e
  have cx : ⟪x, e⟫ = ⟪e, x⟫ := real_inner_comm e x
  have cy : ⟪y, e⟫ = ⟪e, y⟫ := real_inner_comm e y
  have cz : ⟪z, e⟫ = ⟪e, z⟫ := real_inner_comm e z
  rw [cx, cy, cz] at h
  have h1 : ⟪e, e⟫ = ⟪e, ⟪e, x⟫ • x + ⟪e, y⟫ • y + ⟪e, z⟫ • z⟫ :=
    congrArg (fun w : E3 => ⟪e, w⟫) h
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he] at h1
  linear_combination (-1 : ℝ) * h1

private theorem hasDerivAt_inner_fixed {f : ℝ → E3} {f' : E3} {t : ℝ} (e : E3) (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => ⟪e, f s⟫) ⟪e, f'⟫ t := by
  have h0 : HasDerivAt (fun _ : ℝ => e) (0 : E3) t := hasDerivAt_const _ _
  have h1 := HasDerivAt.inner ℝ h0 h
  rw [inner_zero_left, add_zero] at h1
  exact h1

/-- A function whose derivative is not negative does not fall. -/
private theorem le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt g (g' t) t) (h0 : ∀ t ∈ Icc x y, 0 ≤ g' t) : g x ≤ g y := by
  have hm : MonotoneOn g (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact h0 t (interior_subset ht)
  exact hm (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

/-- A vector `v` at right angles to `x` has only a small part along a unit vector `y` near `x`. -/
private theorem abs_inner_le_of_perp {v x y : E3} {l c s : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hv : ⟪v, x⟫ = 0) (hn : ‖v‖ ≤ l) (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : s ^ 2 + c ^ 2 = 1)
    (hle : c ≤ ⟪x, y⟫) : |⟪v, y⟫| ≤ l * s := by
  have h1 : ⟪v, y - ⟪x, y⟫ • x⟫ = ⟪v, y⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]
  have h2 : ‖y - ⟪x, y⟫ • x‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hx, hy, real_inner_comm x y,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h3 : ‖y - ⟪x, y⟫ • x‖ ≤ s := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hs)
    have h4 : c ^ 2 ≤ ⟪x, y⟫ ^ 2 := pow_le_pow_left₀ hc hle 2
    rw [h2]
    linarith
  calc |⟪v, y⟫| = |⟪v, y - ⟪x, y⟫ • x⟫| := by rw [h1]
    _ ≤ ‖v‖ * ‖y - ⟪x, y⟫ • x‖ := abs_real_inner_le_norm _ _
    _ ≤ l * s := mul_le_mul hn h3 (norm_nonneg _) ((norm_nonneg _).trans hn)

/-- The mean value theorem for `arccos (s * c t)` with `s < 1`, where `c` turns with a speed of at most `rho`. -/
private theorem arccos_step {c c' : ℝ → ℝ} {a b rho s : ℝ} (hrho : 0 ≤ rho) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hc : ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t) (hle : ∀ t ∈ Ioo a b, c t ^ 2 ≤ 1)
    (hb : ∀ t ∈ Ioo a b, c' t ^ 2 ≤ rho ^ 2 * (1 - c t ^ 2)) {r m : ℝ}
    (hr : r ∈ Ioo a b) (hm : m ∈ Ioo a b) :
    Real.arccos (s * c r) ≤ Real.arccos (s * c m) + rho * |r - m| := by
  have hs2 : s ^ 2 < 1 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1.le)]
  have hq : ∀ t ∈ Ioo a b, (s * c t) ^ 2 < 1 := by
    intro t ht
    have h2 : s ^ 2 * c t ^ 2 ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left (hle t ht) (sq_nonneg s)
    rw [mul_pow]
    linarith
  have hd : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun u => Real.arccos (s * c u))
      (-(1 / Real.sqrt (1 - (s * c t) ^ 2)) * (s * c' t)) (Ioo a b) t := by
    intro t ht
    have hn1 : s * c t ≠ -1 := by
      intro h
      have h1 := hq t ht
      rw [h] at h1
      norm_num at h1
    have hn2 : s * c t ≠ 1 := by
      intro h
      have h1 := hq t ht
      rw [h] at h1
      norm_num at h1
    have h3 : HasDerivAt (fun u => s * c u) (s * c' t) t := (hc t ht).const_mul s
    have h4 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (s * c t) ^ 2))) ((fun u => s * c u) t) :=
      Real.hasDerivAt_arccos hn1 hn2
    have h5 : HasDerivAt (fun u => Real.arccos (s * c u))
        (-(1 / Real.sqrt (1 - (s * c t) ^ 2)) * (s * c' t)) t :=
      HasDerivAt.comp (h₂ := Real.arccos) (h := fun u => s * c u) t h4 h3
    exact h5.hasDerivWithinAt
  have hbd : ∀ t ∈ Ioo a b, ‖-(1 / Real.sqrt (1 - (s * c t) ^ 2)) * (s * c' t)‖ ≤ rho := by
    intro t ht
    have hp : 0 < 1 - (s * c t) ^ 2 := sub_pos.2 (hq t ht)
    have hS : 0 < Real.sqrt (1 - (s * c t) ^ 2) := Real.sqrt_pos.2 hp
    have hk : |s * c' t| ≤ rho * Real.sqrt (1 - (s * c t) ^ 2) := by
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg hrho hS.le)
      rw [mul_pow rho, Real.sq_sqrt hp.le]
      have e1 : s ^ 2 * c' t ^ 2 ≤ s ^ 2 * (rho ^ 2 * (1 - c t ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg s)
      have e2 : 0 ≤ rho ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 hs2.le)
      nlinarith [e1, e2]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hS), one_div_mul_eq_div,
      div_le_iff₀ hS]
    exact hk
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Real.arccos (s * c u))
    (f' := fun t => -(1 / Real.sqrt (1 - (s * c t) ^ 2)) * (s * c' t))
    hd hbd (convex_Ioo a b) hm hr
  simp only [Real.norm_eq_abs] at hmv
  have h6 : Real.arccos (s * c r) - Real.arccos (s * c m) ≤ rho * |r - m| :=
    (le_abs_self _).trans hmv
  linarith

namespace IsArc

variable {rho a b h : ℝ} {base dirE dirX dirS : ℝ → E3} {curvX curvS : ℝ → ℝ}

/-- The direction of the curve has a derivative, too. -/
theorem hasDerivAt_dirE (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt dirE (-(curvX r • dirX r + curvS r • dirS r)) r := by
  obtain ⟨e, he⟩ : ∃ e : E3, e = dirE r := ⟨_, rfl⟩
  have he1 : ‖e‖ = 1 := by
    rw [he]
    exact frame_norm (H.frame r hr)
  have hp0 : ⟪e, dirX r⟫ = 0 := by
    rw [he]
    exact frame_inner_one (H.frame r hr)
  have hq0 : ⟪e, dirS r⟫ = 0 := by
    rw [he]
    exact frame_inner_two (H.frame r hr)
  have hself : ⟪e, dirE r⟫ = 1 := by
    rw [← he, real_inner_self_eq_norm_sq, he1, one_pow]
  have hX := H.hasDerivAt_dirX r hr
  have hS := H.hasDerivAt_dirS r hr
  have dp : HasDerivAt (fun t => ⟪e, dirX t⟫) (curvX r) r :=
    (hasDerivAt_inner_fixed e hX).congr_deriv (by rw [real_inner_smul_right, hself, mul_one])
  have dq : HasDerivAt (fun t => ⟪e, dirS t⟫) (curvS r) r :=
    (hasDerivAt_inner_fixed e hS).congr_deriv (by rw [real_inner_smul_right, hself, mul_one])
  have hur : 1 - ⟪e, dirX r⟫ ^ 2 - ⟪e, dirS r⟫ ^ 2 = 1 := by
    rw [hp0, hq0]
    norm_num
  have hune : 1 - ⟪e, dirX r⟫ ^ 2 - ⟪e, dirS r⟫ ^ 2 ≠ 0 := by
    rw [hur]
    exact one_ne_zero
  have hupos : 0 < 1 - ⟪e, dirX r⟫ ^ 2 - ⟪e, dirS r⟫ ^ 2 := by
    rw [hur]
    exact one_pos
  have hsne : Real.sqrt (1 - ⟪e, dirX r⟫ ^ 2 - ⟪e, dirS r⟫ ^ 2) ≠ 0 := by
    rw [hur, Real.sqrt_one]
    exact one_ne_zero
  have du : HasDerivAt (fun t => 1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2) 0 r :=
    (((dp.fun_pow 2).const_sub 1).fun_sub (dq.fun_pow 2)).congr_deriv (by simp [hp0, hq0])
  have dw : HasDerivAt (fun t => (Real.sqrt (1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2))⁻¹) 0 r :=
    ((du.sqrt hune).fun_inv hsne).congr_deriv (by simp)
  have dv : HasDerivAt (fun t => e - ⟪e, dirX t⟫ • dirX t - ⟪e, dirS t⟫ • dirS t)
      (-(curvX r • dirX r + curvS r • dirS r)) r :=
    (((dp.fun_smul hX).const_sub e).fun_sub (dq.fun_smul hS)).congr_deriv (by
      simp only [hp0, hq0, zero_smul, zero_add]
      abel)
  have htend : Tendsto (fun t => 1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2) (𝓝 r)
      (𝓝 (1 - ⟪e, dirX r⟫ ^ 2 - ⟪e, dirS r⟫ ^ 2)) := du.continuousAt
  have hev : ∀ᶠ t in 𝓝 r, t ∈ Ioo a b ∧ 0 < 1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2, htend.eventually (lt_mem_nhds hupos)] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hconn : OrdConnected ((fun t => ⟪e, dirE t⟫) '' Metric.ball r ε) :=
    (convex_ball r ε).ordConnected.image_hasDerivWithinAt (f := fun t => ⟪e, base t⟫)
      (f' := fun t => ⟪e, dirE t⟫) (fun t ht =>
        (hasDerivAt_inner_fixed e (H.hasDerivAt_base t (hball t ht).1)).hasDerivWithinAt)
  have hpos : ∀ t ∈ Metric.ball r ε, 0 < ⟪e, dirE t⟫ := by
    intro t ht
    by_contra hn
    have hle : ⟪e, dirE t⟫ ≤ 0 := not_lt.1 hn
    have hge : 0 ≤ ⟪e, dirE r⟫ := by
      rw [hself]
      exact zero_le_one
    have h0 : (0 : ℝ) ∈ (fun t => ⟪e, dirE t⟫) '' Metric.ball r ε :=
      hconn.out (mem_image_of_mem _ ht) (mem_image_of_mem _ (Metric.mem_ball_self hε)) ⟨hle, hge⟩
    obtain ⟨c, hc, hc0⟩ := h0
    have hc1 : ⟪e, dirE c⟫ = 0 := hc0
    have h2 : 0 < 1 - ⟪e, dirX c⟫ ^ 2 - ⟪e, dirS c⟫ ^ 2 := (hball c hc).2
    rw [← frame_sq (H.frame c (hball c hc).1) he1, hc1] at h2
    norm_num at h2
  have heq : dirE =ᶠ[𝓝 r] fun t => (Real.sqrt (1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2))⁻¹ •
      (e - ⟪e, dirX t⟫ • dirX t - ⟪e, dirS t⟫ • dirS t) := by
    filter_upwards [Metric.ball_mem_nhds r hε] with t ht
    have hg := hpos t ht
    have hF := H.frame t (hball t ht).1
    rw [← frame_sq hF he1, Real.sqrt_sq hg.le, frame_proj hF e, smul_smul,
      inv_mul_cancel₀ hg.ne', one_smul]
  have hfin : HasDerivAt (fun t => (Real.sqrt (1 - ⟪e, dirX t⟫ ^ 2 - ⟪e, dirS t⟫ ^ 2))⁻¹ •
      (e - ⟪e, dirX t⟫ • dirX t - ⟪e, dirS t⟫ • dirS t))
      (-(curvX r • dirX r + curvS r • dirS r)) r :=
    (dw.fun_smul dv).congr_deriv (by
      simp only [hur, Real.sqrt_one, inv_one, one_smul, zero_smul, add_zero])
  exact hfin.congr_of_eventuallyEq heq

/-- The direction turns by at most the angle `rho |r - m|`. -/
theorem cos_le_inner (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho) {r m : ℝ}
    (hr : r ∈ Ioo a b) (hm : m ∈ Ioo a b) (hle : rho * |r - m| ≤ π) :
    cos (rho * |r - m|) ≤ ⟪dirE r, dirE m⟫ := by
  have he : ‖dirE m‖ = 1 := frame_norm (H.frame m hm)
  have hcm : ⟪dirE m, dirE m⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun u => ⟪dirE m, dirE u⟫)
      (-(curvX t * ⟪dirE m, dirX t⟫ + curvS t * ⟪dirE m, dirS t⟫)) t := by
    intro t ht
    exact (hasDerivAt_inner_fixed (dirE m) (H.hasDerivAt_dirE ht)).congr_deriv (by
      rw [inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right])
  have hone : ∀ t ∈ Ioo a b, ⟪dirE m, dirE t⟫ ^ 2 ≤ 1 := by
    intro t ht
    have hsq := frame_sq (H.frame t ht) he
    linarith [sq_nonneg ⟪dirE m, dirX t⟫, sq_nonneg ⟪dirE m, dirS t⟫]
  have hb : ∀ t ∈ Ioo a b, (-(curvX t * ⟪dirE m, dirX t⟫ + curvS t * ⟪dirE m, dirS t⟫)) ^ 2
      ≤ rho ^ 2 * (1 - ⟪dirE m, dirE t⟫ ^ 2) := by
    intro t ht
    have hsq := frame_sq (H.frame t ht) he
    have h1 : 1 - ⟪dirE m, dirE t⟫ ^ 2 = ⟪dirE m, dirX t⟫ ^ 2 + ⟪dirE m, dirS t⟫ ^ 2 := by
      linarith
    have cs : (-(curvX t * ⟪dirE m, dirX t⟫ + curvS t * ⟪dirE m, dirS t⟫)) ^ 2
        ≤ (curvX t ^ 2 + curvS t ^ 2) * (⟪dirE m, dirX t⟫ ^ 2 + ⟪dirE m, dirS t⟫ ^ 2) := by
      nlinarith [sq_nonneg (curvX t * ⟪dirE m, dirS t⟫ - curvS t * ⟪dirE m, dirX t⟫)]
    rw [h1]
    exact cs.trans (mul_le_mul_of_nonneg_right (H.curv_le t ht)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hstep : ∀ s : ℝ, 0 ≤ s → s < 1 →
      Real.arccos (s * ⟪dirE m, dirE r⟫) ≤ Real.arccos (s * 1) + rho * |r - m| := by
    intro s hs0 hs1
    have h1 : Real.arccos (s * ⟪dirE m, dirE r⟫)
        ≤ Real.arccos (s * ⟪dirE m, dirE m⟫) + rho * |r - m| :=
      arccos_step (c := fun u => ⟪dirE m, dirE u⟫)
        (c' := fun t => -(curvX t * ⟪dirE m, dirX t⟫ + curvS t * ⟪dirE m, dirS t⟫))
        hrho hs0 hs1 hd hone hb hr hm
    rw [hcm] at h1
    exact h1
  have hlim : ∀ x : ℝ, Tendsto (fun s : ℝ => Real.arccos (s * x)) (𝓝[<] (1 : ℝ))
      (𝓝 (Real.arccos (1 * x))) := by
    intro x
    have hcont : Continuous (fun s : ℝ => Real.arccos (s * x)) :=
      Real.continuous_arccos.comp (continuous_id.mul continuous_const)
    exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ),
      Real.arccos (s * ⟪dirE m, dirE r⟫) ≤ Real.arccos (s * 1) + rho * |r - m| := by
    filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with s hs
    exact hstep s hs.1.le hs.2
  have hl : Real.arccos (1 * ⟪dirE m, dirE r⟫) ≤ Real.arccos (1 * 1) + rho * |r - m| :=
    le_of_tendsto_of_tendsto (hlim _) ((hlim 1).add_const (rho * |r - m|)) hev
  simp only [one_mul, Real.arccos_one, zero_add] at hl
  have hx : -1 ≤ ⟪dirE m, dirE r⟫ ∧ ⟪dirE m, dirE r⟫ ≤ 1 :=
    abs_le_of_sq_le_sq' (by rw [one_pow]; exact hone r hr) zero_le_one
  have hfin : Real.cos (rho * |r - m|) ≤ Real.cos (Real.arccos ⟪dirE m, dirE r⟫) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hle hl
  rw [Real.cos_arccos hx.1 hx.2] at hfin
  have hcomm : ⟪dirE r, dirE m⟫ = ⟪dirE m, dirE r⟫ := real_inner_comm (dirE m) (dirE r)
  rw [hcomm]
  exact hfin

/-- Points in two planes across a short arc, at most `l < 1 / rho` away from it, are far from each other. -/
theorem planes_apart (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : rho * l < 1) {r1 r2 : ℝ} (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (h12 : r1 ≤ r2)
    (hle : rho * (r2 - r1) ≤ π) {v1 v2 : E3} (hv1 : ⟪v1, dirE r1⟫ = 0) (hv2 : ⟪v2, dirE r2⟫ = 0) (hn1 : ‖v1‖ ≤ l)
    (hn2 : ‖v2‖ ≤ l) :
    2 / π * (1 - rho * l) * (r2 - r1) ≤ ‖(base r2 + v2) - (base r1 + v1)‖ := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (r1 + r2) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = rho * ((r2 - r1) / 2) := ⟨_, rfl⟩
  have hpi : 0 < π := Real.pi_pos
  have hm : m ∈ Ioo a b := ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact mul_nonneg hrho (by linarith)
  have hθ1 : θ ≤ π / 2 := by
    have e : rho * ((r2 - r1) / 2) = rho * (r2 - r1) / 2 := by ring
    rw [hθ, e]
    linarith
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ1
  have hDn : ‖dirE m‖ = 1 := frame_norm (H.frame m hm)
  have he1 : rho * |r1 - m| = θ := by
    have hs : r1 - m ≤ 0 := by linarith
    rw [abs_of_nonpos hs, hθ, hmdef]
    ring
  have he2 : rho * |r2 - m| = θ := by
    have hs : 0 ≤ r2 - m := by linarith
    rw [abs_of_nonneg hs, hθ, hmdef]
    ring
  have hc1 : Real.cos θ ≤ ⟪dirE r1, dirE m⟫ := by
    have h := H.cos_le_inner hrho h1 hm (by rw [he1]; linarith)
    rw [he1] at h
    exact h
  have hc2 : Real.cos θ ≤ ⟪dirE r2, dirE m⟫ := by
    have h := H.cos_le_inner hrho h2 hm (by rw [he2]; linarith)
    rw [he2] at h
    exact h
  have b1 := abs_le.1 (abs_inner_le_of_perp (frame_norm (H.frame r1 h1)) hDn hv1 hn1 hcos hsin
    (Real.sin_sq_add_cos_sq θ) hc1)
  have b2 := abs_le.1 (abs_inner_le_of_perp (frame_norm (H.frame r2 h2)) hDn hv2 hn2 hcos hsin
    (Real.sin_sq_add_cos_sq θ) hc2)
  have hN : ⟪dirE m, base r2⟫ - ⟪dirE m, base r1⟫ + ⟪v2, dirE m⟫ - ⟪v1, dirE m⟫
      ≤ ‖(base r2 + v2) - (base r1 + v1)‖ := by
    have h := real_inner_le_norm (dirE m) ((base r2 + v2) - (base r1 + v1))
    rw [hDn, one_mul, inner_sub_right, inner_add_right, inner_add_right,
      real_inner_comm v2 (dirE m), real_inner_comm v1 (dirE m)] at h
    linarith
  have hI : ∀ t ∈ Icc r1 r2, t ∈ Ioo a b := fun t ht =>
    ⟨lt_of_lt_of_le h1.1 ht.1, lt_of_le_of_lt ht.2 h2.2⟩
  have hcm : ∀ t ∈ Icc r1 r2, Real.cos (rho * (t - m)) ≤ ⟪dirE m, dirE t⟫ := by
    intro t ht
    have hab : |t - m| ≤ (r2 - r1) / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hr : rho * |t - m| ≤ θ := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left hab hrho
    have h := H.cos_le_inner hrho (hI t ht) hm (by linarith)
    rw [real_inner_comm (dirE m) (dirE t)] at h
    have hcs : Real.cos (rho * |t - m|) = Real.cos (rho * (t - m)) := by
      rcases le_total 0 (t - m) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
    rw [hcs] at h
    exact h
  rcases hrho.eq_or_lt with h0 | hpos
  · have hz : θ = 0 := by rw [hθ, ← h0, zero_mul]
    have hs0 : l * Real.sin θ = 0 := by rw [hz, Real.sin_zero, mul_zero]
    have hg : ⟪dirE m, base r1⟫ - r1 ≤ ⟪dirE m, base r2⟫ - r2 :=
      le_of_hasDerivAt_nonneg (g := fun t => ⟪dirE m, base t⟫ - t)
        (g' := fun t => ⟪dirE m, dirE t⟫ - 1) h12
        (fun t ht => (hasDerivAt_inner_fixed (dirE m)
          (H.hasDerivAt_base t (hI t ht))).fun_sub (hasDerivAt_id' t))
        (fun t ht => by
          have h := hcm t ht
          rw [← h0, zero_mul, Real.cos_zero] at h
          show 0 ≤ ⟪dirE m, dirE t⟫ - 1
          linarith)
    have hq : 2 / π ≤ 1 := (div_le_one hpi).2 Real.two_le_pi
    have hq1 : 2 / π * (r2 - r1) ≤ 1 * (r2 - r1) :=
      mul_le_mul_of_nonneg_right hq (sub_nonneg.2 h12)
    have e : 2 / π * (1 - rho * l) * (r2 - r1) = 2 / π * (r2 - r1) := by
      rw [← h0]
      ring
    rw [e]
    linarith [b1.1, b1.2, b2.1, b2.2]
  · have hg : rho * ⟪dirE m, base r1⟫ - Real.sin (rho * (r1 - m))
        ≤ rho * ⟪dirE m, base r2⟫ - Real.sin (rho * (r2 - m)) :=
      le_of_hasDerivAt_nonneg (g := fun t => rho * ⟪dirE m, base t⟫ - Real.sin (rho * (t - m)))
        (g' := fun t => rho * ⟪dirE m, dirE t⟫ - rho * Real.cos (rho * (t - m))) h12
        (fun t ht => by
          have d1 : HasDerivAt (fun u => rho * ⟪dirE m, base u⟫) (rho * ⟪dirE m, dirE t⟫) t :=
            (hasDerivAt_inner_fixed (dirE m) (H.hasDerivAt_base t (hI t ht))).const_mul rho
          have d2 : HasDerivAt (fun u => rho * (u - m)) (rho * 1) t :=
            ((hasDerivAt_id' t).sub_const m).const_mul rho
          have d3 : HasDerivAt (fun u => Real.sin (rho * (u - m)))
              (rho * Real.cos (rho * (t - m))) t := d2.sin.congr_deriv (by ring)
          exact d1.fun_sub d3)
        (fun t ht => sub_nonneg.2 (mul_le_mul_of_nonneg_left (hcm t ht) hrho))
    have e1 : rho * (r1 - m) = -θ := by
      rw [hθ, hmdef]
      ring
    have e2 : rho * (r2 - m) = θ := by
      rw [hθ, hmdef]
      ring
    rw [e1, e2, Real.sin_neg] at hg
    have hJ : 2 / π * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ1
    refine le_of_mul_le_mul_left ?_ hpos
    calc rho * (2 / π * (1 - rho * l) * (r2 - r1)) = 2 * (1 - rho * l) * (2 / π * θ) := by
          rw [hθ]
          ring
      _ ≤ 2 * (1 - rho * l) * Real.sin θ := mul_le_mul_of_nonneg_left hJ (by linarith)
      _ ≤ rho * ‖(base r2 + v2) - (base r1 + v1)‖ := by
          have hk := mul_le_mul_of_nonneg_left hN hrho
          have k1 := mul_le_mul_of_nonneg_left b1.2 hrho
          have k2 := mul_le_mul_of_nonneg_left b2.1 hrho
          first
            | linarith
            | nlinarith [hk, k1, k2, hg]

/-- A chord is at least as long as the one of a circle with the radius `1 / rho`. -/
theorem chord_ge (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho) {r1 r2 : ℝ}
    (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (h12 : r1 ≤ r2) (hle : rho * (r2 - r1) ≤ π) :
    2 * sin (rho * (r2 - r1) / 2) ≤ rho * ‖base r2 - base r1‖ := by
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (r1 + r2) / 2 := ⟨_, rfl⟩
  have hm : m ∈ Ioo a b := by
    rw [hmdef]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hD : ‖dirE m‖ = 1 := frame_norm (H.frame m hm)
  have hmem : ∀ t ∈ Icc r1 r2, t ∈ Ioo a b := fun t ht =>
    ⟨lt_of_lt_of_le h1.1 ht.1, lt_of_le_of_lt ht.2 h2.2⟩
  have hcos : ∀ t ∈ Icc r1 r2, Real.cos (rho * (t - m)) ≤ ⟪dirE m, dirE t⟫ := by
    intro t ht
    have habs : |t - m| ≤ r2 - r1 := by
      rw [hmdef]
      exact abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have hpi : rho * |t - m| ≤ π := (mul_le_mul_of_nonneg_left habs hrho).trans hle
    have hc : Real.cos (rho * |t - m|) ≤ ⟪dirE t, dirE m⟫ :=
      H.cos_le_inner hrho (hmem t ht) hm hpi
    have he : Real.cos (rho * |t - m|) = Real.cos (rho * (t - m)) := by
      rw [← Real.cos_abs (rho * (t - m)), abs_mul, abs_of_nonneg hrho]
    have hcomm : ⟪dirE t, dirE m⟫ = ⟪dirE m, dirE t⟫ := real_inner_comm (dirE m) (dirE t)
    rw [he, hcomm] at hc
    exact hc
  have hdS : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.sin (rho * (u - m)) - Real.sin (rho * (r1 - m)))
      (rho * Real.cos (rho * (t - m))) t := by
    intro t
    have d1 : HasDerivAt (fun u : ℝ => rho * (u - m)) rho t :=
      (((hasDerivAt_id' t).sub_const m).const_mul rho).congr_deriv (mul_one rho)
    have d2 : HasDerivAt (fun u : ℝ => Real.sin (rho * (u - m))) (Real.cos (rho * (t - m)) * rho) t :=
      d1.sin
    exact (d2.sub_const (Real.sin (rho * (r1 - m)))).congr_deriv (mul_comm _ _)
  have hdB : ∀ t ∈ Ioo a b, HasDerivAt (fun u : ℝ => rho * (⟪dirE m, base u⟫ - ⟪dirE m, base r1⟫))
      (rho * ⟪dirE m, dirE t⟫) t := by
    intro t ht
    have d1 : HasDerivAt (fun u : ℝ => ⟪dirE m, base u⟫) ⟪dirE m, dirE t⟫ t :=
      hasDerivAt_inner_fixed (dirE m) (H.hasDerivAt_base t ht)
    exact (d1.sub_const ⟪dirE m, base r1⟫).const_mul rho
  have cS : ContinuousOn (fun u : ℝ => Real.sin (rho * (u - m)) - Real.sin (rho * (r1 - m))) (Icc r1 r2) :=
    fun t _ => (hdS t).continuousAt.continuousWithinAt
  have cB : ContinuousOn (fun u : ℝ => rho * (⟪dirE m, base u⟫ - ⟪dirE m, base r1⟫)) (Icc r1 r2) :=
    fun t ht => (hdB t (hmem t ht)).continuousAt.continuousWithinAt
  have wS : ∀ t ∈ Ico r1 r2,
      HasDerivWithinAt (fun u : ℝ => Real.sin (rho * (u - m)) - Real.sin (rho * (r1 - m)))
        (rho * Real.cos (rho * (t - m))) (Ici t) t :=
    fun t _ => (hdS t).hasDerivWithinAt
  have wB : ∀ t ∈ Ico r1 r2,
      HasDerivWithinAt (fun u : ℝ => rho * (⟪dirE m, base u⟫ - ⟪dirE m, base r1⟫))
        (rho * ⟪dirE m, dirE t⟫) (Ici t) t :=
    fun t ht => (hdB t (hmem t (Ico_subset_Icc_self ht))).hasDerivWithinAt
  have hstart : Real.sin (rho * (r1 - m)) - Real.sin (rho * (r1 - m))
      ≤ rho * (⟪dirE m, base r1⟫ - ⟪dirE m, base r1⟫) := by
    simp
  have hbound : ∀ t ∈ Ico r1 r2, rho * Real.cos (rho * (t - m)) ≤ rho * ⟪dirE m, dirE t⟫ :=
    fun t ht => mul_le_mul_of_nonneg_left (hcos t (Ico_subset_Icc_self ht)) hrho
  have key : Real.sin (rho * (r2 - m)) - Real.sin (rho * (r1 - m))
      ≤ rho * (⟪dirE m, base r2⟫ - ⟪dirE m, base r1⟫) := by
    have hk := image_le_of_deriv_right_le_deriv_boundary cS wS hstart cB wB hbound
    exact hk (right_mem_Icc.2 h12)
  have hcs : ⟪dirE m, base r2⟫ - ⟪dirE m, base r1⟫ ≤ ‖base r2 - base r1‖ := by
    have h3 := real_inner_le_norm (dirE m) (base r2 - base r1)
    rw [inner_sub_right, hD, one_mul] at h3
    exact h3
  have e1 : rho * (r2 - m) = rho * (r2 - r1) / 2 := by
    rw [hmdef]
    ring
  have e2 : rho * (r1 - m) = -(rho * (r2 - r1) / 2) := by
    rw [hmdef]
    ring
  rw [e1, e2, Real.sin_neg] at key
  have h4 : rho * (⟪dirE m, base r2⟫ - ⟪dirE m, base r1⟫) ≤ rho * ‖base r2 - base r1‖ :=
    mul_le_mul_of_nonneg_left hcs hrho
  linarith

/-- The ends of a long arc are at least `4 h` apart, if the whole arc would lie in the ball of radius `4 h` around its
first point otherwise, and this point is in no other plane across the arc nearer than `4 h`. -/
theorem long_apart (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hh : 0 < h) (hR : 2 * h * rho ≤ 1)
    {r1 r2 : ℝ} (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (h12 : r1 ≤ r2) (hlong : π ≤ rho * (r2 - r1))
    (plane : ∀ t ∈ Icc r1 r2, dist (base r1) (base t) < 4 * h → ⟪base r1 - base t, dirE t⟫ = 0 → t = r1)
    (piece : dist (base r2) (base r1) < 4 * h → ∀ t ∈ Icc r1 r2, dist (base t) (base r1) < 4 * h) :
    4 * h ≤ dist (base r1) (base r2) := by
  by_contra hcon
  have hlt : dist (base r2) (base r1) < 4 * h := by
    rw [dist_comm]
    exact not_le.1 hcon
  have hpi : 0 < π := Real.pi_pos
  have hrho : 0 < rho := by
    by_contra hn
    have h3 : 0 ≤ -rho * (r2 - r1) :=
      mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (sub_nonneg.2 h12)
    nlinarith [h3, hlong, hpi]
  have hne : rho ≠ 0 := hrho.ne'
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = r1 + π / rho := ⟨_, rfl⟩
  have hdiv : 0 < π / rho := div_pos hpi hrho
  have hdle : π / rho ≤ r2 - r1 := by
    rw [div_le_iff₀ hrho, mul_comm]
    exact hlong
  have hc : rho * (π / rho) = π := by
    field_simp
  have hmul : rho * (t0 - r1) = π := by
    rw [ht0, add_sub_cancel_left]
    exact hc
  have ht1 : r1 < t0 := by
    rw [ht0]
    linarith
  have ht2 : t0 ≤ r2 := by
    rw [ht0]
    linarith
  have ht0m : t0 ∈ Ioo a b := ⟨h1.1.trans ht1, lt_of_le_of_lt ht2 h2.2⟩
  have hnd : ‖base t0 - base r1‖ = dist (base t0) (base r1) := by
    first
      | exact (dist_eq_norm _ _).symm
      | exact (dist_eq_norm_sub _ _).symm
  have hch := H.chord_ge hrho.le h1 ht0m ht1.le hmul.le
  rw [hmul, Real.sin_pi_div_two, hnd] at hch
  have hp : dist (base t0) (base r1) < 4 * h := piece hlt t0 ⟨ht1.le, ht2⟩
  have h5 : rho * dist (base t0) (base r1) < rho * (4 * h) := mul_lt_mul_of_pos_left hp hrho
  have h6 : rho * (4 * h) = 2 * (2 * h * rho) := by ring
  linarith

theorem dE3 (u v : E3) : dist u v = ‖u - v‖ := by
  first | exact dist_eq_norm u v | exact dist_eq_norm_sub u v


theorem half_turn (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 < rho) {s : ℝ}
    (h1 : s ∈ Ioo a b) (h2 : s + π / rho ∈ Ioo a b) : 2 ≤ rho * ‖base (s + π / rho) - base s‖ := by
  have hne : rho ≠ 0 := hrho.ne'
  have hd : 0 < π / rho := div_pos Real.pi_pos hrho
  have hc : rho * (s + π / rho - s) = π := by rw [add_sub_cancel_left]; field_simp
  have k := H.chord_ge hrho.le h1 h2 (by linarith) hc.le
  rw [hc, Real.sin_pi_div_two, mul_one] at k
  exact k

/-- The ends of a long arc are at least `4 h` apart, if the whole arc would lie in the ball of radius `4 h` around its
first point otherwise, and this point is in no other plane across the arc nearer than `4 h`. -/

theorem no_meet (arc : ∀ a b, IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hR : 2 * h * rho < 1) {r q : ℝ} (hlt : r < q) {v w : E3} (hv : ⟪v, dirE r⟫ = 0)
    (hw : ⟪w, dirE q⟫ = 0) (hnv : ‖v‖ < 2 * h) (hnw : ‖w‖ < 2 * h) (hp : base r + v = base q + w)
    (hd : ∀ d, 0 ≤ d → d ≤ q - r → ∃ s, ‖base (s + d) - base s‖ < 4 * h) : False := by
  have hpi : 0 < π := Real.pi_pos
  rcases le_total (rho * (q - r)) π with hle | hle
  · have hl : rho * (2 * h) < 1 := by linarith
    have k := (arc (r - 1) (q + 1)).planes_apart hrho (l := 2 * h) (by linarith) hl (r1 := r) (r2 := q)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt.le hle hv hw hnv.le hnw.le
    rw [hp, sub_self, norm_zero] at k
    linarith [mul_pos (mul_pos (div_pos two_pos hpi) (sub_pos.2 hl)) (sub_pos.2 hlt)]
  · have hr : 0 < rho := hrho.lt_of_ne fun h0 => by rw [← h0, zero_mul] at hle; linarith
    have h0 : 0 < π / rho := div_pos hpi hr
    obtain ⟨s, hs⟩ := hd (π / rho) h0.le (by rw [div_le_iff₀ hr, mul_comm]; exact hle)
    have k := (arc (s - 1) (s + π / rho + 1)).half_turn hr (s := s)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    linarith [mul_lt_mul_of_pos_left hs hr]


theorem dist_nrm (x y : E3) : dist x y = ‖x - y‖ := by
 first
  | exact dist_eq_norm _ _
  | exact dist_eq_norm_sub _ _

theorem frame_coord {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (p q : ℝ) :
    ⟪p • y + q • z, x⟫ = 0 ∧ ⟪p • y + q • z, y⟫ = p ∧ ⟪p • y + q • z, z⟫ = q ∧
      ‖p • y + q • z‖ ^ 2 = p ^ 2 + q ^ 2 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 := by
 have hyx:⟪y,x⟫ = 0:=(real_inner_comm x y).trans (frame_inner_one hf)
 have hzx:⟪z,x⟫ = 0:=(real_inner_comm x z).trans (frame_inner_two hf)
 have hyz:⟪y,z⟫ = 0:=by
  have h:=hf.2 (show (1:Fin 3) ≠ 2 by decide)
  exact h
 have hzy:⟪z,y⟫ = 0:=(real_inner_comm y z).trans hyz
 have hy:‖y‖ = 1:=hf.1 1
 have hz:‖z‖ = 1:=hf.1 2
 have k:∀ u:E3,⟪p•y+q•z,u⟫ = p*⟪y,u⟫+q*⟪z,u⟫:=fun u => by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
 refine ⟨by rw [k,hyx,hzx]; ring,by rw [k,hzy,real_inner_self_eq_norm_sq,hy]; ring,
  by rw [k,hyz,real_inner_self_eq_norm_sq,hz]; ring,?_,hy,hz⟩
 rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hyz]
 simp only [norm_smul,hy,hz,mul_one,Real.norm_eq_abs,sq_abs]
 ring

theorem coord_step {v v' x x' : E3} {l rho d y : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (hlr : l * rho ≤ 1)
    (hx : ‖x‖ = 1) (hv : ‖v'‖ ≤ l) (hvv : ‖v' - v‖ ≤ d + y) (hxx : ‖x' - x‖ ≤ rho * y) :
    |⟪v, x⟫ - ⟪v', x'⟫| ≤ d + 2 * y := by
 have h1:=abs_real_inner_le_norm (v' - v) x
 rw [hx,mul_one,inner_sub_left] at h1
 have h2:=(abs_real_inner_le_norm v' (x' - x)).trans (mul_le_mul hv hxx (norm_nonneg _) hl)
 rw [inner_sub_right] at h2
 have h3:l*rho*y≤1*y:=mul_le_mul_of_nonneg_right hlr hy
 have a1:=abs_le.1 h1
 have a2:=abs_le.1 h2
 exact abs_le.2 ⟨by linarith [a1.2,a2.2],by linarith [a1.1,a2.1]⟩

theorem curve_lip {f f' : ℝ → E3} {c : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, ‖f' t‖ ≤ c)
    (x y : ℝ) : ‖f y - f x‖ ≤ c * |y - x| := by
 have h:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=f') (s:=univ)
  (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) convex_univ (mem_univ x) (mem_univ y)
 rwa [Real.norm_eq_abs] at h



theorem arc_cos (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho) {r1 r2 m : ℝ}
    (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (hmdef : m = (r1 + r2) / 2) (hle : rho * (r2 - r1) ≤ π) :
    ∀ t ∈ Icc r1 r2, Real.cos (rho * (t - m)) ≤ ⟪dirE m, dirE t⟫ := by
 intro t ht
 have hm:m∈Ioo a b:=by rw [hmdef]; exact ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
 have habs:|t-m|≤r2-r1:=by rw [hmdef]; exact abs_le.2 ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hc:=H.cos_le_inner hrho ⟨lt_of_lt_of_le h1.1 ht.1,lt_of_le_of_lt ht.2 h2.2⟩ hm
  ((mul_le_mul_of_nonneg_left habs hrho).trans hle)
 have he:cos (rho*|t-m|) = cos (rho*(t-m)):=by rw [← Real.cos_abs (rho*(t-m)),abs_mul,abs_of_nonneg hrho]
 rw [he,real_inner_comm (dirE m) (dirE t)] at hc
 exact hc

theorem arc_sin (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hrho : 0 ≤ rho) {r1 r2 m : ℝ}
    (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (h12 : r1 ≤ r2) (hmdef : m = (r1 + r2) / 2)
    (hle : rho * (r2 - r1) ≤ π) :
    2 * Real.sin (rho * ((r2 - r1) / 2)) ≤ rho * (⟪dirE m, base r2⟫ - ⟪dirE m, base r1⟫) := by
 have hcm:=arc_cos H hrho h1 h2 hmdef hle
 have hg:rho*⟪dirE m,base r1⟫-sin (rho*(r1-m))
   ≤rho*⟪dirE m,base r2⟫-sin (rho*(r2-m)) :=
  le_of_hasDerivAt_nonneg (g:=fun t => rho*⟪dirE m,base t⟫-sin (rho*(t-m)))
   (g':=fun t => rho*⟪dirE m,dirE t⟫-rho*cos (rho*(t-m))) h12
   (fun t ht => by
    have d1:HasDerivAt (fun u => rho*⟪dirE m,base u⟫) (rho*⟪dirE m,dirE t⟫) t :=
     (hasDerivAt_inner_fixed (dirE m) (H.hasDerivAt_base t ⟨lt_of_lt_of_le h1.1 ht.1,lt_of_le_of_lt ht.2 h2.2⟩)).const_mul rho
    have d2:HasDerivAt (fun u => rho*(u-m)) (rho*1) t :=
     ((hasDerivAt_id' t).sub_const m).const_mul rho
    have d3:HasDerivAt (fun u => sin (rho*(u-m)))
      (rho*cos (rho*(t-m))) t:=d2.sin.congr_deriv (by ring)
    exact d1.fun_sub d3)
   (fun t ht => sub_nonneg.2 (mul_le_mul_of_nonneg_left (hcm t ht) hrho))
 have e1:rho*(r1-m) = -(rho*((r2-r1)/2)):=by rw [hmdef]; ring
 have e2:rho*(r2-m) = rho*((r2-r1)/2):=by rw [hmdef]; ring
 rw [e1,e2,Real.sin_neg] at hg
 linarith

theorem arc_short (H : IsArc rho base dirE dirX dirS curvX curvS (Ioo a b)) (hR : 2 * h * rho ≤ 1) {r1 r2 : ℝ}
    (h1 : r1 ∈ Ioo a b) (h2 : r2 ∈ Ioo a b) (hlong : π ≤ rho * |r2 - r1|)
    (hp : ∀ t ∈ uIcc r1 r2, dist (base t) (base r1) < 4 * h) : False := by
 have hpi:0 < π:=Real.pi_pos
 have hrho:0 < rho:=by
  by_contra hn
  have h3:0≤-rho*|r2-r1|:=mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (abs_nonneg _)
  linarith
 have hne:rho ≠ 0:=hrho.ne'
 have hdiv:0 < π/rho:=div_pos hpi hrho
 have hdle:π/rho≤|r2-r1|:=by rw [div_le_iff₀ hrho,mul_comm]; exact hlong
 have hc:rho*(π/rho) = π:=by field_simp
 have key:∀ x y:ℝ,x∈Ioo a b → y∈Ioo a b → y-x = π/rho →
   dist (base y) (base x) < 4*h → False:=by
  intro x y hx hy hxy hd
  have hm:rho*(y-x) = π:=by rw [hxy]; exact hc
  have hch:=H.chord_ge hrho.le hx hy (by linarith) hm.le
  rw [hm,Real.sin_pi_div_two,← dist_nrm] at hch
  have h5:rho*dist (base y) (base x) < rho*(4*h):=mul_lt_mul_of_pos_left hd hrho
  have h6:rho*(4*h) = 2*(2*h*rho):=by ring
  linarith
 rcases le_total r1 r2 with hl | hl
 ·rw [abs_of_nonneg (sub_nonneg.2 hl)] at hdle
  exact key r1 (r1+π/rho) h1 ⟨by linarith [h1.1],by linarith [h2.2]⟩ (by ring)
   (hp _ (mem_uIcc.2 (Or.inl ⟨by linarith,by linarith⟩)))
 ·rw [abs_of_nonpos (sub_nonpos.2 hl)] at hdle
  refine key (r1-π/rho) r1 ⟨by linarith [h2.1],by linarith [h1.2]⟩ h1 (by ring) ?_
  rw [dist_comm]
  exact hp _ (mem_uIcc.2 (Or.inr ⟨by linarith,by linarith⟩))

end IsArc

namespace Edge

variable {D : Device} {rho h : ℝ} (e : Edge D rho h)

/-- Coordinates within radius `3 h / 2` of the edge (used for Lipschitz gluing). -/
def inner : Set (ℝ × ℝ × ℝ) :=
  {c | c.1 ∈ e.places ∧ c.2 ∈ e.kind.fluid ∧ c.2.1 ^ 2 + c.2.2 ^ 2 ≤ (3 / 2 * h) ^ 2 ∧ c.2.2 < e.top c.1}

end Edge

end HeatLimit
