-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The numbers of Theorem 4.1 -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real

private theorem zeta_step (k : ℝ) (hk : 0 ≤ k) :
    1 / (k + 21) ^ 3 ≤ 1 / (2 * (k + 20) * (k + 21)) - 1 / (2 * (k + 21) * (k + 22)) := by
  have h20 : k + 20 ≠ 0 := by positivity
  have h21 : k + 21 ≠ 0 := by positivity
  have h22 : k + 22 ≠ 0 := by positivity
  have e : 1 / (2 * (k + 20) * (k + 21)) - 1 / (2 * (k + 21) * (k + 22)) - 1 / (k + 21) ^ 3
      = 1 / ((k + 20) * (k + 21) ^ 3 * (k + 22)) := by
    first
      | (field_simp; ring1)
      | (field_simp; done)
  have p : 0 ≤ 1 / ((k + 20) * (k + 21) ^ 3 * (k + 22)) := by positivity
  linarith

private theorem zeta_partial (k : ℕ) :
    ∑ i ∈ Finset.range (20 + k), 1 / ((i : ℝ) + 1) ^ 3
      ≤ 1.20206 - 1 / (2 * ((k : ℝ) + 20) * ((k : ℝ) + 21)) := by
  induction k with
  | zero => norm_num [Finset.sum_range_succ]
  | succ k ih =>
    have key := zeta_step (k : ℝ) (Nat.cast_nonneg k)
    have e1 : 1 / (((20 + k : ℕ) : ℝ) + 1) ^ 3 = 1 / ((k : ℝ) + 21) ^ 3 := by
      have e : ((20 + k : ℕ) : ℝ) + 1 = (k : ℝ) + 21 := by
        push_cast
        ring
      rw [e]
    have e2 : 1 / (2 * (((k + 1 : ℕ) : ℝ) + 20) * (((k + 1 : ℕ) : ℝ) + 21))
        = 1 / (2 * ((k : ℝ) + 21) * ((k : ℝ) + 22)) := by
      have e : ((k + 1 : ℕ) : ℝ) + 20 = (k : ℝ) + 21 := by
        push_cast
        ring
      have e' : ((k + 1 : ℕ) : ℝ) + 21 = (k : ℝ) + 22 := by
        push_cast
        ring
      rw [e, e']
    have e3 : 20 + (k + 1) = (20 + k) + 1 := by omega
    rw [e3, Finset.sum_range_succ, e1, e2]
    linarith

theorem zeta_three_lt : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 < 1.2021 := by
  have h : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ≤ 1.20206 := by
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) (fun n => ?_)
    have h1 := zeta_partial n
    have h2 : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 3
        ≤ ∑ i ∈ Finset.range (20 + n), 1 / ((i : ℝ) + 1) ^ 3 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
      intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    have h3 : 0 ≤ 1 / (2 * ((n : ℝ) + 20) * ((n : ℝ) + 21)) := by positivity
    linarith
  exact h.trans_lt (by norm_num)

private theorem deriv_left (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : x ∈ Ioo 0 a) :
    HasDerivAt (fun t : ℝ => arcsin ((2 * t - a) / a)) (1 / √(x * |x - a|)) x := by
  have hx0 : 0 < x := hx.1
  have hxa : x < a := hx.2
  have ha' : a ≠ 0 := ha.ne'
  have hne1 : (2 * x - a) / a ≠ -1 := by
    intro h
    rw [div_eq_iff ha'] at h
    linarith
  have hne2 : (2 * x - a) / a ≠ 1 := by
    intro h
    rw [div_eq_iff ha'] at h
    linarith
  have hin : HasDerivAt (fun t : ℝ => (2 * t - a) / a) (2 * 1 / a) x := by
    have h := (((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const a).div_const a
    exact h
  have hcomp : HasDerivAt (fun t : ℝ => arcsin ((2 * t - a) / a))
      (1 / √(1 - ((2 * x - a) / a) ^ 2) * (2 * 1 / a)) x := by
    have h := HasDerivAt.comp x (Real.hasDerivAt_arcsin hne1 hne2) hin
    exact h
  have hp : 0 < x * (a - x) := mul_pos hx0 (by linarith)
  have habs : |x - a| = a - x := by
    rw [abs_of_neg (by linarith)]
    ring
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha'
  have hs : √(1 - ((2 * x - a) / a) ^ 2) = 2 * √(x * (a - x)) / a := by
    have e : 1 - ((2 * x - a) / a) ^ 2 = (2 * √(x * (a - x)) / a) ^ 2 := by
      have e1 : (2 * √(x * (a - x)) / a) ^ 2 = 4 * (x * (a - x)) / a ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
        norm_num
      rw [e1, div_pow, eq_div_iff ha2, sub_mul, div_mul_cancel₀ _ ha2]
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  refine hcomp.congr_deriv ?_
  rw [habs, hs]
  have hr : 0 < √(x * (a - x)) := Real.sqrt_pos.2 hp
  generalize √(x * (a - x)) = r at hr ⊢
  have hr' : r ≠ 0 := hr.ne'
  first
    | (field_simp; done)
    | (field_simp; ring1)

private theorem algebra_right (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    2 * ((1 / (2 * p) + 1 / (2 * q)) / (p + q)) = 1 / (p * q) := by
  have hp' : p ≠ 0 := hp.ne'
  have hq' : q ≠ 0 := hq.ne'
  have hpq : p + q ≠ 0 := (add_pos hp hq).ne'
  have e : 1 / (2 * p) + 1 / (2 * q) = (p + q) * (1 / (2 * (p * q))) := by
    first
      | (field_simp; ring1)
      | (field_simp; done)
  rw [e, mul_div_assoc, mul_div_left_comm, div_self hpq]
  first
    | (field_simp; done)
    | (field_simp; ring1)

private theorem deriv_right (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : a < x) :
    HasDerivAt (fun t : ℝ => 2 * log (√t + √(t - a))) (1 / √(x * |x - a|)) x := by
  have hx0 : 0 < x := ha.trans hx
  have hxa : 0 < x - a := sub_pos.2 hx
  have hp : 0 < √x := Real.sqrt_pos.2 hx0
  have hq : 0 < √(x - a) := Real.sqrt_pos.2 hxa
  have h1 : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have h2 : HasDerivAt (fun t : ℝ => √(t - a)) (1 / (2 * √(x - a))) x := by
    have h := ((hasDerivAt_id' x).sub_const a).sqrt hxa.ne'
    exact h
  have hadd : HasDerivAt (fun t : ℝ => √t + √(t - a))
      (1 / (2 * √x) + 1 / (2 * √(x - a))) x := by
    have h := h1.add h2
    exact h
  have h3 : HasDerivAt (fun t : ℝ => 2 * log (√t + √(t - a)))
      (2 * ((1 / (2 * √x) + 1 / (2 * √(x - a))) / (√x + √(x - a)))) x := by
    have h := (hadd.log (add_pos hp hq).ne').const_mul (2 : ℝ)
    exact h
  refine h3.congr_deriv ?_
  rw [abs_of_pos hxa, Real.sqrt_mul hx0.le]
  exact algebra_right _ _ hp hq

private theorem seg_left (a : ℝ) (ha : 0 < a) :
    IntervalIntegrable (fun tau : ℝ ↦ 1 / √(tau * |tau - a|)) volume 0 a ∧
    ∫ tau in (0 : ℝ)..a, 1 / √(tau * |tau - a|) = π := by
  have hc : ContinuousOn (fun t : ℝ => arcsin ((2 * t - a) / a)) (Icc 0 a) := by
    have h0 : Continuous (fun t : ℝ => (2 * t - a) / a) :=
      ((continuous_const.mul continuous_id).sub continuous_const).div_const a
    exact (Real.continuous_arcsin.comp h0).continuousOn
  have hd := deriv_left a ha
  have hn : ∀ x ∈ Ioo 0 a, 0 ≤ 1 / √(x * |x - a|) := fun x _ => by positivity
  have hi : IntervalIntegrable (fun tau : ℝ ↦ 1 / √(tau * |tau - a|)) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hc hd hi
  have e1 : (2 * a - a) / a = 1 := by
    rw [div_eq_iff ha.ne']
    ring
  have e2 : (2 * 0 - a) / a = -1 := by
    rw [div_eq_iff ha.ne']
    ring
  refine ⟨hi, h.trans ?_⟩
  simp only [e1, e2, Real.arcsin_one, Real.arcsin_neg_one]
  ring

private theorem seg_right (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (fun tau : ℝ ↦ 1 / √(tau * |tau - a|)) volume a 1 ∧
    ∫ tau in a..(1 : ℝ), 1 / √(tau * |tau - a|)
      = 2 * log (√1 + √(1 - a)) - 2 * log (√a + √(a - a)) := by
  have hc : ContinuousOn (fun t : ℝ => 2 * log (√t + √(t - a))) (Icc a 1) := by
    have h0 : Continuous (fun t : ℝ => √t + √(t - a)) :=
      Real.continuous_sqrt.add (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))
    refine continuousOn_const.mul (h0.continuousOn.log ?_)
    intro t ht
    have ht0 : 0 < √t := Real.sqrt_pos.2 (lt_of_lt_of_le ha ht.1)
    exact (add_pos_of_pos_of_nonneg ht0 (Real.sqrt_nonneg _)).ne'
  have hd : ∀ x ∈ Ioo a 1, HasDerivAt (fun t : ℝ => 2 * log (√t + √(t - a)))
      (1 / √(x * |x - a|)) x := fun x hx => deriv_right a ha x hx.1
  have hn : ∀ x ∈ Ioo a 1, 0 ≤ 1 / √(x * |x - a|) := fun x _ => by positivity
  have hi : IntervalIntegrable (fun tau : ℝ ↦ 1 / √(tau * |tau - a|)) volume a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1.le hc hd hi
  exact ⟨hi, h⟩

/-- The factor `𝒯 / γ = π + 2 artanh γ` of the thin plate, written with the logarithm. -/
theorem integral_segments (gam : ℝ) (h0 : 0 < gam) (h1 : gam < 1) :
    IntegrableOn (fun tau : ℝ ↦ 1 / √(tau * |tau - (1 - gam ^ 2)|)) (Ioo 0 1) ∧
    ∫ tau in Ioo (0 : ℝ) 1, 1 / √(tau * |tau - (1 - gam ^ 2)|) = π + log ((1 + gam) / (1 - gam)) := by
  have ha0 : 0 < 1 - gam ^ 2 := by nlinarith
  have ha1 : 1 - gam ^ 2 < 1 := by
    have := pow_pos h0 2
    linarith
  obtain ⟨i1, e1⟩ := seg_left (1 - gam ^ 2) ha0
  obtain ⟨i2, e2⟩ := seg_right (1 - gam ^ 2) ha0 ha1
  have i := i1.trans i2
  have hsum := intervalIntegral.integral_add_adjacent_intervals i1 i2
  constructor
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).1 i).mono_set
      Ioo_subset_Ioc_self
  · have t1 : ∫ tau in Ioo (0 : ℝ) 1, 1 / √(tau * |tau - (1 - gam ^ 2)|)
        = ∫ tau in (0 : ℝ)..1, 1 / √(tau * |tau - (1 - gam ^ 2)|) := by
      rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo]
    refine t1.trans (hsum.symm.trans ?_)
    rw [e1, e2]
    have s1 : √(1 - (1 - gam ^ 2)) = gam := by
      have e : 1 - (1 - gam ^ 2) = gam ^ 2 := by ring
      rw [e, Real.sqrt_sq h0.le]
    have s2 : log (√(1 - gam ^ 2) + √(1 - gam ^ 2 - (1 - gam ^ 2)))
        = (log (1 - gam) + log (1 + gam)) / 2 := by
      have e : 1 - gam ^ 2 = (1 - gam) * (1 + gam) := by ring
      have hm : (1 : ℝ) - gam ≠ 0 := by linarith
      have hp : (1 : ℝ) + gam ≠ 0 := by linarith
      rw [sub_self (1 - gam ^ 2), Real.sqrt_zero, add_zero, Real.log_sqrt ha0.le, e,
        Real.log_mul hm hp]
    have s3 : log ((1 + gam) / (1 - gam)) = log (1 + gam) - log (1 - gam) := by
      have hm : (1 : ℝ) - gam ≠ 0 := by linarith
      have hp : (1 : ℝ) + gam ≠ 0 := by linarith
      exact Real.log_div hp hm
    rw [s1, s2, s3, Real.sqrt_one]
    ring

private theorem angle_sq_aux (c : ℝ) :
    ∫ b in (-(π / 2))..(π / 2), (sin b ^ 2 + cos b ^ 2 * c) ^ 2
      = 3 * π / 8 * (1 + c ^ 2) + π / 4 * c := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun b : ℝ => (3 / 8 + c / 4 + 3 * c ^ 2 / 8) * b
        + (-3 / 8 + c / 4 + 3 * c ^ 2 / 8) * (sin b * cos b)
        + (-1 / 4) * (sin b * (sin b * (sin b * cos b)))
        + (-c / 2 + c ^ 2 / 4) * (cos b * (cos b * (sin b * cos b))))
      ((sin x ^ 2 + cos x ^ 2 * c) ^ 2) x := by
    intro x
    have hs : HasDerivAt sin (cos x) x := Real.hasDerivAt_sin x
    have hk : HasDerivAt cos (-sin x) x := Real.hasDerivAt_cos x
    have h1 : HasDerivAt (fun b : ℝ => sin b * cos b)
        (cos x * cos x + sin x * (-sin x)) x := by
      have h := hs.mul hk
      exact h
    have h2a : HasDerivAt (fun b : ℝ => sin b * (sin b * cos b))
        (cos x * (sin x * cos x) + sin x * (cos x * cos x + sin x * (-sin x))) x := by
      have h := hs.mul h1
      exact h
    have h2 : HasDerivAt (fun b : ℝ => sin b * (sin b * (sin b * cos b)))
        (cos x * (sin x * (sin x * cos x))
          + sin x * (cos x * (sin x * cos x) + sin x * (cos x * cos x + sin x * (-sin x)))) x := by
      have h := hs.mul h2a
      exact h
    have h3a : HasDerivAt (fun b : ℝ => cos b * (sin b * cos b))
        ((-sin x) * (sin x * cos x) + cos x * (cos x * cos x + sin x * (-sin x))) x := by
      have h := hk.mul h1
      exact h
    have h3 : HasDerivAt (fun b : ℝ => cos b * (cos b * (sin b * cos b)))
        ((-sin x) * (cos x * (sin x * cos x))
          + cos x * ((-sin x) * (sin x * cos x)
            + cos x * (cos x * cos x + sin x * (-sin x)))) x := by
      have h := hk.mul h3a
      exact h
    have hF : HasDerivAt
      (fun b : ℝ => (3 / 8 + c / 4 + 3 * c ^ 2 / 8) * b
        + (-3 / 8 + c / 4 + 3 * c ^ 2 / 8) * (sin b * cos b)
        + (-1 / 4) * (sin b * (sin b * (sin b * cos b)))
        + (-c / 2 + c ^ 2 / 4) * (cos b * (cos b * (sin b * cos b))))
      ((3 / 8 + c / 4 + 3 * c ^ 2 / 8) * 1
        + (-3 / 8 + c / 4 + 3 * c ^ 2 / 8) * (cos x * cos x + sin x * (-sin x))
        + (-1 / 4) * (cos x * (sin x * (sin x * cos x))
          + sin x * (cos x * (sin x * cos x) + sin x * (cos x * cos x + sin x * (-sin x))))
        + (-c / 2 + c ^ 2 / 4) * ((-sin x) * (cos x * (sin x * cos x))
          + cos x * ((-sin x) * (sin x * cos x)
            + cos x * (cos x * cos x + sin x * (-sin x))))) x := by
      have h := ((((hasDerivAt_id' x).const_mul (3 / 8 + c / 4 + 3 * c ^ 2 / 8)).add
        (h1.const_mul (-3 / 8 + c / 4 + 3 * c ^ 2 / 8))).add
        (h2.const_mul (-1 / 4 : ℝ))).add (h3.const_mul (-c / 2 + c ^ 2 / 4))
      exact h
    refine hF.congr_deriv ?_
    have hsc : sin x ^ 2 + cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    linear_combination (-((3 / 8 + 3 / 4 * sin x ^ 2) + 2 * c * (1 / 8 + cos x ^ 2 / 4)
      + c ^ 2 * (3 / 8 + 3 / 4 * cos x ^ 2))) * hsc
  have hcont : Continuous (fun b : ℝ => (sin b ^ 2 + cos b ^ 2 * c) ^ 2) :=
    ((Real.continuous_sin.pow 2).add ((Real.continuous_cos.pow 2).mul continuous_const)).pow 2
  have hi : IntervalIntegrable (fun b : ℝ => (sin b ^ 2 + cos b ^ 2 * c) ^ 2) volume
      (-(π / 2)) (π / 2) := hcont.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  refine h.trans ?_
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private theorem angle_aux (c : ℝ) :
    ∫ b in (-(π / 2))..(π / 2), (sin b ^ 2 + cos b ^ 2 * c) = π / 2 * (1 + c) := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun b : ℝ => ((1 + c) / 2) * b + ((c - 1) / 2) * (sin b * cos b))
      (sin x ^ 2 + cos x ^ 2 * c) x := by
    intro x
    have hs : HasDerivAt sin (cos x) x := Real.hasDerivAt_sin x
    have hk : HasDerivAt cos (-sin x) x := Real.hasDerivAt_cos x
    have h1 : HasDerivAt (fun b : ℝ => sin b * cos b)
        (cos x * cos x + sin x * (-sin x)) x := by
      have h := hs.mul hk
      exact h
    have hF : HasDerivAt
        (fun b : ℝ => ((1 + c) / 2) * b + ((c - 1) / 2) * (sin b * cos b))
        (((1 + c) / 2) * 1 + ((c - 1) / 2) * (cos x * cos x + sin x * (-sin x))) x := by
      have h := ((hasDerivAt_id' x).const_mul ((1 + c) / 2)).add (h1.const_mul ((c - 1) / 2))
      exact h
    refine hF.congr_deriv ?_
    have hsc : sin x ^ 2 + cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    linear_combination (-((1 + c) / 2)) * hsc
  have hcont : Continuous (fun b : ℝ => sin b ^ 2 + cos b ^ 2 * c) :=
    (Real.continuous_sin.pow 2).add ((Real.continuous_cos.pow 2).mul continuous_const)
  have hi : IntervalIntegrable (fun b : ℝ => sin b ^ 2 + cos b ^ 2 * c) volume
      (-(π / 2)) (π / 2) := hcont.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  refine h.trans ?_
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- `Θ = (3π/8)(1 + γ⁻⁴) + (π/4) γ⁻²`. -/
theorem integral_angle_sq (gam : ℝ) (h0 : 0 < gam) :
    ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) ^ 2
      = 3 * π / 8 * (1 + 1 / gam ^ 4) + π / 4 / gam ^ 2 := by
  have hg : gam ≠ 0 := h0.ne'
  have e : ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) ^ 2
      = ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 * (gam ^ 2)⁻¹) ^ 2 := by
    refine intervalIntegral.integral_congr (fun b _ => ?_)
    simp only [div_eq_mul_inv]
  rw [e, angle_sq_aux]
  first
    | ring1
    | (field_simp; done)
    | (field_simp; ring1)

theorem integral_angle (gam : ℝ) (h0 : 0 < gam) :
    ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) = π / 2 * (1 + 1 / gam ^ 2) := by
  have e : ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2)
      = ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 * (gam ^ 2)⁻¹) := by
    refine intervalIntegral.integral_congr (fun b _ => ?_)
    simp only [div_eq_mul_inv]
  rw [e, angle_aux, one_div]

/-- Rims and square edges: `c₁ = 0.60`. -/
theorem rim_c1 : 2 * (2 / 3 * log 2 - 1 / 6) ≤ 0.60 := by
  have h := Real.log_two_lt_d9
  first
    | linarith
    | (norm_num at h ⊢; linarith)

private theorem pi_sq_lt : π ^ 2 < 9.8697 := by
  have h := Real.pi_lt_d6
  have h0 := Real.pi_pos
  have h1 : π ^ 2 ≤ 3.141593 ^ 2 := pow_le_pow_left₀ h0.le h.le 2
  exact h1.trans_lt (by norm_num)

/-- Rims: `c₂ = 1.18`. -/
theorem rim_c2 : 4 * √(2 * (π ^ 2 / 12 - log 2) / 3) ≤ 1.18 := by
  have h1 := pi_sq_lt
  have h2 := Real.log_two_gt_d9
  have h : √(2 * (π ^ 2 / 12 - log 2) / 3) ≤ 0.295 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have e : (0.087 : ℝ) ≤ 0.295 ^ 2 := by norm_num
    refine le_trans ?_ e
    linarith
  linarith

/-- Square edges: `c₂ = 1.44`. -/
theorem square_c2 : 4 * √(π ^ 2 / 12 - log 2) ≤ 1.44 := by
  have h1 := pi_sq_lt
  have h2 := Real.log_two_gt_d9
  have h : √(π ^ 2 / 12 - log 2) ≤ 0.36 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have e : (0.1295 : ℝ) ≤ 0.36 ^ 2 := by norm_num
    refine le_trans ?_ e
    linarith
  linarith

/-- Thin plates: `c₁ = 1.21` at `γ = 0.473`. -/
theorem plate_c1 : π / 2 * (2 / 3 * log 2 - 1 / 6) * (0.473 + 1 / 0.473) ≤ 1.21 := by
  have h1 := Real.pi_lt_d6
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_two_gt_d9
  have hp : π / 2 ≤ 1.5708 := by linarith
  have hu : 2 / 3 * log 2 - 1 / 6 ≤ 0.2955 := by linarith
  have hu0 : 0 ≤ 2 / 3 * log 2 - 1 / 6 := by linarith
  have hK : (0.473 + 1 / 0.473 : ℝ) ≤ 2.5872 := by norm_num
  have hK0 : (0 : ℝ) ≤ 0.473 + 1 / 0.473 := by norm_num
  have hA : π / 2 * (2 / 3 * log 2 - 1 / 6) ≤ 1.5708 * 0.2955 :=
    mul_le_mul hp hu hu0 (by norm_num)
  have hB : π / 2 * (2 / 3 * log 2 - 1 / 6) * (0.473 + 1 / 0.473) ≤ 1.5708 * 0.2955 * 2.5872 :=
    mul_le_mul hA hK hK0 (by norm_num)
  exact hB.trans (by norm_num)

private theorem log_ratio_le : log ((1 + 0.473) / (1 - 0.473)) ≤ 1.0282 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (1.0141 : ℝ) ≤ Real.exp 0.0141 :=
    le_trans (by norm_num) (Real.add_one_le_exp (0.0141 : ℝ))
  have e : Real.exp (1.0282 : ℝ) = Real.exp 1 * (Real.exp 0.0141 * Real.exp 0.0141) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h3 : (1.0141 * 1.0141 : ℝ) ≤ Real.exp 0.0141 * Real.exp 0.0141 :=
    mul_le_mul h2 h2 (by norm_num) (Real.exp_pos _).le
  have h4 : (2.7182818283 * (1.0141 * 1.0141) : ℝ)
      ≤ Real.exp 1 * (Real.exp 0.0141 * Real.exp 0.0141) :=
    mul_le_mul h1.le h3 (by norm_num) (Real.exp_pos _).le
  rw [e]
  exact le_trans (by norm_num) h4

private theorem theta_le :
    3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2 ≤ 28.2249 := by
  have e : 3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2
      = π * (3 / 8 * (1 + 1 / 0.473 ^ 4) + 1 / 4 / 0.473 ^ 2) := by ring
  have hK : (3 / 8 * (1 + 1 / 0.473 ^ 4) + 1 / 4 / 0.473 ^ 2 : ℝ) ≤ 8.98424 := by norm_num
  have hK0 : (0 : ℝ) ≤ 3 / 8 * (1 + 1 / 0.473 ^ 4) + 1 / 4 / 0.473 ^ 2 := by norm_num
  have h : π * (3 / 8 * (1 + 1 / 0.473 ^ 4) + 1 / 4 / 0.473 ^ 2) ≤ 3.141593 * 8.98424 :=
    mul_le_mul Real.pi_lt_d6.le hK hK0 (by norm_num)
  rw [e]
  exact h.trans (by norm_num)

/-- Thin plates: `c₂ = 7.6` at `γ = 0.473`. -/
theorem plate_c2 :
    4 / √3 * √(0.473 * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
        (3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2)) *
      (0.473 * (π + log ((1 + 0.473) / (1 - 0.473)))) ≤ 7.6 := by
  have hz := zeta_three_lt
  have hl := Real.log_two_gt_d9
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hT := theta_le
  have hT0 : 0 ≤ 3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2 := by positivity
  have hlog := log_ratio_le
  have hlog0 : 0 ≤ log ((1 + 0.473) / (1 - 0.473)) := Real.log_nonneg (by norm_num)
  have ha : 0.473 * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) ≤ 0.473 * 0.20843 := by
    linarith
  have hX : 0.473 * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
      (3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2) ≤ 0.473 * 0.20843 * 28.2249 :=
    mul_le_mul ha hT hT0 (by norm_num)
  have hsq : √(0.473 * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
      (3 * π / 8 * (1 + 1 / 0.473 ^ 4) + π / 4 / 0.473 ^ 2)) ≤ 1.6682 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, hX.trans (by norm_num)⟩
  have h3 : (1.73205 : ℝ) ≤ √3 := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  have h4 : 4 / √3 ≤ 2.30942 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hB : 0.473 * (π + log ((1 + 0.473) / (1 - 0.473))) ≤ 1.9724 := by linarith
  have hB0 : 0 ≤ 0.473 * (π + log ((1 + 0.473) / (1 - 0.473))) :=
    mul_nonneg (by norm_num) (by linarith)
  have hA := mul_le_mul h4 hsq (Real.sqrt_nonneg _) (by norm_num)
  have hAB := mul_le_mul hA hB hB0 (by norm_num)
  exact hAB.trans (by norm_num)

end HeatLimit
