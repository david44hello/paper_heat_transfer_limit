-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Tactic

/-! # The closed forms of Appendix A -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real

/-! ### Elementary facts on `tanh` -/

private lemma sech_sq (z : ℝ) : 1 / Real.cosh z ^ 2 = 1 - Real.tanh z ^ 2 := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h := Real.cosh_sq z
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 hc)]
  linarith

private lemma div_c2 (a z : ℝ) : a / Real.cosh z ^ 2 = a * (1 - Real.tanh z ^ 2) := by
  rw [← sech_sq z]; ring

private lemma div_c4 (a z : ℝ) : a / Real.cosh z ^ 4 = a * (1 - Real.tanh z ^ 2) ^ 2 := by
  rw [← sech_sq z]; ring

private lemma tanh_hasDerivAt (z : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext fun x => Real.tanh_eq_sinh_div_cosh x
  have h2 : HasDerivAt Real.tanh
      ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z := by
    rw [e]; exact h
  refine h2.congr_deriv ?_
  rw [← sech_sq z]
  congr 1
  have h3 := Real.cosh_sq z
  linarith [sq (Real.cosh z), sq (Real.sinh z)]

private lemma u_pos (z : ℝ) : 0 < 1 - Real.tanh z := by
  linarith [Real.tanh_lt_one z]

private lemma one_add_pos (z : ℝ) : 0 < 1 + Real.tanh z := by
  linarith [Real.neg_one_lt_tanh z]

private lemma one_sub_tanh (z : ℝ) : 1 - Real.tanh z = 2 / (Real.exp (2 * z) + 1) := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hp : 0 < Real.exp (2 * z) + 1 := by linarith [Real.exp_pos (2 * z)]
  have ht : Real.tanh z * Real.cosh z = Real.sinh z := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_mul_cancel₀ _ hc
  have hE : Real.exp (2 * z) = Real.exp z * Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd : Real.cosh z - Real.sinh z = Real.exp (-z) := Real.cosh_sub_sinh z
  have hs : Real.cosh z = (Real.exp z + Real.exp (-z)) / 2 := Real.cosh_eq z
  rw [eq_div_iff hp.ne']
  apply mul_left_cancel₀ hc
  calc Real.cosh z * ((1 - Real.tanh z) * (Real.exp (2 * z) + 1))
      = (Real.cosh z - Real.tanh z * Real.cosh z) * (Real.exp (2 * z) + 1) := by ring
    _ = Real.exp (-z) * (Real.exp z * Real.exp z + 1) := by rw [ht, hd, hE]
    _ = (Real.exp (-z) * Real.exp z) * Real.exp z + Real.exp (-z) := by ring
    _ = Real.exp z + Real.exp (-z) := by rw [hinv, one_mul]
    _ = Real.cosh z * 2 := by rw [hs]; ring

private lemma u_le {z : ℝ} (hz : 0 ≤ z) : 1 - Real.tanh z ≤ 2 * Real.exp (-z) := by
  have hp : 0 < Real.exp (2 * z) + 1 := by linarith [Real.exp_pos (2 * z)]
  have h : Real.exp (-z) * Real.exp (2 * z) = Real.exp z := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 ≤ Real.exp z := Real.one_le_exp hz
  have h2 := Real.exp_pos (-z)
  rw [one_sub_tanh, div_le_iff₀ hp]
  calc (2 : ℝ) ≤ 2 * Real.exp z + 2 * Real.exp (-z) := by linarith
    _ = 2 * (Real.exp (-z) * Real.exp (2 * z)) + 2 * Real.exp (-z) := by rw [h]
    _ = 2 * Real.exp (-z) * (Real.exp (2 * z) + 1) := by ring

/-! ### Limits at infinity -/

private lemma tendsto_pow_u (n : ℕ) :
    Filter.Tendsto (fun z : ℝ => z ^ n * (1 - Real.tanh z)) Filter.atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
    exact mul_nonneg (pow_nonneg hz n) (u_pos z).le
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
    calc z ^ n * (1 - Real.tanh z) ≤ z ^ n * (2 * Real.exp (-z)) :=
          mul_le_mul_of_nonneg_left (u_le hz) (pow_nonneg hz n)
      _ = 2 * (z ^ n * Real.exp (-z)) := by ring

private lemma tendsto_tanh : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun z : ℝ => 1 - z ^ 0 * (1 - Real.tanh z)) Filter.atTop
      (nhds (1 - 0)) := tendsto_const_nhds.sub (tendsto_pow_u 0)
  rw [sub_zero] at h
  exact h.congr fun z => by ring

private lemma tendsto_one_add : Filter.Tendsto (fun z : ℝ => 1 + Real.tanh z) Filter.atTop
    (nhds (1 + 1)) := tendsto_const_nhds.add tendsto_tanh

private lemma tendsto_L : Filter.Tendsto (fun z : ℝ => Real.log (1 + Real.tanh z)) Filter.atTop
    (nhds (Real.log 2)) := by
  have h := tendsto_one_add
  have e : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e] at h
  exact h.log two_ne_zero

private lemma tendsto_pow_A (n : ℕ) :
    Filter.Tendsto (fun z : ℝ => z ^ n *
      (Real.tanh z - Real.tanh z * Real.tanh z * Real.tanh z / 3 - 2 / 3))
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun z : ℝ => 1 - Real.tanh z) Filter.atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub tendsto_tanh
  have h : Filter.Tendsto (fun z : ℝ => z ^ n * (1 - Real.tanh z) *
      (-(1 - Real.tanh z) + (1 - Real.tanh z) * (1 - Real.tanh z) / 3)) Filter.atTop
      (nhds (0 * (-(1 - 1) + (1 - 1) * (1 - 1) / 3))) :=
    (tendsto_pow_u n).mul (hu.neg.add ((hu.mul hu).div_const 3))
  rw [zero_mul] at h
  exact h.congr fun z => by ring

/-! ### Derivatives -/

private lemma hasDerivAt_L (z : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (1 + Real.tanh y)) (1 - Real.tanh z) z := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.tanh y) (1 - Real.tanh z ^ 2) z := by
    have h := (tanh_hasDerivAt z).const_add 1
    exact h
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + Real.tanh y))
      ((1 - Real.tanh z ^ 2) / (1 + Real.tanh z)) z := by
    have h := h1.log (one_add_pos z).ne'
    exact h
  refine h2.congr_deriv ?_
  rw [div_eq_iff (one_add_pos z).ne']
  ring

private lemma hasDerivAt_G2 (z : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (1 + Real.tanh y) - y * (1 - Real.tanh y))
      (z / Real.cosh z ^ 2) z := by
  have h0 : HasDerivAt (fun y : ℝ => 1 - Real.tanh y) (-(1 - Real.tanh z ^ 2)) z := by
    have h := (tanh_hasDerivAt z).const_sub 1
    exact h
  have h1 : HasDerivAt (fun y : ℝ => y * (1 - Real.tanh y))
      (1 * (1 - Real.tanh z) + z * (-(1 - Real.tanh z ^ 2))) z := by
    have h := (hasDerivAt_id' z).mul h0
    exact h
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + Real.tanh y) - y * (1 - Real.tanh y))
      ((1 - Real.tanh z) - (1 * (1 - Real.tanh z) + z * (-(1 - Real.tanh z ^ 2)))) z := by
    have h := (hasDerivAt_L z).sub h1
    exact h
  refine h2.congr_deriv ?_
  rw [div_c2 z z]
  ring

private lemma hasDerivAt_TT (z : ℝ) :
    HasDerivAt (fun y : ℝ => Real.tanh y * Real.tanh y)
      ((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) z := by
  have h := (tanh_hasDerivAt z).mul (tanh_hasDerivAt z)
  exact h

private lemma hasDerivAt_A (z : ℝ) :
    HasDerivAt (fun y : ℝ => Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
      ((1 - Real.tanh z ^ 2) ^ 2) z := by
  have h1 : HasDerivAt (fun y : ℝ => Real.tanh y * Real.tanh y * Real.tanh y)
      (((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) * Real.tanh z
        + Real.tanh z * Real.tanh z * (1 - Real.tanh z ^ 2)) z := by
    have h := (hasDerivAt_TT z).mul (tanh_hasDerivAt z)
    exact h
  have h2 : HasDerivAt
      (fun y : ℝ => Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3)
      ((1 - Real.tanh z ^ 2) -
      (((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) * Real.tanh z
        + Real.tanh z * Real.tanh z * (1 - Real.tanh z ^ 2)) / 3) z := by
    have h := (tanh_hasDerivAt z).sub (h1.div_const 3)
    exact h
  have h3 : HasDerivAt
      (fun y : ℝ => Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
      ((1 - Real.tanh z ^ 2) -
      (((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) * Real.tanh z
        + Real.tanh z * Real.tanh z * (1 - Real.tanh z ^ 2)) / 3) z := by
    have h := h2.sub_const (2 / 3)
    exact h
  refine h3.congr_deriv ?_
  ring

private lemma hasDerivAt_P (z : ℝ) :
    HasDerivAt (fun y : ℝ =>
      y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + 2 / 3 * Real.log (1 + Real.tanh y) - Real.tanh y * Real.tanh y / 6)
      (z / Real.cosh z ^ 4) z := by
  have h1 : HasDerivAt (fun y : ℝ =>
      y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3))
      (1 * (Real.tanh z - Real.tanh z * Real.tanh z * Real.tanh z / 3 - 2 / 3)
        + z * (1 - Real.tanh z ^ 2) ^ 2) z := by
    have h := (hasDerivAt_id' z).mul (hasDerivAt_A z)
    exact h
  have h2 : HasDerivAt (fun y : ℝ => 2 / 3 * Real.log (1 + Real.tanh y))
      (2 / 3 * (1 - Real.tanh z)) z := by
    have h := (hasDerivAt_L z).const_mul (2 / 3)
    exact h
  have h3 : HasDerivAt (fun y : ℝ => Real.tanh y * Real.tanh y / 6)
      (((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) / 6) z := by
    have h := (hasDerivAt_TT z).div_const 6
    exact h
  have h4 : HasDerivAt (fun y : ℝ =>
      y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + 2 / 3 * Real.log (1 + Real.tanh y) - Real.tanh y * Real.tanh y / 6)
      (1 * (Real.tanh z - Real.tanh z * Real.tanh z * Real.tanh z / 3 - 2 / 3)
        + z * (1 - Real.tanh z ^ 2) ^ 2 + 2 / 3 * (1 - Real.tanh z)
        - ((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)) / 6) z := by
    have h := (h1.add h2).sub h3
    exact h
  refine h4.congr_deriv ?_
  rw [div_c4 z z]
  ring

private lemma hasDerivAt_Q (z : ℝ) :
    HasDerivAt (fun y : ℝ =>
      y * y * y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + y * y * (1 - Real.tanh y * Real.tanh y) / 2)
      (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)) + z / Real.cosh z ^ 2) z := by
  have hz2 : HasDerivAt (fun y : ℝ => y * y) (1 * z + z * 1) z := by
    have h := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
    exact h
  have hz3 : HasDerivAt (fun y : ℝ => y * y * y) ((1 * z + z * 1) * z + z * z * 1) z := by
    have h := hz2.mul (hasDerivAt_id' z)
    exact h
  have hB : HasDerivAt (fun y : ℝ => 1 - Real.tanh y * Real.tanh y)
      (-((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2))) z := by
    have h := (hasDerivAt_TT z).const_sub 1
    exact h
  have h1 : HasDerivAt (fun y : ℝ =>
      y * y * y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3))
      (((1 * z + z * 1) * z + z * z * 1) *
        (Real.tanh z - Real.tanh z * Real.tanh z * Real.tanh z / 3 - 2 / 3)
        + z * z * z * (1 - Real.tanh z ^ 2) ^ 2) z := by
    have h := hz3.mul (hasDerivAt_A z)
    exact h
  have h2 : HasDerivAt (fun y : ℝ => y * y * (1 - Real.tanh y * Real.tanh y))
      ((1 * z + z * 1) * (1 - Real.tanh z * Real.tanh z) + z * z *
        (-((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)))) z := by
    have h := hz2.mul hB
    exact h
  have h3 : HasDerivAt (fun y : ℝ => y * y * (1 - Real.tanh y * Real.tanh y) / 2)
      (((1 * z + z * 1) * (1 - Real.tanh z * Real.tanh z) + z * z *
        (-((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)))) / 2)
        z := by
    have h := h2.div_const 2
    exact h
  have h4 : HasDerivAt (fun y : ℝ =>
      y * y * y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + y * y * (1 - Real.tanh y * Real.tanh y) / 2)
      (((1 * z + z * 1) * z + z * z * 1) *
        (Real.tanh z - Real.tanh z * Real.tanh z * Real.tanh z / 3 - 2 / 3)
        + z * z * z * (1 - Real.tanh z ^ 2) ^ 2
        + ((1 * z + z * 1) * (1 - Real.tanh z * Real.tanh z) + z * z *
        (-((1 - Real.tanh z ^ 2) * Real.tanh z + Real.tanh z * (1 - Real.tanh z ^ 2)))) / 2)
        z := by
    have h := h1.add h3
    exact h
  refine h4.congr_deriv ?_
  rw [div_c4 (z ^ 3) z, div_c2 z z]
  ring

/-! ### The Bose and Fermi integrals -/

private lemma rpow_aux (x : ℝ) (k : ℕ) : x ^ ((k : ℝ) + 1) = x ^ (k + 1) := by
  have h := Real.rpow_natCast x (k + 1)
  rw [Nat.cast_add, Nat.cast_one] at h
  exact h

private lemma bose_term (k n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ z in Ioi (0 : ℝ), z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)) =
      (Nat.factorial k : ℝ) / c ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (k + 1)) := by
  have hr : 0 < c * ((n : ℝ) + 1) := by positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial, rpow_aux] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  refine h.trans ?_
  have key : ∀ A B F : ℝ, 1 / (A * B) * F = F / A * (1 / B) := by
    intro A B F
    rw [one_div, mul_inv]; ring
  rw [div_pow, one_pow, mul_pow]
  exact key _ _ _

private lemma summable_aux (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (k + 1)) := by
  have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (k + 1)) :=
    Real.summable_one_div_nat_pow.2 (by omega)
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (k + 1)) 1).2 h0
  refine h.congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one]

private lemma bose_point (k : ℕ) {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    ∑' n : ℕ, z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)) =
      z ^ k / (Real.exp (c * z) - 1) := by
  have hcz : 0 < c * z := mul_pos hc hz
  have hx : Real.exp (-(c * z)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hE : Real.exp (c * z) ≠ 0 := Real.exp_ne_zero _
  have ht : ∀ n : ℕ, z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)) =
      z ^ k * Real.exp (-(c * z)) * Real.exp (-(c * z)) ^ n := by
    intro n
    have h1 : Real.exp (-(c * ((n : ℝ) + 1) * z)) =
        Real.exp (-(c * z)) * Real.exp (-(c * z)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h1]
    exact (mul_assoc _ _ _).symm
  have alg : ∀ E : ℝ, E ≠ 0 → E⁻¹ * (1 - E⁻¹)⁻¹ = (E - 1)⁻¹ := by
    intro E h0
    rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ h0]
  calc ∑' n : ℕ, z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z))
      = ∑' n : ℕ, z ^ k * Real.exp (-(c * z)) * Real.exp (-(c * z)) ^ n := tsum_congr ht
    _ = z ^ k * Real.exp (-(c * z)) * (1 - Real.exp (-(c * z)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hx]
    _ = z ^ k / (Real.exp (c * z) - 1) := by
        rw [Real.exp_neg, mul_assoc, alg _ hE, div_eq_mul_inv]

private lemma bose (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ => z ^ k / (Real.exp (c * z) - 1)) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z ^ k / (Real.exp (c * z) - 1) =
      (Nat.factorial k : ℝ) / c ^ (k + 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (k + 1) := by
  have hsum := summable_aux k hk
  have hp : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ^ (k + 1) := fun n => by positivity
  have hC : 0 < (Nat.factorial k : ℝ) / c ^ (k + 1) :=
    div_pos (Nat.cast_pos.2 (Nat.factorial_pos k)) (pow_pos hc _)
  have hF_int : ∀ n : ℕ, Integrable
      (fun z : ℝ => z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    intro n
    apply Integrable.of_integral_ne_zero
    exact ne_of_eq_of_ne (bose_term k n hc) (mul_pos hC (hp n)).ne'
  have hnorm : ∀ n : ℕ,
      ∫ z in Ioi (0 : ℝ), ‖z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z))‖ =
      (Nat.factorial k : ℝ) / c ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (k + 1)) := by
    intro n
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) (bose_term k n hc)
    intro z hz
    exact Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (Set.mem_Ioi.1 hz).le k) (Real.exp_pos _).le)
  have hF_sum : Summable fun n : ℕ =>
      ∫ z in Ioi (0 : ℝ), ‖z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z))‖ :=
    (hsum.mul_left ((Nat.factorial k : ℝ) / c ^ (k + 1))).congr fun n => (hnorm n).symm
  have h := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hval : ∫ z in Ioi (0 : ℝ), z ^ k / (Real.exp (c * z) - 1) =
      (Nat.factorial k : ℝ) / c ^ (k + 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (k + 1) := by
    calc ∫ z in Ioi (0 : ℝ), z ^ k / (Real.exp (c * z) - 1)
        = ∫ z in Ioi (0 : ℝ), ∑' n : ℕ, z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)) :=
          setIntegral_congr_fun measurableSet_Ioi
            (fun z hz => (bose_point k hc (Set.mem_Ioi.1 hz)).symm)
      _ = ∑' n : ℕ, ∫ z in Ioi (0 : ℝ), z ^ k * Real.exp (-(c * ((n : ℝ) + 1) * z)) := h.symm
      _ = ∑' n : ℕ, (Nat.factorial k : ℝ) / c ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (k + 1)) :=
          tsum_congr fun n => bose_term k n hc
      _ = _ := tsum_mul_left
  refine ⟨?_, hval⟩
  have hpos : 0 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (k + 1) :=
    hsum.tsum_pos (fun i => (hp i).le) 0 (hp 0)
  have hi : Integrable (fun z : ℝ => z ^ k / (Real.exp (c * z) - 1))
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    exact ne_of_eq_of_ne hval (mul_pos hC hpos).ne'
  exact hi

private lemma fermi_alg (p E : ℝ) (hE : 1 < E) :
    2 * (p / (E - 1)) - 4 * (p / (E * E - 1)) = p * (2 / (E + 1)) := by
  have h1 : E - 1 ≠ 0 := by
    have : 0 < E - 1 := by linarith
    exact this.ne'
  have h2 : E + 1 ≠ 0 := by
    have : 0 < E + 1 := by linarith
    exact this.ne'
  have hx : (E - 1) * (E - 1)⁻¹ = 1 := mul_inv_cancel₀ h1
  have hy : (E + 1) * (E + 1)⁻¹ = 1 := mul_inv_cancel₀ h2
  have e : E * E - 1 = (E - 1) * (E + 1) := by ring
  rw [e, div_eq_mul_inv p (E - 1), div_eq_mul_inv p ((E - 1) * (E + 1)), mul_inv,
    div_eq_mul_inv 2 (E + 1)]
  generalize (E - 1)⁻¹ = x at hx ⊢
  generalize (E + 1)⁻¹ = y at hy ⊢
  linear_combination (2 * p * y) * hx - (2 * p * x) * hy

private lemma fermi (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun z : ℝ => z ^ k * (1 - Real.tanh z)) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z ^ k * (1 - Real.tanh z) =
      (2 * ((Nat.factorial k : ℝ) / 2 ^ (k + 1)) - 4 * ((Nat.factorial k : ℝ) / 4 ^ (k + 1))) *
        ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (k + 1) := by
  obtain ⟨i2, v2⟩ := bose k hk (c := 2) (by norm_num)
  obtain ⟨i4, v4⟩ := bose k hk (c := 4) (by norm_num)
  have j2 : Integrable (fun z : ℝ => 2 * (z ^ k / (Real.exp (2 * z) - 1)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := Integrable.const_mul i2 2
  have j4 : Integrable (fun z : ℝ => 4 * (z ^ k / (Real.exp (4 * z) - 1)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := Integrable.const_mul i4 4
  have e : EqOn (fun z : ℝ => 2 * (z ^ k / (Real.exp (2 * z) - 1))
      - 4 * (z ^ k / (Real.exp (4 * z) - 1)))
      (fun z : ℝ => z ^ k * (1 - Real.tanh z)) (Ioi 0) := by
    intro z hz
    have hz' : 0 < z := hz
    have hE : 1 < Real.exp (2 * z) := Real.one_lt_exp_iff.2 (by linarith)
    have h4 : Real.exp (4 * z) = Real.exp (2 * z) * Real.exp (2 * z) := by
      rw [← Real.exp_add]; congr 1; ring
    show 2 * (z ^ k / (Real.exp (2 * z) - 1)) - 4 * (z ^ k / (Real.exp (4 * z) - 1))
      = z ^ k * (1 - Real.tanh z)
    rw [one_sub_tanh, h4]
    exact fermi_alg _ _ hE
  have hi : IntegrableOn (fun z : ℝ => 2 * (z ^ k / (Real.exp (2 * z) - 1))
      - 4 * (z ^ k / (Real.exp (4 * z) - 1))) (Ioi 0) := Integrable.sub' j2 j4
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  have key : ∀ a b S : ℝ, 2 * (a * S) - 4 * (b * S) = (2 * a - 4 * b) * S := by
    intro a b S; ring
  calc ∫ z in Ioi (0 : ℝ), z ^ k * (1 - Real.tanh z)
      = ∫ z in Ioi (0 : ℝ), (2 * (z ^ k / (Real.exp (2 * z) - 1))
          - 4 * (z ^ k / (Real.exp (4 * z) - 1))) :=
        (setIntegral_congr_fun measurableSet_Ioi e).symm
    _ = (∫ z in Ioi (0 : ℝ), 2 * (z ^ k / (Real.exp (2 * z) - 1)))
          - ∫ z in Ioi (0 : ℝ), 4 * (z ^ k / (Real.exp (4 * z) - 1)) :=
        MeasureTheory.integral_sub j2 j4
    _ = 2 * (∫ z in Ioi (0 : ℝ), z ^ k / (Real.exp (2 * z) - 1))
          - 4 * ∫ z in Ioi (0 : ℝ), z ^ k / (Real.exp (4 * z) - 1) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = _ := by
        rw [v2, v4]
        exact key _ _ _

private lemma zeta_two_shift : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  have s : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
  have h2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 0) := by
    rw [← s]; exact h1
  rw [sub_zero] at h2
  rw [← h2.tsum_eq]
  exact tsum_congr fun n => by rw [Nat.cast_add, Nat.cast_one]

/-! ### The theorems -/

theorem integrableOn_sech_sq : IntegrableOn (fun z : ℝ ↦ 1 / cosh z ^ 2) (Ioi 0) := by
  have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z :=
    fun z _ => (tanh_hasDerivAt z).congr_deriv (sech_sq z).symm
  have hp : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ 1 / Real.cosh z ^ 2 :=
    fun z _ => div_nonneg zero_le_one (sq_nonneg _)
  exact integrableOn_Ioi_deriv_of_nonneg' hd hp tendsto_tanh

theorem integral_z_sech_sq :
    IntegrableOn (fun z : ℝ ↦ z / cosh z ^ 2) (Ioi 0) ∧ ∫ z in Ioi (0 : ℝ), z / cosh z ^ 2 = log 2 := by
  have hd : ∀ z ∈ Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.log (1 + Real.tanh y) - y * (1 - Real.tanh y))
        (z / Real.cosh z ^ 2) z := fun z _ => hasDerivAt_G2 z
  have hp : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ z / Real.cosh z ^ 2 :=
    fun z hz => div_nonneg (Set.mem_Ioi.1 hz).le (sq_nonneg _)
  have ht : Filter.Tendsto (fun y : ℝ => Real.log (1 + Real.tanh y) - y * (1 - Real.tanh y))
      Filter.atTop (nhds (Real.log 2)) := by
    have h : Filter.Tendsto
        (fun y : ℝ => Real.log (1 + Real.tanh y) - y ^ 1 * (1 - Real.tanh y))
        Filter.atTop (nhds (Real.log 2 - 0)) := tendsto_L.sub (tendsto_pow_u 1)
    rw [sub_zero] at h
    exact h.congr fun z => by ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  refine (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht).trans ?_
  simp only [Real.tanh_zero, add_zero, Real.log_one]
  ring

/-- `N₁ = (2/3) ln 2 - 1/6`. -/
theorem integral_z_sech_four :
    IntegrableOn (fun z : ℝ ↦ z / cosh z ^ 4) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z / cosh z ^ 4 = 2 / 3 * log 2 - 1 / 6 := by
  have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ =>
      y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + 2 / 3 * Real.log (1 + Real.tanh y) - Real.tanh y * Real.tanh y / 6)
      (z / Real.cosh z ^ 4) z := fun z _ => hasDerivAt_P z
  have hp : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ z / Real.cosh z ^ 4 :=
    fun z hz => div_nonneg (Set.mem_Ioi.1 hz).le (pow_nonneg (Real.cosh_pos z).le 4)
  have ht : Filter.Tendsto (fun y : ℝ =>
      y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + 2 / 3 * Real.log (1 + Real.tanh y) - Real.tanh y * Real.tanh y / 6)
      Filter.atTop (nhds (0 + 2 / 3 * Real.log 2 - 1 * 1 / 6)) := by
    have h : Filter.Tendsto (fun y : ℝ =>
        y ^ 1 * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
          + 2 / 3 * Real.log (1 + Real.tanh y) - Real.tanh y * Real.tanh y / 6)
        Filter.atTop (nhds (0 + 2 / 3 * Real.log 2 - 1 * 1 / 6)) :=
      ((tendsto_pow_A 1).add (tendsto_L.const_mul (2 / 3))).sub
        ((tendsto_tanh.mul tendsto_tanh).div_const 6)
    exact h.congr fun z => by ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  refine (integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht).trans ?_
  simp only [Real.tanh_zero, add_zero, Real.log_one]
  ring

/-- `M = π² / 12 - ln 2`. -/
theorem integral_z_one_sub_tanh_sq :
    IntegrableOn (fun z : ℝ ↦ z * (1 - tanh z) ^ 2) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z * (1 - tanh z) ^ 2 = π ^ 2 / 12 - log 2 := by
  obtain ⟨iF, vF⟩ := fermi 1 le_rfl
  obtain ⟨iS, vS⟩ := integral_z_sech_sq
  have c1 : 2 * ((Nat.factorial 1 : ℝ) / 2 ^ (1 + 1)) - 4 * ((Nat.factorial 1 : ℝ) / 4 ^ (1 + 1))
      = 1 / 4 := by norm_num [Nat.factorial]
  have vF' : ∫ z in Ioi (0 : ℝ), z ^ 1 * (1 - Real.tanh z) = 1 / 4 * (Real.pi ^ 2 / 6) :=
    vF.trans (congrArg₂ (fun a b : ℝ => a * b) c1 zeta_two_shift)
  have j1 : Integrable (fun z : ℝ => 2 * (z ^ 1 * (1 - Real.tanh z)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := Integrable.const_mul iF 2
  have j2 : Integrable (fun z : ℝ => z / Real.cosh z ^ 2)
      ((volume : Measure ℝ).restrict (Ioi 0)) := iS
  have e : EqOn (fun z : ℝ => 2 * (z ^ 1 * (1 - Real.tanh z)) - z / Real.cosh z ^ 2)
      (fun z : ℝ => z * (1 - Real.tanh z) ^ 2) (Ioi 0) := by
    intro z _
    show 2 * (z ^ 1 * (1 - Real.tanh z)) - z / Real.cosh z ^ 2 = z * (1 - Real.tanh z) ^ 2
    rw [div_c2 z z]
    ring
  have hi : IntegrableOn
      (fun z : ℝ => 2 * (z ^ 1 * (1 - Real.tanh z)) - z / Real.cosh z ^ 2) (Ioi 0) :=
    Integrable.sub' j1 j2
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  have a0 : ∫ z in Ioi (0 : ℝ), z * (1 - Real.tanh z) ^ 2 =
      ∫ z in Ioi (0 : ℝ), (2 * (z ^ 1 * (1 - Real.tanh z)) - z / Real.cosh z ^ 2) :=
    (setIntegral_congr_fun measurableSet_Ioi e).symm
  have a1 : ∫ z in Ioi (0 : ℝ), (2 * (z ^ 1 * (1 - Real.tanh z)) - z / Real.cosh z ^ 2) =
      (∫ z in Ioi (0 : ℝ), 2 * (z ^ 1 * (1 - Real.tanh z)))
        - ∫ z in Ioi (0 : ℝ), z / Real.cosh z ^ 2 := MeasureTheory.integral_sub j1 j2
  have a2 : ∫ z in Ioi (0 : ℝ), 2 * (z ^ 1 * (1 - Real.tanh z)) =
      2 * ∫ z in Ioi (0 : ℝ), z ^ 1 * (1 - Real.tanh z) :=
    MeasureTheory.integral_const_mul 2 _
  rw [a0, a1, a2, vF', vS]
  ring

/-- `N₃ = (3/4) ζ(3) - ln 2`, with `ζ(3)` as the sum of the series. -/
theorem integral_z_cube_sech_four :
    IntegrableOn (fun z : ℝ ↦ z ^ 3 / cosh z ^ 4) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z ^ 3 / cosh z ^ 4 = 3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2 := by
  obtain ⟨iU, vU⟩ := fermi 2 one_le_two
  obtain ⟨iS, vS⟩ := integral_z_sech_sq
  have c2 : 2 * ((Nat.factorial 2 : ℝ) / 2 ^ (2 + 1)) - 4 * ((Nat.factorial 2 : ℝ) / 4 ^ (2 + 1))
      = 3 / 8 := by norm_num [Nat.factorial]
  have vU' : ∫ z in Ioi (0 : ℝ), z ^ 2 * (1 - Real.tanh z) =
      3 / 8 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    vU.trans (congrArg (fun a : ℝ => a * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) c2)
  have jS : Integrable (fun z : ℝ => z / Real.cosh z ^ 2)
      ((volume : Measure ℝ).restrict (Ioi 0)) := iS
  have jU : Integrable (fun z : ℝ => 2 * (z ^ 2 * (1 - Real.tanh z)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := Integrable.const_mul iU 2
  have hcont : Continuous (fun z : ℝ => z ^ 3 / Real.cosh z ^ 4) := by
    have h := Continuous.div (continuous_id.pow 3) (Real.continuous_cosh.pow 4)
      (fun z => pow_ne_zero 4 (Real.cosh_pos z).ne')
    exact h
  have hbound : ∀ z ∈ Ioi (0 : ℝ), ‖z ^ 3 / Real.cosh z ^ 4‖ ≤ z / Real.cosh z ^ 2 := by
    intro z hz
    have hz0 : 0 < z := hz
    have hc : 0 < Real.cosh z := Real.cosh_pos z
    have hzc : z ≤ Real.cosh z := by
      have h1 := Real.self_le_sinh_iff.2 hz0.le
      have h2 := Real.cosh_sub_sinh z
      have h3 := Real.exp_pos (-z)
      linarith
    have h2 : z ^ 2 ≤ Real.cosh z ^ 2 := pow_le_pow_left₀ hz0.le hzc 2
    have hS : 0 < 1 - Real.tanh z ^ 2 := by
      rw [← sech_sq z]; exact div_pos one_pos (pow_pos hc 2)
    have hS1 : Real.cosh z ^ 2 * (1 - Real.tanh z ^ 2) = 1 := by
      rw [← sech_sq z]; exact mul_one_div_cancel (pow_pos hc 2).ne'
    have h3 : z ^ 2 * (1 - Real.tanh z ^ 2) ≤ 1 := by
      calc z ^ 2 * (1 - Real.tanh z ^ 2) ≤ Real.cosh z ^ 2 * (1 - Real.tanh z ^ 2) :=
            mul_le_mul_of_nonneg_right h2 hS.le
        _ = 1 := hS1
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hz0.le 3) (pow_nonneg hc.le 4)),
      div_c4 (z ^ 3) z, div_c2 z z]
    calc z ^ 3 * (1 - Real.tanh z ^ 2) ^ 2
        = z * (1 - Real.tanh z ^ 2) * (z ^ 2 * (1 - Real.tanh z ^ 2)) := by ring
      _ ≤ z * (1 - Real.tanh z ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hz0.le hS.le)
      _ = z * (1 - Real.tanh z ^ 2) := mul_one _
  have j3 : Integrable (fun z : ℝ => z ^ 3 / Real.cosh z ^ 4)
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    Integrable.mono' jS hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound))
  refine ⟨j3, ?_⟩
  have j12 : Integrable
      (fun z : ℝ => z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)))
      ((volume : Measure ℝ).restrict (Ioi 0)) := Integrable.sub' j3 jU
  have jg : IntegrableOn (fun z : ℝ =>
      z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)) + z / Real.cosh z ^ 2)
      (Ioi 0) := by
    have h := Integrable.add j12 jS
    exact h
  have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ =>
      y * y * y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + y * y * (1 - Real.tanh y * Real.tanh y) / 2)
      (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)) + z / Real.cosh z ^ 2) z :=
    fun z _ => hasDerivAt_Q z
  have ht : Filter.Tendsto (fun y : ℝ =>
      y * y * y * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
        + y * y * (1 - Real.tanh y * Real.tanh y) / 2)
      Filter.atTop (nhds (0 + 0 * (1 + 1) / 2)) := by
    have h : Filter.Tendsto (fun y : ℝ =>
        y ^ 3 * (Real.tanh y - Real.tanh y * Real.tanh y * Real.tanh y / 3 - 2 / 3)
          + y ^ 2 * (1 - Real.tanh y) * (1 + Real.tanh y) / 2)
        Filter.atTop (nhds (0 + 0 * (1 + 1) / 2)) :=
      (tendsto_pow_A 3).add (((tendsto_pow_u 2).mul tendsto_one_add).div_const 2)
    exact h.congr fun z => by ring
  have v0 : ∫ z in Ioi (0 : ℝ),
      (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)) + z / Real.cosh z ^ 2) = 0 := by
    refine (integral_Ioi_of_hasDerivAt_of_tendsto' hd jg ht).trans ?_
    simp
  have a1 : ∫ z in Ioi (0 : ℝ),
      (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z)) + z / Real.cosh z ^ 2) =
      (∫ z in Ioi (0 : ℝ), (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z))))
        + ∫ z in Ioi (0 : ℝ), z / Real.cosh z ^ 2 := MeasureTheory.integral_add j12 jS
  have a2 : ∫ z in Ioi (0 : ℝ), (z ^ 3 / Real.cosh z ^ 4 - 2 * (z ^ 2 * (1 - Real.tanh z))) =
      (∫ z in Ioi (0 : ℝ), z ^ 3 / Real.cosh z ^ 4)
        - ∫ z in Ioi (0 : ℝ), 2 * (z ^ 2 * (1 - Real.tanh z)) :=
    MeasureTheory.integral_sub j3 jU
  have a3 : ∫ z in Ioi (0 : ℝ), 2 * (z ^ 2 * (1 - Real.tanh z)) =
      2 * ∫ z in Ioi (0 : ℝ), z ^ 2 * (1 - Real.tanh z) :=
    MeasureTheory.integral_const_mul 2 _
  rw [a1, a2, a3, vU', vS] at v0
  linarith

end HeatLimit
