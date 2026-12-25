-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Profile
public import HeatLimit.Constants
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Integrals of the profile: the flat case, and the substitution `d ↦ xi rho d` -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real
open scoped ENNReal

private lemma p_pos {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 0 < 1 + rho * s := by
  have h := mul_nonneg hrho hs
  linarith

private lemma w_nonneg {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 0 ≤ 1 / (1 + rho * s) :=
  (one_div_pos.mpr (p_pos hrho hs)).le

private lemma w_le_one {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 1 / (1 + rho * s) ≤ 1 := by
  have h := mul_nonneg hrho hs
  exact (div_le_one (p_pos hrho hs)).mpr (by linarith)

private lemma w_mul_p {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) :
    1 / (1 + rho * s) * (1 + rho * s) = 1 :=
  one_div_mul_cancel (p_pos hrho hs).ne'

private lemma xi_mul_p {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) :
    xi rho s * (1 + rho * s) = s := by
  have hp := (p_pos hrho hs).ne'
  unfold xi
  exact div_mul_cancel₀ _ hp

private lemma w_eq {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) :
    1 / (1 + rho * s) = 1 - rho * xi rho s := by
  have hp := (p_pos hrho hs).ne'
  unfold xi
  rw [eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_self hp]

private lemma xi_nonneg {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 0 ≤ xi rho s :=
  div_nonneg hs (p_pos hrho hs).le

private lemma xi_pos {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 < s) : 0 < xi rho s :=
  div_pos hs (p_pos hrho hs.le)

private lemma xi_zero (rho : ℝ) : xi rho 0 = 0 := by
  unfold xi
  exact zero_div _

private lemma prof_eq (k rho s : ℝ) :
    prof k rho s = k / cosh (k * xi rho s) ^ 2 * (1 / (1 + rho * s)) ^ 4 := by
  unfold prof
  rw [one_div, inv_pow]
  exact div_eq_mul_inv _ _

private lemma prof_zero (k s : ℝ) : prof k 0 s = k / cosh (k * s) ^ 2 := by
  simp [prof, xi]

private lemma c_nonneg {k : ℝ} (hk : 0 < k) (y : ℝ) : 0 ≤ k / cosh (k * y) ^ 2 :=
  div_nonneg hk.le (sq_nonneg _)

private lemma hasDerivAt_xi {rho s : ℝ} (hp : 0 < 1 + rho * s) :
    HasDerivAt (xi rho) (1 / (1 + rho * s) ^ 2) s := by
  have h0 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + rho * x) (rho * 1) s := (h0.const_mul rho).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ x / (1 + rho * x))
      ((1 * (1 + rho * s) - s * (rho * 1)) / (1 + rho * s) ^ 2) s := h0.div h1 hp.ne'
  have e : 1 * (1 + rho * s) - s * (rho * 1) = 1 := by ring
  rw [e] at h2
  exact h2

private lemma hasDerivAt_lin (k x : ℝ) : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
  have h0 : HasDerivAt (fun x : ℝ ↦ x) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun y : ℝ ↦ k * y) (k * 1) x := h0.const_mul k
  rw [mul_one] at h1
  exact h1

private lemma hasDerivAt_tanh_aux (x : ℝ) : HasDerivAt Real.tanh (1 / cosh x ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ ↦ sinh y / cosh y)
      ((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : cosh x * cosh x - sinh x * sinh x = 1 := by
    have h2 := Real.cosh_sq_sub_sinh_sq x
    nlinarith [h2]
  rw [e] at h
  have hf : Real.tanh = fun y : ℝ ↦ sinh y / cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [hf]
  exact h

private lemma hasDerivAt_tanh_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ tanh (k * y)) (k / cosh (k * x) ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ ↦ tanh (k * y)) (1 / cosh (k * x) ^ 2 * k) x :=
    (hasDerivAt_tanh_aux (k * x)).comp x (hasDerivAt_lin k x)
  have e : 1 / cosh (k * x) ^ 2 * k = k / cosh (k * x) ^ 2 := by ring
  rw [e] at h
  exact h

private lemma one_sub_tanh_sq (z : ℝ) : 1 - tanh z ^ 2 = 1 / cosh z ^ 2 := by
  have hc : cosh z ^ 2 ≠ 0 := (pow_pos (Real.cosh_pos z) 2).ne'
  rw [Real.tanh_eq_sinh_div_cosh, eq_div_iff hc, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ hc]
  exact Real.cosh_sq_sub_sinh_sq z

private lemma alg_F (k c T d : ℝ) (h : 1 - T ^ 2 = 1 / d) (hc : c = k / d) :
    k * (c - ((c * T + T * c) * T + T * T * c) / 3) = c ^ 2 := by
  have e : k * (c - ((c * T + T * c) * T + T * T * c) / 3) = k * c * (1 - T ^ 2) := by ring
  rw [e, h, hc]
  ring

private lemma hasDerivAt_F (k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) ^ 3 / 3))
      ((k / cosh (k * x) ^ 2) ^ 2) x := by
  have h1 := hasDerivAt_tanh_mul k x
  have h2 : HasDerivAt (fun y : ℝ ↦ tanh (k * y) * tanh (k * y))
      (k / cosh (k * x) ^ 2 * tanh (k * x) + tanh (k * x) * (k / cosh (k * x) ^ 2)) x := h1.mul h1
  have h3 : HasDerivAt (fun y : ℝ ↦ tanh (k * y) * tanh (k * y) * tanh (k * y))
      ((k / cosh (k * x) ^ 2 * tanh (k * x) + tanh (k * x) * (k / cosh (k * x) ^ 2)) * tanh (k * x)
        + tanh (k * x) * tanh (k * x) * (k / cosh (k * x) ^ 2)) x := h2.mul h1
  have h4 : HasDerivAt
      (fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) * tanh (k * y) * tanh (k * y) / 3))
      (k * (k / cosh (k * x) ^ 2 -
        ((k / cosh (k * x) ^ 2 * tanh (k * x) + tanh (k * x) * (k / cosh (k * x) ^ 2))
          * tanh (k * x) + tanh (k * x) * tanh (k * x) * (k / cosh (k * x) ^ 2)) / 3)) x :=
    (h1.sub (h3.div_const 3)).const_mul k
  have ef : (fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) ^ 3 / 3))
      = fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) * tanh (k * y) * tanh (k * y) / 3) := by
    funext y
    ring
  rw [ef]
  exact h4.congr_deriv (alg_F k _ _ _ (one_sub_tanh_sq (k * x)) rfl)

private lemma hasDerivAt_L (k x : ℝ) (hk : 0 < k) :
    HasDerivAt (fun y : ℝ ↦ y * tanh (k * y) - log (cosh (k * y)) / k)
      (x * (k / cosh (k * x) ^ 2)) x := by
  have h0 : HasDerivAt (fun x : ℝ ↦ x) 1 x := hasDerivAt_id x
  have h1 := hasDerivAt_tanh_mul k x
  have h2 : HasDerivAt (fun y : ℝ ↦ cosh (k * y)) (sinh (k * x) * k) x :=
    (Real.hasDerivAt_cosh (k * x)).comp x (hasDerivAt_lin k x)
  have h3 : HasDerivAt (fun y : ℝ ↦ log (cosh (k * y))) (sinh (k * x) * k / cosh (k * x)) x :=
    h2.log (Real.cosh_pos (k * x)).ne'
  have h4 : HasDerivAt (fun y : ℝ ↦ y * tanh (k * y))
      (1 * tanh (k * x) + x * (k / cosh (k * x) ^ 2)) x := h0.mul h1
  have h5 : HasDerivAt (fun y : ℝ ↦ y * tanh (k * y) - log (cosh (k * y)) / k)
      (1 * tanh (k * x) + x * (k / cosh (k * x) ^ 2) - sinh (k * x) * k / cosh (k * x) / k) x :=
    h4.sub (h3.div_const k)
  refine h5.congr_deriv ?_
  have e : sinh (k * x) * k / cosh (k * x) / k = tanh (k * x) := by
    rw [div_right_comm, mul_div_cancel_right₀ _ hk.ne', Real.tanh_eq_sinh_div_cosh]
  rw [e]
  ring

private lemma L_le (k x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) :
    x * tanh (k * x) - log (cosh (k * x)) / k ≤ log 2 / k := by
  have h1 : k * x - log 2 ≤ log (cosh (k * x)) := by
    refine (Real.le_log_iff_exp_le (Real.cosh_pos _)).mpr ?_
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
    have h := Real.exp_pos (-(k * x))
    linarith
  have h2 : x * tanh (k * x) ≤ x := mul_le_of_le_one_right hx (Real.tanh_lt_one _).le
  have h3 : (k * x - log 2) * k⁻¹ ≤ log (cosh (k * x)) * k⁻¹ :=
    mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hk.le)
  have h4 : (k * x - log 2) * k⁻¹ = x - log 2 / k := by
    rw [← div_eq_mul_inv, sub_div, mul_div_cancel_left₀ _ hk.ne']
  have h5 : log (cosh (k * x)) * k⁻¹ = log (cosh (k * x)) / k := (div_eq_mul_inv _ _).symm
  rw [h4, h5] at h3
  linarith

private lemma p_continuousOn (rho : ℝ) (S : Set ℝ) :
    ContinuousOn (fun s : ℝ ↦ 1 + rho * s) S := by
  fun_prop

private lemma xi_continuousOn (rho : ℝ) (hrho : 0 ≤ rho) : ContinuousOn (xi rho) (Ici 0) := by
  have h : ContinuousOn (fun s : ℝ ↦ s / (1 + rho * s)) (Ici 0) :=
    continuousOn_id.div (p_continuousOn rho _) (fun s hs ↦ (p_pos hrho (mem_Ici.mp hs)).ne')
  exact h

private lemma c_continuous (k : ℝ) : Continuous (fun y : ℝ ↦ k / cosh (k * y) ^ 2) := by
  have h0 : Continuous (fun y : ℝ ↦ cosh (k * y)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_id)
  have h : Continuous (fun y : ℝ ↦ cosh (k * y) ^ 2) := h0.pow 2
  exact continuous_const.div h (fun y ↦ (pow_pos (Real.cosh_pos (k * y)) 2).ne')

private lemma prof_zero_continuous (k : ℝ) : Continuous (prof k 0) := by
  have e : prof k 0 = fun y : ℝ ↦ k / cosh (k * y) ^ 2 := funext (prof_zero k)
  rw [e]
  exact c_continuous k

-- pointwise algebra, with `c = k / cosh ^ 2`, `w = 1 / p`, `X = xi`
private lemma alg_V (c w r X : ℝ) (hc : 0 ≤ c) (hw : w = 1 - r * X) :
    (c - 2 * r * (X * c)) * w ^ 2 ≤ c * w ^ 4 := by
  have h1 : c * w ^ 4 - (c - 2 * r * (X * c)) * w ^ 2 = c * w ^ 2 * (r * X) ^ 2 := by
    rw [hw]
    ring
  have h2 : 0 ≤ c * w ^ 2 * (r * X) ^ 2 :=
    mul_nonneg (mul_nonneg hc (sq_nonneg _)) (sq_nonneg _)
  linarith

private lemma alg_sq (c w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h : w * p = 1) :
    (c * w ^ 4) ^ 2 * p ^ 2 ≤ w ^ 2 * c ^ 2 := by
  have e : (c * w ^ 4) ^ 2 * p ^ 2 = w ^ 2 * c ^ 2 * w ^ 4 * (w * p) ^ 2 := by ring
  rw [e, h, one_pow, mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_le_one₀ hw0 hw1)

private lemma alg_cond (c w p X : ℝ) (hX : 0 ≤ X) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h : w * p = 1) :
    X * p * (c * w ^ 4) ^ 2 * p ≤ w ^ 2 * (X * c ^ 2) := by
  have e : X * p * (c * w ^ 4) ^ 2 * p = w ^ 2 * (X * c ^ 2) * w ^ 4 * (w * p) ^ 2 := by ring
  rw [e, h, one_pow, mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (mul_nonneg hX (sq_nonneg _)))
    (pow_le_one₀ hw0 hw1)

private lemma alg_plate (c w p X : ℝ) (hX : 0 ≤ X) (hw1 : w ≤ 1) (h : w * p = 1) :
    (X * p) ^ 3 * (c * w ^ 4) ^ 2 * p ^ 2 ≤ w ^ 2 * (X ^ 3 * c ^ 2) := by
  have e : (X * p) ^ 3 * (c * w ^ 4) ^ 2 * p ^ 2
      = w ^ 2 * (X ^ 3 * c ^ 2) * w * (w * p) ^ 5 := by ring
  rw [e, h, one_pow, mul_one]
  exact mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hX 3) (sq_nonneg _))) hw1

private lemma alg_inner (c w p v : ℝ) (hc : 0 ≤ c) (hwv : w ≤ v) (h : w * p = 1) :
    c * w ^ 4 * p ≤ v * (w ^ 2 * c) := by
  have e : c * w ^ 4 * p = w * (w ^ 2 * c) * (w * p) := by ring
  rw [e, h, mul_one]
  exact mul_le_mul_of_nonneg_right hwv (mul_nonneg (sq_nonneg _) hc)

private lemma alg_outer (w p X S P : ℝ) (hX : 0 ≤ X) (hpP : p ≤ P) :
    X * p * (w * S) ^ 2 ≤ w ^ 2 * (P * (X * S ^ 2)) := by
  have h1 := mul_le_mul_of_nonneg_right hpP
    (mul_nonneg (sq_nonneg w) (mul_nonneg hX (sq_nonneg S)))
  calc X * p * (w * S) ^ 2 = p * (w ^ 2 * (X * S ^ 2)) := by ring
    _ ≤ P * (w ^ 2 * (X * S ^ 2)) := h1
    _ = w ^ 2 * (P * (X * S ^ 2)) := by ring

private lemma alg_j {j k A B : ℝ} (hj : j * k = 1) (h : B = j * k * A) : A = B := by
  rw [h, hj, one_mul]

theorem prof_pos (k rho s : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 0 < prof k rho s := by
  unfold prof
  exact div_pos (div_pos hk (pow_pos (Real.cosh_pos _) 2)) (pow_pos (p_pos hrho hs) 4)

theorem prof_continuousOn (k rho : ℝ) (hrho : 0 ≤ rho) : ContinuousOn (prof k rho) (Ici 0) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ k / cosh (k * xi rho s) ^ 2) (Ici 0) :=
    (c_continuous k).comp_continuousOn (xi_continuousOn rho hrho)
  have h2 : ContinuousOn (fun s : ℝ ↦ (1 + rho * s) ^ 4) (Ici 0) := (p_continuousOn rho _).pow 4
  have h3 : ContinuousOn (fun s : ℝ ↦ k / cosh (k * xi rho s) ^ 2 / (1 + rho * s) ^ 4) (Ici 0) :=
    h1.div h2 (fun s hs ↦ (pow_pos (p_pos hrho (mem_Ici.mp hs)) 4).ne')
  exact h3

theorem Gam_flat (k s : ℝ) : Gam k 0 s = tanh (k * s) := by
  have hd : ∀ x ∈ uIcc 0 s, HasDerivAt (fun y : ℝ ↦ tanh (k * y)) (prof k 0 x) x := by
    intro x _
    rw [prof_zero]
    exact hasDerivAt_tanh_mul k x
  have h : ∫ x in (0 : ℝ)..s, prof k 0 x = tanh (k * s) - tanh (k * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((prof_zero_continuous k).intervalIntegrable _ _)
  unfold Gam
  rw [h, mul_zero, Real.tanh_zero, sub_zero]

theorem Gam_pos (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) : 0 < Gam k rho h := by
  have hii : IntervalIntegrable (prof k rho) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh.le]
    exact (prof_continuousOn k rho hrho).mono Icc_subset_Ici_self
  unfold Gam
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hii
    (fun x hx ↦ prof_pos k rho x hk hrho hx.1.le) hh

/-- The bound on `S₀` from below in Theorem 5.1, step 4. -/
theorem le_Gam (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    tanh (k * xi rho h) - 2 * log 2 * rho / k ≤ Gam k rho h := by
  have hW : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ ↦ tanh (k * y) - 2 * rho * (y * tanh (k * y) - log (cosh (k * y)) / k))
      (k / cosh (k * y) ^ 2 - 2 * rho * (y * (k / cosh (k * y) ^ 2))) y := fun y ↦
    (hasDerivAt_tanh_mul k y).sub ((hasDerivAt_L k y hk).const_mul (2 * rho))
  have hV : ∀ x : ℝ, 0 ≤ x → HasDerivAt
      (fun s : ℝ ↦ tanh (k * xi rho s) -
        2 * rho * (xi rho s * tanh (k * xi rho s) - log (cosh (k * xi rho s)) / k))
      ((k / cosh (k * xi rho x) ^ 2 - 2 * rho * (xi rho x * (k / cosh (k * xi rho x) ^ 2)))
        * (1 / (1 + rho * x) ^ 2)) x := fun x hx ↦
    (hW (xi rho x)).comp x (hasDerivAt_xi (p_pos hrho hx))
  have hcont : ContinuousOn
      (fun s : ℝ ↦ tanh (k * xi rho s) -
        2 * rho * (xi rho s * tanh (k * xi rho s) - log (cosh (k * xi rho s)) / k)) (Icc 0 h) :=
    fun x hx ↦ (hV x hx.1).continuousAt.continuousWithinAt
  have hint : IntegrableOn (prof k rho) (Icc 0 h) :=
    ((prof_continuousOn k rho hrho).mono Icc_subset_Ici_self).integrableOn_Icc
  have hineq : ∀ x ∈ Ioo 0 h,
      (k / cosh (k * xi rho x) ^ 2 - 2 * rho * (xi rho x * (k / cosh (k * xi rho x) ^ 2)))
        * (1 / (1 + rho * x) ^ 2) ≤ prof k rho x := by
    intro x hx
    have A := alg_V (k / cosh (k * xi rho x) ^ 2) (1 / (1 + rho * x)) rho (xi rho x)
      (c_nonneg hk _) (w_eq hrho hx.1.le)
    rw [← prof_eq k rho x, one_div_pow] at A
    exact A
  have key : (tanh (k * xi rho h) -
        2 * rho * (xi rho h * tanh (k * xi rho h) - log (cosh (k * xi rho h)) / k))
      - (tanh (k * xi rho 0) -
        2 * rho * (xi rho 0 * tanh (k * xi rho 0) - log (cosh (k * xi rho 0)) / k))
      ≤ ∫ y in (0 : ℝ)..h, prof k rho y :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hh.le hcont
      (fun x hx ↦ (hV x hx.1.le).hasDerivWithinAt) hint hineq
  have h0 : tanh (k * xi rho 0) -
        2 * rho * (xi rho 0 * tanh (k * xi rho 0) - log (cosh (k * xi rho 0)) / k) = 0 := by
    rw [xi_zero]
    simp
  rw [h0, sub_zero] at key
  have hL := mul_le_mul_of_nonneg_left (L_le k (xi rho h) hk (xi_nonneg hrho hh.le))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrho)
  have e : 2 * log 2 * rho / k = 2 * rho * (log 2 / k) := by ring
  unfold Gam
  rw [e]
  linarith

/-- The first term for walls that do not bend away: `∫ g² = k (t - t³ / 3)`. -/
theorem lintegral_prof_sq_flat (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k 0 s ^ 2)
      = ENNReal.ofReal (k * (tanh (k * h) - tanh (k * h) ^ 3 / 3)) := by
  have hcont : Continuous (fun s : ℝ ↦ prof k 0 s ^ 2) := (prof_zero_continuous k).pow 2
  have hd : ∀ x ∈ uIcc 0 h, HasDerivAt
      (fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) ^ 3 / 3)) (prof k 0 x ^ 2) x := by
    intro x _
    rw [prof_zero]
    exact hasDerivAt_F k x
  have hi : ∫ s in (0 : ℝ)..h, prof k 0 s ^ 2
      = k * (tanh (k * h) - tanh (k * h) ^ 3 / 3) - k * (tanh (k * 0) - tanh (k * 0) ^ 3 / 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have h0 : k * (tanh (k * 0) - tanh (k * 0) ^ 3 / 3) = 0 := by
    rw [mul_zero, Real.tanh_zero]
    ring
  rw [h0, sub_zero, intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo] at hi
  have hint : IntegrableOn (fun s : ℝ ↦ prof k 0 s ^ 2) (Ioo 0 h) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun s ↦ sq_nonneg (prof k 0 s)), hi]

/-- The substitution `d ↦ xi rho d`. -/
theorem lintegral_comp_xi_le (rho h : ℝ) (hrho : 0 ≤ rho) (hh : 0 < h) (Fun : ℝ → ℝ≥0∞) :
    ∫⁻ d in Ioo 0 h, ENNReal.ofReal (1 / (1 + rho * d) ^ 2) * Fun (xi rho d) ≤ ∫⁻ z in Ioi (0 : ℝ), Fun z := by
  have hinj : InjOn (xi rho) (Ioo 0 h) := by
    intro a ha b hb hab
    unfold xi at hab
    have h2 := (div_eq_div_iff (p_pos hrho ha.1.le).ne' (p_pos hrho hb.1.le).ne').mp hab
    linarith
  have hder : ∀ x ∈ Ioo 0 h,
      HasDerivWithinAt (xi rho) ((fun d : ℝ ↦ 1 / (1 + rho * d) ^ 2) x) (Ioo 0 h) x :=
    fun x hx ↦ (hasDerivAt_xi (p_pos hrho hx.1.le)).hasDerivWithinAt
  have e : ∫⁻ z in xi rho '' Ioo 0 h, Fun z
      = ∫⁻ d in Ioo 0 h, ENNReal.ofReal |1 / (1 + rho * d) ^ 2| * Fun (xi rho d) :=
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj Fun
  have e2 : ∫⁻ d in Ioo 0 h, ENNReal.ofReal (1 / (1 + rho * d) ^ 2) * Fun (xi rho d)
      = ∫⁻ d in Ioo 0 h, ENNReal.ofReal |1 / (1 + rho * d) ^ 2| * Fun (xi rho d) := by
    refine lintegral_congr fun d ↦ ?_
    have h0 : (0 : ℝ) ≤ 1 / (1 + rho * d) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    rw [abs_of_nonneg h0]
  rw [e2, ← e]
  refine lintegral_mono_set ?_
  rintro _ ⟨d, hd, rfl⟩
  exact mem_Ioi.mpr (xi_pos hrho hd.1)

private lemma lintegral_ftc_xi (rho a h : ℝ) (hrho : 0 ≤ rho) (ha : 0 ≤ a) (hah : a ≤ h)
    (F f : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hfc : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ d in Ioo a h, ENNReal.ofReal (1 / (1 + rho * d) ^ 2 * f (xi rho d))
      = ENNReal.ofReal (F (xi rho h) - F (xi rho a)) := by
  have hd : ∀ x ∈ uIcc a h, HasDerivAt (fun s : ℝ ↦ F (xi rho s))
      (1 / (1 + rho * x) ^ 2 * f (xi rho x)) x := by
    intro x hx
    rw [uIcc_of_le hah] at hx
    have h1 : HasDerivAt (fun s : ℝ ↦ F (xi rho s)) (f (xi rho x) * (1 / (1 + rho * x) ^ 2)) x :=
      (hF (xi rho x)).comp x (hasDerivAt_xi (p_pos hrho (ha.trans hx.1)))
    exact h1.congr_deriv (mul_comm _ _)
  have hc1 : ContinuousOn (fun x : ℝ ↦ (1 + rho * x) ^ 2) (Icc a h) := (p_continuousOn rho _).pow 2
  have hc2 : ContinuousOn (fun x : ℝ ↦ 1 / (1 + rho * x) ^ 2) (Icc a h) :=
    continuousOn_const.div hc1 (fun x hx ↦ (pow_pos (p_pos hrho (ha.trans hx.1)) 2).ne')
  have hc3 : ContinuousOn (fun x : ℝ ↦ f (xi rho x)) (Icc a h) :=
    hfc.comp_continuousOn ((xi_continuousOn rho hrho).mono
      (fun x hx ↦ mem_Ici.mpr (ha.trans hx.1)))
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (1 + rho * x) ^ 2 * f (xi rho x)) (Icc a h) :=
    hc2.mul hc3
  have hii : IntervalIntegrable (fun x : ℝ ↦ 1 / (1 + rho * x) ^ 2 * f (xi rho x)) volume a h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hah]
    exact hcont
  have hi : ∫ x in a..h, 1 / (1 + rho * x) ^ 2 * f (xi rho x) = F (xi rho h) - F (xi rho a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
  rw [intervalIntegral.integral_of_le hah, integral_Ioc_eq_integral_Ioo] at hi
  have hint : IntegrableOn (fun x : ℝ ↦ 1 / (1 + rho * x) ^ 2 * f (xi rho x)) (Ioo a h) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : ∀ x : ℝ, 0 ≤ 1 / (1 + rho * x) ^ 2 * f (xi rho x) := fun x ↦
    mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (hf0 _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), hi]

private lemma lintegral_bound (rho h : ℝ) (hrho : 0 ≤ rho) (hh : 0 < h) (G f : ℝ → ℝ) (C : ℝ)
    (hf : IntegrableOn f (Ioi 0)) (hf0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hC : ∫ x in Ioi (0 : ℝ), f x ≤ C)
    (hG : ∀ d ∈ Ioo 0 h, G d ≤ 1 / (1 + rho * d) ^ 2 * f (xi rho d)) :
    ∫⁻ d in Ioo 0 h, ENNReal.ofReal (G d) ≤ ENNReal.ofReal C := by
  have h1 : ∫⁻ d in Ioo 0 h, ENNReal.ofReal (G d)
      ≤ ∫⁻ d in Ioo 0 h, ENNReal.ofReal (1 / (1 + rho * d) ^ 2) * ENNReal.ofReal (f (xi rho d)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun d hd ↦ ?_
    have h0 : (0 : ℝ) ≤ 1 / (1 + rho * d) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    rw [← ENNReal.ofReal_mul h0]
    exact ENNReal.ofReal_le_ofReal (hG d hd)
  have h2 := lintegral_comp_xi_le rho h hrho hh (fun z ↦ ENNReal.ofReal (f z))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hf0)
  have h3 : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), f x) = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (f z) :=
    ofReal_integral_eq_lintegral_ofReal hf hnn
  refine h1.trans (h2.trans ?_)
  rw [← h3]
  exact ENNReal.ofReal_le_ofReal hC

private lemma scale (f g : ℝ → ℝ) (k a I : ℝ) (hk : 0 < k) (hg : IntegrableOn g (Ioi 0))
    (hI : ∫ z in Ioi (0 : ℝ), g z = I) (ef : ∀ x, f x = a * g (k * x)) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), f x = a * (k⁻¹ * I) := by
  have e : f = fun x ↦ a * g (k * x) := funext ef
  have h1 : IntegrableOn (fun x ↦ g (k * x)) (Ioi 0) := by
    refine (integrableOn_Ioi_comp_mul_left_iff g 0 hk).mpr ?_
    rw [mul_zero]
    exact hg
  have h2 : ∫ x in Ioi (0 : ℝ), g (k * x) = k⁻¹ * I := by
    rw [integral_comp_mul_left_Ioi g 0 hk, mul_zero, smul_eq_mul, hI]
  rw [e]
  constructor
  · exact Integrable.const_mul h1 a
  · rw [integral_const_mul, h2]

/-- The first term for walls that bend away: at most `(2/3) k`. -/
theorem lintegral_prof_sq_curved (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) ≤ ENNReal.ofReal (2 / 3 * k) := by
  have h1 : ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2)
      ≤ ∫⁻ s in Ioo 0 h,
        ENNReal.ofReal (1 / (1 + rho * s) ^ 2 * (k / cosh (k * xi rho s) ^ 2) ^ 2) := by
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    have A := alg_sq (k / cosh (k * xi rho s) ^ 2) (1 / (1 + rho * s)) (1 + rho * s)
      (w_nonneg hrho hs.1.le) (w_le_one hrho hs.1.le) (w_mul_p hrho hs.1.le)
    rw [← prof_eq k rho s, one_div_pow] at A
    exact A
  have h2 : ∫⁻ s in Ioo 0 h,
        ENNReal.ofReal (1 / (1 + rho * s) ^ 2 * (k / cosh (k * xi rho s) ^ 2) ^ 2)
      = ENNReal.ofReal (k * (tanh (k * xi rho h) - tanh (k * xi rho h) ^ 3 / 3)
          - k * (tanh (k * xi rho 0) - tanh (k * xi rho 0) ^ 3 / 3)) :=
    lintegral_ftc_xi rho 0 h hrho le_rfl hh.le
      (fun y : ℝ ↦ k * (tanh (k * y) - tanh (k * y) ^ 3 / 3))
      (fun y : ℝ ↦ (k / cosh (k * y) ^ 2) ^ 2) (hasDerivAt_F k) ((c_continuous k).pow 2)
      (fun y ↦ sq_nonneg _)
  have h0 : k * (tanh (k * xi rho 0) - tanh (k * xi rho 0) ^ 3 / 3) = 0 := by
    rw [xi_zero, mul_zero, Real.tanh_zero]
    ring
  rw [h2, h0, sub_zero] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have ht : ∀ T : ℝ, -1 < T → T - T ^ 3 / 3 ≤ 2 / 3 := by
    intro T hT
    have h3 : 0 ≤ (1 - T) ^ 2 * (T + 2) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [h3]
  have h4 := mul_le_mul_of_nonneg_left (ht _ (Real.neg_one_lt_tanh (k * xi rho h))) hk.le
  linarith

/-- Conduction beyond an edge (Theorem 5.2, step 4). -/
theorem lintegral_conduction (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∫⁻ d in Ioo 0 h, ENNReal.ofReal (d * prof k rho d ^ 2 * (1 + rho * d))
      ≤ ENNReal.ofReal (2 / 3 * log 2 - 1 / 6) := by
  have hs := scale (fun x : ℝ ↦ x * (k / cosh (k * x) ^ 2) ^ 2) (fun z : ℝ ↦ z / cosh z ^ 4) k k
    (2 / 3 * log 2 - 1 / 6) hk integral_z_sech_four.1 integral_z_sech_four.2 (by
      intro x
      show x * (k / cosh (k * x) ^ 2) ^ 2 = k * (k * x / cosh (k * x) ^ 4)
      ring)
  have hC : k * (k⁻¹ * (2 / 3 * log 2 - 1 / 6)) = 2 / 3 * log 2 - 1 / 6 := by
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  refine lintegral_bound rho h hrho hh (fun d : ℝ ↦ d * prof k rho d ^ 2 * (1 + rho * d))
    (fun x : ℝ ↦ x * (k / cosh (k * x) ^ 2) ^ 2) _ hs.1
    (fun x hx ↦ mul_nonneg (mem_Ioi.mp hx).le (sq_nonneg _)) (hs.2.trans hC).le ?_
  intro d hd
  have A := alg_cond (k / cosh (k * xi rho d) ^ 2) (1 / (1 + rho * d)) (1 + rho * d) (xi rho d)
    (xi_nonneg hrho hd.1.le) (w_nonneg hrho hd.1.le) (w_le_one hrho hd.1.le)
    (w_mul_p hrho hd.1.le)
  rw [← prof_eq k rho d, xi_mul_p hrho hd.1.le, one_div_pow] at A
  exact A

private lemma lintegral_inner (k rho h z : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hz : z ∈ Ioo 0 h) :
    ∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))
      ≤ ENNReal.ofReal (1 / (1 + rho * z) * (1 - tanh (k * xi rho z))) := by
  have hv0 : 0 ≤ 1 / (1 + rho * z) := w_nonneg hrho hz.1.le
  have h1 : ∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))
      ≤ ∫⁻ d in Ioo z h, ENNReal.ofReal (1 / (1 + rho * z)) *
        ENNReal.ofReal (1 / (1 + rho * d) ^ 2 * (k / cosh (k * xi rho d) ^ 2)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun d hd ↦ ?_
    rw [← ENNReal.ofReal_mul hv0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : 1 + rho * z ≤ 1 + rho * d := by
      have h2 := mul_le_mul_of_nonneg_left hd.1.le hrho
      linarith
    have A := alg_inner (k / cosh (k * xi rho d) ^ 2) (1 / (1 + rho * d)) (1 + rho * d)
      (1 / (1 + rho * z)) (c_nonneg hk _)
      (one_div_le_one_div_of_le (p_pos hrho hz.1.le) hle)
      (w_mul_p hrho (hz.1.le.trans hd.1.le))
    rw [← prof_eq k rho d, one_div_pow] at A
    exact A
  have h2 : ∫⁻ d in Ioo z h,
        ENNReal.ofReal (1 / (1 + rho * d) ^ 2 * (k / cosh (k * xi rho d) ^ 2))
      = ENNReal.ofReal (tanh (k * xi rho h) - tanh (k * xi rho z)) :=
    lintegral_ftc_xi rho z h hrho hz.1.le hz.2.le (fun y : ℝ ↦ tanh (k * y))
      (fun y : ℝ ↦ k / cosh (k * y) ^ 2) (hasDerivAt_tanh_mul k) (c_continuous k)
      (fun y ↦ c_nonneg hk y)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← ENNReal.ofReal_mul hv0] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hv0))
  have h3 := (Real.tanh_lt_one (k * xi rho h)).le
  linarith

/-- The factor of the lines beyond rims and square edges (Theorem 5.2, step 5). -/
theorem lintegral_lines (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∫⁻ z in Ioo 0 h, ENNReal.ofReal z * (∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))) ^ 2
      ≤ ENNReal.ofReal ((1 + rho * h) * (π ^ 2 / 12 - log 2) / k ^ 2) := by
  have h1 : ∫⁻ z in Ioo 0 h,
        ENNReal.ofReal z * (∫⁻ d in Ioo z h, ENNReal.ofReal (prof k rho d * (1 + rho * d))) ^ 2
      ≤ ∫⁻ z in Ioo 0 h,
        ENNReal.ofReal (z * (1 / (1 + rho * z) * (1 - tanh (k * xi rho z))) ^ 2) := by
    refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
    have hin := lintegral_inner k rho h z hk hrho hz
    have hB : 0 ≤ 1 / (1 + rho * z) * (1 - tanh (k * xi rho z)) :=
      mul_nonneg (w_nonneg hrho hz.1.le) (sub_nonneg.mpr (Real.tanh_lt_one _).le)
    rw [ENNReal.ofReal_mul hz.1.le, ENNReal.ofReal_pow hB]
    first
      | exact mul_le_mul' le_rfl (pow_le_pow_left' hin 2)
      | gcongr
  refine h1.trans ?_
  have hs := scale (fun x : ℝ ↦ (1 + rho * h) * (x * (1 - tanh (k * x)) ^ 2))
    (fun z : ℝ ↦ z * (1 - tanh z) ^ 2) k ((1 + rho * h) * k⁻¹) (π ^ 2 / 12 - log 2) hk
    integral_z_one_sub_tanh_sq.1 integral_z_one_sub_tanh_sq.2 (by
      intro x
      show (1 + rho * h) * (x * (1 - tanh (k * x)) ^ 2)
        = (1 + rho * h) * k⁻¹ * (k * x * (1 - tanh (k * x)) ^ 2)
      exact alg_j (inv_mul_cancel₀ hk.ne') (by ring))
  have hC : (1 + rho * h) * k⁻¹ * (k⁻¹ * (π ^ 2 / 12 - log 2))
      = (1 + rho * h) * (π ^ 2 / 12 - log 2) / k ^ 2 := by ring
  refine lintegral_bound rho h hrho hh
    (fun z : ℝ ↦ z * (1 / (1 + rho * z) * (1 - tanh (k * xi rho z))) ^ 2)
    (fun x : ℝ ↦ (1 + rho * h) * (x * (1 - tanh (k * x)) ^ 2)) _ hs.1
    (fun x hx ↦ mul_nonneg (p_pos hrho hh.le).le (mul_nonneg (mem_Ioi.mp hx).le (sq_nonneg _)))
    (hs.2.trans hC).le ?_
  intro z hz
  have hle : 1 + rho * z ≤ 1 + rho * h := by
    have h2 := mul_le_mul_of_nonneg_left hz.2.le hrho
    linarith
  have A := alg_outer (1 / (1 + rho * z)) (1 + rho * z) (xi rho z) (1 - tanh (k * xi rho z))
    (1 + rho * h) (xi_nonneg hrho hz.1.le) hle
  rw [xi_mul_p hrho hz.1.le, one_div_pow (1 + rho * z) 2] at A
  exact A

/-- The factor of the segments beyond thin plates (Theorem 5.2, step 6). -/
theorem lintegral_plate (k rho h : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∫⁻ d in Ioo 0 h, ENNReal.ofReal (d ^ 3 * prof k rho d ^ 2 * (1 + rho * d) ^ 2)
      ≤ ENNReal.ofReal ((3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) / k ^ 2) := by
  have hs := scale (fun x : ℝ ↦ x ^ 3 * (k / cosh (k * x) ^ 2) ^ 2)
    (fun z : ℝ ↦ z ^ 3 / cosh z ^ 4) k k⁻¹ _ hk
    integral_z_cube_sech_four.1 integral_z_cube_sech_four.2 (by
      intro x
      show x ^ 3 * (k / cosh (k * x) ^ 2) ^ 2 = k⁻¹ * ((k * x) ^ 3 / cosh (k * x) ^ 4)
      exact alg_j (inv_mul_cancel₀ hk.ne') (by ring))
  have hC : ∀ N : ℝ, k⁻¹ * (k⁻¹ * N) = N / k ^ 2 := fun N ↦ by ring
  refine lintegral_bound rho h hrho hh
    (fun d : ℝ ↦ d ^ 3 * prof k rho d ^ 2 * (1 + rho * d) ^ 2)
    (fun x : ℝ ↦ x ^ 3 * (k / cosh (k * x) ^ 2) ^ 2) _ hs.1
    (fun x hx ↦ mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le 3) (sq_nonneg _))
    (hs.2.trans (hC _)).le ?_
  intro d hd
  have A := alg_plate (k / cosh (k * xi rho d) ^ 2) (1 / (1 + rho * d)) (1 + rho * d) (xi rho d)
    (xi_nonneg hrho hd.1.le) (w_le_one hrho hd.1.le) (w_mul_p hrho hd.1.le)
  rw [← prof_eq k rho d, xi_mul_p hrho hd.1.le, one_div_pow] at A
  exact A

end HeatLimit
