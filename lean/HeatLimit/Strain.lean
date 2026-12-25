-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs

/-! # The strain along a unit vector (Theorem 3.2, step 8) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- A symmetric 3 by 3 matrix of trace 0 has `|e|² ≥ (3/2) (ν · e ν)²` for a unit vector `ν`. -/
theorem strain_bound (ee : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : ∀ i j, ee i j = ee j i)
    (htrace : ∑ i, ee i i = 0) (nu : Fin 3 → ℝ) (hnu : ∑ i, nu i ^ 2 = 1) :
    3 / 2 * (∑ i, ∑ j, nu i * ee i j * nu j) ^ 2 ≤ ∑ i, ∑ j, ee i j ^ 2 := by
  set n : ℝ := ∑ i, ∑ j, nu i * ee i j * nu j with hn
  simp only [Fin.sum_univ_three] at htrace hnu hn ⊢
  have hB :
      (ee 0 0 - n * nu 0 * nu 0 + n / 2 * (1 - nu 0 * nu 0)) ^ 2 +
      (ee 0 1 - n * nu 0 * nu 1 + n / 2 * (-nu 0 * nu 1)) ^ 2 +
      (ee 0 2 - n * nu 0 * nu 2 + n / 2 * (-nu 0 * nu 2)) ^ 2 +
      (ee 1 0 - n * nu 1 * nu 0 + n / 2 * (-nu 1 * nu 0)) ^ 2 +
      (ee 1 1 - n * nu 1 * nu 1 + n / 2 * (1 - nu 1 * nu 1)) ^ 2 +
      (ee 1 2 - n * nu 1 * nu 2 + n / 2 * (-nu 1 * nu 2)) ^ 2 +
      (ee 2 0 - n * nu 2 * nu 0 + n / 2 * (-nu 2 * nu 0)) ^ 2 +
      (ee 2 1 - n * nu 2 * nu 1 + n / 2 * (-nu 2 * nu 1)) ^ 2 +
      (ee 2 2 - n * nu 2 * nu 2 + n / 2 * (1 - nu 2 * nu 2)) ^ 2 ≥ 0 := by positivity
  have hid :
      (ee 0 0 ^ 2 + ee 0 1 ^ 2 + ee 0 2 ^ 2 +
        (ee 1 0 ^ 2 + ee 1 1 ^ 2 + ee 1 2 ^ 2) +
        (ee 2 0 ^ 2 + ee 2 1 ^ 2 + ee 2 2 ^ 2)) - 3 / 2 * n ^ 2 =
      (ee 0 0 - n * nu 0 * nu 0 + n / 2 * (1 - nu 0 * nu 0)) ^ 2 +
      (ee 0 1 - n * nu 0 * nu 1 + n / 2 * (-nu 0 * nu 1)) ^ 2 +
      (ee 0 2 - n * nu 0 * nu 2 + n / 2 * (-nu 0 * nu 2)) ^ 2 +
      (ee 1 0 - n * nu 1 * nu 0 + n / 2 * (-nu 1 * nu 0)) ^ 2 +
      (ee 1 1 - n * nu 1 * nu 1 + n / 2 * (1 - nu 1 * nu 1)) ^ 2 +
      (ee 1 2 - n * nu 1 * nu 2 + n / 2 * (-nu 1 * nu 2)) ^ 2 +
      (ee 2 0 - n * nu 2 * nu 0 + n / 2 * (-nu 2 * nu 0)) ^ 2 +
      (ee 2 1 - n * nu 2 * nu 1 + n / 2 * (-nu 2 * nu 1)) ^ 2 +
      (ee 2 2 - n * nu 2 * nu 2 + n / 2 * (1 - nu 2 * nu 2)) ^ 2 := by
    linear_combination
      -n * htrace +
      (3 / 2 - 9 / 4 * (nu 0 ^ 2 + nu 1 ^ 2 + nu 2 ^ 2 + 1)) * n ^ 2 * hnu -
      3 * n * hn
  linarith

/-- In plane flows (remark (d) after Theorem 3.2) the constant is 2. -/
theorem strain_bound_plane (ee : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : ∀ i j, ee i j = ee j i)
    (htrace : ∑ i, ee i i = 0) (nu : Fin 2 → ℝ) (hnu : ∑ i, nu i ^ 2 = 1) :
    2 * (∑ i, ∑ j, nu i * ee i j * nu j) ^ 2 ≤ ∑ i, ∑ j, ee i j ^ 2 := by
  set n : ℝ := ∑ i, ∑ j, nu i * ee i j * nu j with hn
  simp only [Fin.sum_univ_two] at htrace hnu hn ⊢
  have hB :
      (ee 0 0 - n * nu 0 * nu 0 + n * (1 - nu 0 * nu 0)) ^ 2 +
      (ee 0 1 - n * nu 0 * nu 1 + n * (-nu 0 * nu 1)) ^ 2 +
      (ee 1 0 - n * nu 1 * nu 0 + n * (-nu 1 * nu 0)) ^ 2 +
      (ee 1 1 - n * nu 1 * nu 1 + n * (1 - nu 1 * nu 1)) ^ 2 ≥ 0 := by positivity
  have hid :
      (ee 0 0 ^ 2 + ee 0 1 ^ 2 + (ee 1 0 ^ 2 + ee 1 1 ^ 2)) - 2 * n ^ 2 =
      (ee 0 0 - n * nu 0 * nu 0 + n * (1 - nu 0 * nu 0)) ^ 2 +
      (ee 0 1 - n * nu 0 * nu 1 + n * (-nu 0 * nu 1)) ^ 2 +
      (ee 1 0 - n * nu 1 * nu 0 + n * (-nu 1 * nu 0)) ^ 2 +
      (ee 1 1 - n * nu 1 * nu 1 + n * (1 - nu 1 * nu 1)) ^ 2 := by
    linear_combination
      -2 * n * htrace +
      (4 - 4 * (nu 0 ^ 2 + nu 1 ^ 2 + 1)) * n ^ 2 * hnu -
      4 * n * hn
  linarith

private lemma euclidean_eq_sum_single (v : E3) :
    v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

/-- For a field without divergence: the derivative of `m · u` in the direction of the unit vector `m`. -/
theorem sq_deriv_le_strainSq (u : E3 → E3) (x mm : E3) (hdiv : divergence u x = 0) (hmm : ‖mm‖ = 1) :
    ⟪fderiv ℝ u x mm, mm⟫ ^ 2 ≤ 2 / 3 * strainSq u x := by
  have hsymm : ∀ i j, strain u x i j = strain u x j i := by
    intro i j
    simp only [strain]
    ring
  have htrace : ∑ i : Fin 3, strain u x i i = 0 := by
    have : ∀ i : Fin 3, strain u x i i = fderiv ℝ u x (EuclideanSpace.single i 1) i := by
      intro i
      simp only [strain]
      ring
    simp_rw [this]
    exact hdiv
  have hnu : ∑ i : Fin 3, (mm i) ^ 2 = 1 := by
    have h1 : ‖mm‖ ^ 2 = 1 := by rw [hmm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hfderiv : fderiv ℝ u x mm =
      ∑ j : Fin 3, mm j • fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) := by
    have h1 : fderiv ℝ u x mm = fderiv ℝ u x (∑ j : Fin 3, mm j • EuclideanSpace.single j (1 : ℝ)) :=
      congrArg (fderiv ℝ u x) (euclidean_eq_sum_single mm)
    rw [h1, map_sum]
    simp_rw [map_smul]
  have hinner : ⟪fderiv ℝ u x mm, mm⟫ = ∑ i : Fin 3, ∑ j : Fin 3, mm i * strain u x i j * mm j := by
    rw [hfderiv, PiLp.inner_apply]
    have hsum_apply : ∀ i : Fin 3,
        (∑ j : Fin 3, mm j • fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i =
        ∑ j : Fin 3, mm j * fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) i := by
      intro i
      simp
    simp_rw [hsum_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [strain, Fin.sum_univ_three]
    ring
  have hsb := strain_bound (strain u x) hsymm htrace (fun i ↦ mm i) hnu
  rw [hinner]
  unfold strainSq
  linarith

theorem strainSq_nonneg (u : E3 → E3) (x : E3) : 0 ≤ strainSq u x := by
  unfold strainSq
  positivity

end HeatLimit
