-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.PlatesGap
public import HeatLimit.PlatesEnergy

/-! # Corollary 6.5 and Proposition 6.6: natural convection and two plates -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {H : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P : ℝ}

/-- The cube root in the numbers `N` and `N₂`. -/
private lemma root_eq {qs H alpha A c R : ℝ} (hqs : 0 < qs) (hH : 0 < H) (ha : 0 < alpha) (hA : 0 < A)
    (hcube : (qs * H / (alpha * A)) ^ 3 = c * R) : qs * H / (alpha * A) = (c * R) ^ (1 / 3 : ℝ) := by
  rw [← hcube, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- The balance of energy: `P ≤ mu alpha² A (Nu - 1) Ra / H³` with `Nu = q H / (alpha A)` and
`Ra = buoy H³ / (mu alpha)`. -/
theorem PlateGap.power_le (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3} (hB : IsBoussinesq D mu dens buoy u T press force)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {Nu Ra : ℝ}
    (hNu : Nu = q * H / (alpha * D.area)) (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) :
    P ≤ mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3 := by
  have hA := area_pos D
  have hH := S.height_pos
  refine (hB.power_le hF S.no_openings hP ((S.lift hF hq).const_mul buoy)).trans (le_of_eq ?_)
  rw [hNu, hRa]
  field_simp

/-- If the kinetic energy stays bounded, this is an equality. -/
theorem PlateGap.power_eq (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {dens buoy : ℝ} {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3} (hB : IsBoussinesq D mu dens buoy u T press force)
    (hb : ∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, ‖u t x‖ ^ 2 ≤ C)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {Nu Ra : ℝ}
    (hNu : Nu = q * H / (alpha * D.area)) (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) :
    P = mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3 := by
  have h1 := (S.lift hF hq).const_mul buoy
  have h2 := h1.unique (hB.power hF S.no_openings hb hP)
  have hA := area_pos D
  have hH := S.height_pos
  rw [← h2, hNu, hRa]
  field_simp

/-- Corollary 6.5: natural convection, with one of the two plates. -/
theorem corollary_6_5 (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {dens buoy : ℝ} (hbuoy : 0 < buoy) {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {Nu Ra N : ℝ}
    (hNu : Nu = q * H / (alpha * D.area)) (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) (hNu1 : 1 < Nu)
    (hN : N = (1 / 4 * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) :
    Nu ≤ N * (cosh N / sinh N) ^ 2 := by
  obtain ⟨W⟩ := S.walls
  have hA := area_pos D
  have hH := S.height_pos
  have hPle := S.power_le halpha hmu hF hB hq hP hNu hRa
  have hRa0 : 0 < Ra := by rw [hRa]; positivity
  have hNu0 : 0 < Nu - 1 := by linarith
  obtain ⟨P0, hPeq⟩ : ∃ P0, P0 = mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3 := ⟨_, rfl⟩
  rw [← hPeq] at hPle
  have hPpos : 0 < P0 := by rw [hPeq]; positivity
  have hqs := qStar_pos (P := P0) halpha hmu hA hPpos
  have hcube := qStar_cube (P := P0) halpha hmu hA hPpos.le
  have hmain := theorem_3_2_le W hH halpha hmu hF hq hP hPle hPpos
  set qs := qStar alpha mu D.area P0
  have hNeq : qs * H / (alpha * D.area) = N := by
    rw [hN]
    refine root_eq hqs hH halpha hA ?_
    rw [div_pow, mul_pow, hcube, hPeq]; field_simp
  have harg : H / (alpha * D.area / qs) = N := by rw [← hNeq]; field_simp
  rw [harg] at hmain
  calc Nu = q * H / (alpha * D.area) := hNu
    _ ≤ qs * (cosh N / sinh N) ^ 2 * H / (alpha * D.area) := by gcongr
    _ = qs * H / (alpha * D.area) * (cosh N / sinh N) ^ 2 := by ring
    _ = N * (cosh N / sinh N) ^ 2 := by rw [hNeq]

/-- Proposition 6.6 in natural convection. -/
theorem proposition_6_6_convection (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {dens buoy : ℝ} (hbuoy : 0 < buoy) {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {Nu Ra N2 : ℝ}
    (hNu : Nu = q * H / (alpha * D.area)) (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) (hNu1 : 1 < Nu)
    (hN2 : N2 = (1 / 64 * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) :
    Nu ≤ N2 * (cosh N2 / sinh N2) ^ 2 := by
  have hA := area_pos D
  have hH := S.height_pos
  have hPle := S.power_le halpha hmu hF hB hq hP hNu hRa
  have hRa0 : 0 < Ra := by rw [hRa]; positivity
  have hNu0 : 0 < Nu - 1 := by linarith
  obtain ⟨P0, hPeq⟩ : ∃ P0, P0 = mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3 := ⟨_, rfl⟩
  rw [← hPeq] at hPle
  have hPpos : 0 < P0 := by rw [hPeq]; positivity
  rw [hNu]
  refine proposition_6_6_le S halpha hmu hF hq hP hPle hPpos (hN2.trans ?_)
  congr 1
  rw [hPeq]; field_simp

/-- "For large `Ra` this is `Nu ≤ √c Ra ^ (1/2)` up to small terms": with `c = 1/4` the constant is `1/2`, with
`c = 1/64` it is `1/8`. -/
theorem large_Ra (c : ℝ) (hc : 0 < c) (eps : ℝ) (heps : 0 < eps) :
    ∃ Ra0 : ℝ, ∀ Ra ≥ Ra0, ∀ Nu > 1,
      Nu ≤ (c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ) *
        (cosh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) / sinh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ))) ^ 2 →
      Nu ≤ (√c + eps) * √Ra := by
  set a := √c with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  set N0 := max 1 (7 * a / eps) with hN0
  have hN01 : 1 ≤ N0 := le_max_left _ _
  have hN0e : 7 * a / eps ≤ N0 := le_max_right _ _
  refine ⟨max (N0 ^ 3 / c) ((2 / (a + eps)) ^ 2), fun Ra hRa Nu hNu hle ↦ ?_⟩
  have hRa1 : N0 ^ 3 / c ≤ Ra := (le_max_left _ _).trans hRa
  have hRa2 : (2 / (a + eps)) ^ 2 ≤ Ra := (le_max_right _ _).trans hRa
  have hRa0 : 0 < Ra := lt_of_lt_of_le (by positivity) hRa1
  have hroot : 0 < √Ra := Real.sqrt_pos.2 hRa0
  have hrr : √Ra ^ 2 = Ra := Real.sq_sqrt hRa0.le
  have hX : 0 < c * (Nu - 1) * Ra := by have : 0 < Nu - 1 := by linarith
                                        positivity
  set N := (c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ) with hN
  have hNpos : 0 < N := Real.rpow_pos_of_pos hX _
  have hN3 : N ^ 3 = c * (Nu - 1) * Ra := by
    rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  rcases le_or_gt N0 N with hcase | hcase
  · have hs : 0 < sinh N := Real.sinh_pos_iff.2 hNpos
    set C := cosh N / sinh N with hC
    have hC0 : 0 < C := div_pos (Real.cosh_pos N) hs
    have hC1 : C ≤ 1 + 1 / N := by
      rw [hC, div_le_iff₀ hs]
      have h1 : cosh N - sinh N ≤ 1 := by
        rw [Real.cosh_sub_sinh]; exact Real.exp_le_one_iff.2 (by linarith)
      have h2 : N ≤ sinh N := Real.self_le_sinh_iff.2 hNpos.le
      have h3 : 1 ≤ 1 / N * sinh N := by rw [one_div, ← div_eq_inv_mul, one_le_div hNpos]; exact h2
      nlinarith
    have hx1 : 1 / N ≤ 1 := by rw [div_le_one hNpos]; exact hN01.trans hcase
    have hx0 : 0 < 1 / N := by positivity
    have hC3 : C ^ 3 ≤ 1 + eps / a := by
      have h1 : C ^ 3 ≤ (1 + 1 / N) ^ 3 := pow_le_pow_left₀ hC0.le hC1 3
      have h2 : (1 + 1 / N) ^ 3 ≤ 1 + 7 * (1 / N) := by
        nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hx1), mul_nonneg (sq_nonneg (1 / N)) (sub_nonneg.2 hx1)]
      have h3 : 7 * (1 / N) ≤ eps / a := by
        rw [mul_one_div, div_le_div_iff₀ hNpos ha0]
        have h4 : 7 * a ≤ N0 * eps := (div_le_iff₀ heps).1 hN0e
        nlinarith
      linarith
    have h5 : N ^ 2 ≤ (a * √Ra * C) ^ 2 := by
      have h6 : N ^ 3 ≤ c * Ra * (N * C ^ 2) := by
        rw [hN3]
        have h7 : c * (Nu - 1) * Ra ≤ c * Ra * Nu := by nlinarith [mul_pos hc hRa0]
        exact h7.trans (mul_le_mul_of_nonneg_left hle (by positivity))
      have h8 : N * N ^ 2 ≤ N * (c * Ra * C ^ 2) := by linarith [h6, (by ring : N * N ^ 2 = N ^ 3)]
      have h9 := le_of_mul_le_mul_left h8 hNpos
      rw [mul_pow, mul_pow, ha2, hrr]; exact h9
    have h10 : N ≤ a * √Ra * C := le_of_sq_le_sq h5 (by positivity)
    calc Nu ≤ N * C ^ 2 := hle
      _ ≤ a * √Ra * C * C ^ 2 := by gcongr
      _ = a * √Ra * C ^ 3 := by ring
      _ ≤ a * √Ra * (1 + eps / a) := by gcongr
      _ = (a + eps) * √Ra := by field_simp
  · have h1 : c * (Nu - 1) * Ra ≤ N0 ^ 3 := by
      rw [← hN3]; exact pow_le_pow_left₀ hNpos.le hcase.le 3
    have h2 : N0 ^ 3 ≤ c * Ra := by rw [div_le_iff₀ hc] at hRa1; linarith
    have h3 : Nu ≤ 2 := by
      by_contra hgt
      have : c * Ra < c * (Nu - 1) * Ra := by
        have h4 := mul_pos hc hRa0
        nlinarith [not_le.1 hgt]
      linarith
    have h5 : 2 / (a + eps) ≤ √Ra := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 / (a + eps) by positivity)]; exact Real.sqrt_le_sqrt hRa2
    rw [div_le_iff₀ (by positivity)] at h5
    linarith

end HeatLimit
