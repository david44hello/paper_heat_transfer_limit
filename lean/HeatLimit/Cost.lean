-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems

/-! # Corollaries 6.1 and 6.2: engineering numbers and least cost -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P c1 c2 : ℝ}

/-- Corollary 6.1: `St ≤ (K / 2) (f / Pr) ^ (1/3)` with the Stanton number `St = q / (U A)`, the friction factor
`f = 2 P / (ρ U³ A)` and the Prandtl number `Pr = mu / (ρ alpha)`. `dens` is the density `ρ`. -/
theorem corollary_6_1 {hW : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P) (hPpos : 0 < P)
    {U dens St ff Pr : ℝ} (hU : 0 < U) (hdens : 0 < dens) (hSt : St = q / (U * D.area))
    (hff : ff = 2 * P / (dens * U ^ 3 * D.area)) (hPr : Pr = mu / (dens * alpha)) :
    St ≤ 1 / 2 * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * (ff / Pr) ^ (1 / 3 : ℝ) := by
  have h1 := theorem_5_2 H hPpos
  have hA := area_pos D
  have hqs := qStar_pos (P := P) H.alpha_pos H.mu_pos hA hPpos
  have hcube := qStar_cube (P := P) H.alpha_pos H.mu_pos hA hPpos.le
  have ha := H.alpha_pos
  have hm := H.mu_pos
  set K := Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num)
  set qs := qStar alpha mu D.area P
  have hroot : 1 / 2 * (ff / Pr) ^ (1 / 3 : ℝ) = qs / (U * D.area) := by
    have h2 : ff / Pr = (2 * (qs / (U * D.area))) ^ 3 := by
      rw [mul_pow, div_pow, hcube, hff, hPr]; field_simp; ring
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  calc St = q / (U * D.area) := hSt
    _ ≤ K * qs / (U * D.area) := by gcongr
    _ = K * (qs / (U * D.area)) := by ring
    _ = 1 / 2 * K * (ff / Pr) ^ (1 / 3 : ℝ) := by rw [← hroot]; ring

/-- Corollary 6.2, inequality (6.2): the power and the area that a heat `Q` per time needs. `rhoc` is the heat capacity
per volume and `Dt` the temperature difference `D`. -/
theorem corollary_6_2 {hW : ℝ} {W : EdgedWalls D rho hW} {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc) (hDt : 0 < Dt)
    (H : JointCase D alpha mu rho h c1 c2 W u T (Q / (rhoc * Dt)) P) (hPpos : 0 < P) :
    4 * mu / (alpha * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) ^ 3) * (Q / (rhoc * Dt)) ^ 3
      ≤ D.area ^ 2 * P := by
  have h1 := theorem_5_2 H hPpos
  have hA := area_pos D
  have hqs := qStar_pos (P := P) H.alpha_pos H.mu_pos hA hPpos
  have hcube := qStar_cube (P := P) H.alpha_pos H.mu_pos hA hPpos.le
  have ha := H.alpha_pos
  have hm := H.mu_pos
  set K := Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num)
  set qs := qStar alpha mu D.area P
  have hq : 0 < Q / (rhoc * Dt) := by positivity
  have hK : 0 < K := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hqs.le
    linarith
  have h2 : (Q / (rhoc * Dt)) ^ 3 ≤ K ^ 3 * (alpha * D.area ^ 2 * P / (4 * mu)) := by
    rw [← hcube, ← mul_pow]; exact pow_le_pow_left₀ hq.le h1 3
  calc 4 * mu / (alpha * K ^ 3) * (Q / (rhoc * Dt)) ^ 3
      ≤ 4 * mu / (alpha * K ^ 3) * (K ^ 3 * (alpha * D.area ^ 2 * P / (4 * mu))) := by gcongr
    _ = D.area ^ 2 * P := by field_simp

/-- Corollary 6.2, inequality (6.3): the power does not enter on this side. It holds for `P = 0` as well. -/
theorem corollary_6_2_finite (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc) (hDt : 0 < Dt)
    (hq0 : q = Q / (rhoc * Dt)) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {t : ℝ}
    (ht : t = tanh (q * h / (alpha * D.area))) :
    4 * mu / alpha * q ^ 3 * (t ^ 3 + 3 * t ^ 2 - 3 * t) ≤ D.area ^ 2 * P := by
  have hA := area_pos D
  have hqpos : 0 < q := by rw [hq0]; positivity
  have hk : 0 < q / (alpha * D.area) := by positivity
  have h1 := theorem_3_2_finite W hh halpha hmu hF hq hP hk
  have harg : q / (alpha * D.area) * h = q * h / (alpha * D.area) := by ring
  rw [harg, ← ht] at h1
  have htpos : 0 < t := by rw [ht]; exact tanh_pos' (by positivity)
  have e1 : alpha * D.area * (q / (alpha * D.area)) * ((1 - t ^ 2 / 3) / t) = q * (1 - t ^ 2 / 3) / t := by
    field_simp
  have e2 : P / (12 * mu * alpha * (q / (alpha * D.area)) ^ 2 * t ^ 2)
      = P * alpha * D.area ^ 2 / (12 * mu * q ^ 2 * t ^ 2) := by field_simp
  rw [e1, e2] at h1
  have h2 : q * (12 * mu * q ^ 2 * t ^ 2) ≤ q * (1 - t ^ 2 / 3) / t * (12 * mu * q ^ 2 * t ^ 2)
      + P * alpha * D.area ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 12 * mu * q ^ 2 * t ^ 2 by positivity)
    rw [add_mul, div_mul_cancel₀ (P * alpha * D.area ^ 2) (by positivity)] at h3
    exact h3
  have e3 : q * (1 - t ^ 2 / 3) / t * (12 * mu * q ^ 2 * t ^ 2) = 12 * mu * q ^ 3 * (t - t ^ 3 / 3) := by
    field_simp
  rw [e3] at h2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ halpha]
  nlinarith [h2]

/-- The limit `K` is smaller for a larger distance `h` and for a larger radius `R` (last sentence of Theorem 5.2). -/
theorem Kfactor_mono {AA ll : ℝ} {rho' h' : ℝ} {edges : Prop} (halpha : 0 < alpha) (hmu : 0 < mu) (hAA : 0 < AA)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho' : 0 ≤ rho') (hle : rho' ≤ rho) (hh : 0 < h) (hhle : h ≤ h') (hPP : 0 < P)
    (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    Kfactor alpha mu AA ll c1 c2 rho' h' P edges ≤ Kfactor alpha mu AA ll c1 c2 rho h P edges := by
  have hrho : 0 ≤ rho := hrho'.trans hle
  have hh' : 0 < h' := hh.trans_le hhle
  have hqs := qStar_pos (P := P) halpha hmu hAA hPP
  obtain ⟨⟨p, hp, hval⟩, -⟩ := Kfactor_isLeast (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho hh hPP hyes hno
  have hlow := (Kfactor_isLeast (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho' hh' hPP hyes hno).2
  obtain ⟨hk, h0, hph, hsm, hS⟩ := hp
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hSle : Sfun rho p.1 p.2 ≤ Sfun rho' p.1 p.2 := by
    unfold Sfun
    have h1 : p.1 * p.2 / (1 + p.2 * rho) ≤ p.1 * p.2 / (1 + p.2 * rho') := by gcongr
    have h2 : tanh (p.1 * p.2 / (1 + p.2 * rho)) ≤ tanh (p.1 * p.2 / (1 + p.2 * rho')) := by
      rcases h1.lt_or_eq with h3 | h3
      · have h4 : 0 < p.1 * p.2 / (1 + p.2 * rho') - p.1 * p.2 / (1 + p.2 * rho) := sub_pos.2 h3
        set aa := p.1 * p.2 / (1 + p.2 * rho)
        set bb := p.1 * p.2 / (1 + p.2 * rho')
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
        have h5 := Real.sinh_sub bb aa
        have h6 := Real.sinh_pos_iff.2 h4
        nlinarith
      · rw [h3]
    have h7 : 2 * log 2 * rho' / p.1 ≤ 2 * log 2 * rho / p.1 := by gcongr
    linarith
  have hS' : 0 < Sfun rho' p.1 p.2 := hS.trans_le hSle
  have hsm' : edges → 2 * p.2 * rho' < 1 := fun he ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) (hsm he)
  have hmem : p ∈ allowed rho' h' edges := ⟨hk, h0, hph.trans hhle, hsm', hS'⟩
  have hb : jointBound alpha mu AA ll c1 c2 rho' P p.1 p.2 ≤ jointBound alpha mu AA ll c1 c2 rho P p.1 p.2 := by
    have hll : 0 ≤ ll := by by_cases he : edges; exacts [(hyes he).le, (hno he).ge]
    unfold jointBound
    refine add_le_add ?_ ?_
    · gcongr
    · by_cases he : edges
      · have h1 := hsm he
        have h2 := hsm' he
        have hbf : bfun rho' p.2 ≤ bfun rho p.2 := by
          unfold bfun
          refine Real.sqrt_le_sqrt ?_
          have h3 : 0 < 1 - 2 * p.2 * rho := by linarith
          gcongr
        have hb0 : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
        gcongr
      · simp [hno he]
  have h1 := (hlow (mem_image_of_mem _ hmem)).trans hb
  simp only at hval
  rw [hval] at h1
  exact le_of_mul_le_mul_right h1 hqs

/-- Eight times the power at most doubles the limit `K q_*` (title and introduction). -/
theorem limit_eight {AA ll : ℝ} {edges : Prop} (halpha : 0 < alpha) (hmu : 0 < mu) (hAA : 0 < AA)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho) (hh : 0 < h) (hPP : 0 < P)
    (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    Kfactor alpha mu AA ll c1 c2 rho h (8 * P) edges * qStar alpha mu AA (8 * P)
      ≤ 2 * (Kfactor alpha mu AA ll c1 c2 rho h P edges * qStar alpha mu AA P) := by
  have h1 := Kfactor_antitone (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho hh hPP hyes hno
    (show P ≤ 8 * P by linarith)
  have hqs := qStar_pos (P := P) halpha hmu hAA hPP
  have h8 : qStar alpha mu AA (8 * P) = 2 * qStar alpha mu AA P := by
    have h2 : alpha * AA ^ 2 * (8 * P) / (4 * mu) = 2 ^ 3 * (alpha * AA ^ 2 * P / (4 * mu)) := by ring
    rw [qStar, qStar, h2, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8]
  nlinarith

end HeatLimit
