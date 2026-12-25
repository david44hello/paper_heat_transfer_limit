-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Instant
public import HeatLimit.Shrink

/-! # Theorems 3.2, 4.1, 5.1 and 5.2 -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h k : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P : ℝ}

theorem powerRate_nonneg (hmu : 0 < mu) (t : ℝ) : 0 ≤ powerRate D mu u t :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ strainSq_nonneg _ x)

theorem IsMean.nonneg {ff : ℝ → ℝ} {m1 : ℝ} (h1 : IsMean ff m1) (hnn : ∀ t > 0, 0 ≤ ff t) : 0 ≤ m1 := by
  have h0 : IsMean (fun _ : ℝ ↦ (0 : ℝ)) 0 := ⟨fun _ _ ↦ by simp, by simp⟩
  exact h0.mono h1 hnn

theorem area_pos (D : Device) : 0 < D.area := ENNReal.toReal_pos D.area_ne_zero D.area_ne_top

/-- The average of `EdgedWalls.instant`. -/
theorem EdgedWalls.mean_bound (W : EdgedWalls D rho h) (hF : IsHeatFlow D alpha u T) (halpha : 0 < alpha)
    (hmu : 0 < mu) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P)
    (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 0 < W.num → 2 * h * rho < 1)
    (hT : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1) {c1 c2 I2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) (hI2 : 0 ≤ I2)
    (hI2' : ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) ≤ ENNReal.ofReal I2) :
    q ≤ alpha * (D.area * I2 + c1 * W.totalLength) / Gam k rho h ^ 2
      + 1 / (12 * mu * alpha * k ^ 2 * Gam k rho h ^ 2) * P
      + bfun rho h * c2 / (2 * k * Gam k rho h) * √(W.totalLength / mu) * √P := by
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  refine mean_le hq hP (storage_mean hF (trial_isWeight hk hrho hh (W.delta_lipschitz hrho hh hsmall))) ?_
    (fun t _ ↦ powerRate_nonneg hmu t)
    (fun t ht ↦ W.instant hF halpha hmu hk hrho hh hsmall hT hc1 hc2 hc1' hc2' hI2 hI2' ht)
  have : 0 ≤ bfun rho h := Real.sqrt_nonneg _
  positivity

theorem qStar_pos (halpha : 0 < alpha) (hmu : 0 < mu) {AA : ℝ} (hAA : 0 < AA) (hPP : 0 < P) :
    0 < qStar alpha mu AA P := Real.rpow_pos_of_pos (by positivity) _

theorem qStar_cube (halpha : 0 < alpha) (hmu : 0 < mu) {AA : ℝ} (hAA : 0 < AA) (hPP : 0 ≤ P) :
    qStar alpha mu AA P ^ 3 = alpha * AA ^ 2 * P / (4 * mu) := by
  rw [qStar, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem tanh_pos' {z : ℝ} (hz : 0 < z) : 0 < tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hz) (Real.cosh_pos z)

/-- `t - t³ / 3 ≤ 2 / 3` for `0 ≤ t ≤ 1`. -/
theorem sub_cube_le {t : ℝ} (h0 : 0 ≤ t) : t - t ^ 3 / 3 ≤ 2 / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by linarith : (0 : ℝ) ≤ t + 2)]

/-- Theorem 3.2, inequality (3.2), for walls without edges that are flat or bend towards the fluid. -/
theorem theorem_3_2_finite (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P)
    (hk : 0 < k) :
    q ≤ alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2) := by
  have ht : 0 < tanh (k * h) := tanh_pos' (by positivity)
  have ht1 : tanh (k * h) < 1 := Real.tanh_lt_one _
  have hI2 : 0 ≤ k * (tanh (k * h) - tanh (k * h) ^ 3 / 3) := by
    refine mul_nonneg hk.le ?_
    nlinarith [mul_pos ht (by nlinarith : 0 < 1 - tanh (k * h) ^ 2 / 3)]
  have hmain := W.toEdged.mean_bound (c1 := 0) (c2 := 0) hF halpha hmu hq hP hk le_rfl hh
    (fun h0 ↦ absurd h0 (lt_irrefl 0)) (fun h0 ↦ absurd h0 (lt_irrefl 0)) le_rfl le_rfl
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hI2 (by
      rw [← lintegral_prof_sq_flat k h hk hh]
      exact le_of_eq (by simp))
  rw [Gam_flat] at hmain
  refine hmain.trans (le_of_eq ?_)
  field_simp
  ring

/-- Theorem 3.2, inequality (3.3), with any number `P` that is not smaller than the power `P1`. -/
theorem theorem_3_2_le (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) {P1 : ℝ} (hP : IsMean (powerRate D mu u) P1)
    (hle : P1 ≤ P) (hPpos : 0 < P) :
    q ≤ qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) / sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2 := by
  have hA := area_pos D
  have hqs := qStar_pos halpha hmu hA hPpos
  have hcube := qStar_cube halpha hmu hA hPpos.le
  set qs := qStar alpha mu D.area P
  have hk : 0 < qs / (alpha * D.area) := by positivity
  have hth : 0 < tanh (qs / (alpha * D.area) * h) := tanh_pos' (by positivity)
  have hmain := (theorem_3_2_finite W hh halpha hmu hF hq hP hk).trans
    (add_le_add_right (div_le_div_of_nonneg_right hle (by positivity)) _)
  have harg : h / (alpha * D.area / qs) = qs / (alpha * D.area) * h := by field_simp
  rw [harg]
  set z := qs / (alpha * D.area) * h with hz
  have hzpos : 0 < z := by positivity
  have ht : 0 < tanh z := tanh_pos' hzpos
  have hcoth : cosh z / sinh z = 1 / tanh z := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [hcoth]
  have hPeq : P = 4 * mu * qs ^ 3 / (alpha * D.area ^ 2) := by rw [hcube]; field_simp
  have e1 : P / (12 * mu * alpha * (qs / (alpha * D.area)) ^ 2 * tanh z ^ 2) = qs / 3 / tanh z ^ 2 := by
    rw [hPeq]; field_simp; ring
  have e2 : alpha * D.area * (qs / (alpha * D.area)) * ((1 - tanh z ^ 2 / 3) / tanh z)
      = qs * (tanh z - tanh z ^ 3 / 3) / tanh z ^ 2 := by field_simp
  rw [e1, e2] at hmain
  refine hmain.trans ?_
  rw [← add_div, one_div, inv_pow, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sub_cube_le ht.le]

/-- Theorem 3.2, inequality (3.3). -/
theorem theorem_3_2 (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P)
    (hPpos : 0 < P) :
    q ≤ qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) / sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2 :=
  theorem_3_2_le W hh halpha hmu hF hq hP le_rfl hPpos

/-- The numbers `c₁`, `c₂` are positive. -/
theorem EdgeKind.c1_pos (kd : EdgeKind) : 0 < kd.c1 := by cases kd <;> norm_num [EdgeKind.c1]

theorem EdgeKind.c2_pos (kd : EdgeKind) : 0 < kd.c2 := by cases kd <;> norm_num [EdgeKind.c2]

/-- Theorem 4.1, inequality (4.1). The walls may have rims, square edges and edges of thin plates; `c1`, `c2` are the
largest constants of the kinds that occur (or any larger numbers). -/
theorem theorem_4_1_finite (W : EdgedWalls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hT : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) (hk : 0 < k) :
    q ≤ alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)
      + c1 * alpha * W.totalLength / tanh (k * h) ^ 2
      + c2 / (2 * k * tanh (k * h)) * √(W.totalLength * P / mu) := by
  have ht : 0 < tanh (k * h) := tanh_pos' (by positivity)
  have ht1 : tanh (k * h) < 1 := Real.tanh_lt_one _
  have hI2 : 0 ≤ k * (tanh (k * h) - tanh (k * h) ^ 3 / 3) := by
    refine mul_nonneg hk.le ?_
    nlinarith [mul_pos ht (by nlinarith : 0 < 1 - tanh (k * h) ^ 2 / 3)]
  have hmain := W.mean_bound (c1 := c1) (c2 := c2) hF halpha hmu hq hP hk le_rfl hh
    (fun _ ↦ by norm_num) (fun _ ↦ hT) hc1 hc2 hc1' hc2' hI2 (by
      rw [← lintegral_prof_sq_flat k h hk hh]
      exact le_of_eq (by simp))
  rw [Gam_flat] at hmain
  have hb : bfun 0 h = 1 := by simp [bfun]
  have hll : 0 ≤ W.totalLength := Finset.sum_nonneg fun i _ ↦ (W.edge i).length_pos.le
  have hroot : √(W.totalLength / mu) * √P = √(W.totalLength * P / mu) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [hb, mul_assoc _ √(W.totalLength / mu) √P, hroot] at hmain
  refine hmain.trans (le_of_eq ?_)
  field_simp
  ring

/-- With the numbers of the paper: rims, square edges, thin plates. If one kind occurs, its own constants serve. -/
theorem theorem_4_1 (W : EdgedWalls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hT : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) (hPpos : 0 < P) :
    q ≤ (qStar alpha mu D.area P + c2 * √(alpha * W.totalLength * qStar alpha mu D.area P) + c1 * alpha * W.totalLength) *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) / sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2 := by
  have hA := area_pos D
  have hqs := qStar_pos halpha hmu hA hPpos
  have hcube := qStar_cube halpha hmu hA hPpos.le
  have hll : 0 ≤ W.totalLength := Finset.sum_nonneg fun i _ ↦ (W.edge i).length_pos.le
  set qs := qStar alpha mu D.area P
  have hk : 0 < qs / (alpha * D.area) := by positivity
  have hmain := theorem_4_1_finite W hh halpha hmu hF hT hq hP hc1 hc2 hc1' hc2' hk
  have harg : h / (alpha * D.area / qs) = qs / (alpha * D.area) * h := by field_simp
  rw [harg]
  set z := qs / (alpha * D.area) * h with hz
  have hzpos : 0 < z := by positivity
  have ht : 0 < tanh z := tanh_pos' hzpos
  have ht1 : tanh z < 1 := Real.tanh_lt_one _
  have hcoth : cosh z / sinh z = 1 / tanh z := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  rw [hcoth]
  have hPeq : P = 4 * mu * qs ^ 3 / (alpha * D.area ^ 2) := by rw [hcube]; field_simp
  have e1 : P / (12 * mu * alpha * (qs / (alpha * D.area)) ^ 2 * tanh z ^ 2) = qs / 3 / tanh z ^ 2 := by
    rw [hPeq]; field_simp; ring
  have e2 : alpha * D.area * (qs / (alpha * D.area)) * ((1 - tanh z ^ 2 / 3) / tanh z)
      = qs * (tanh z - tanh z ^ 3 / 3) / tanh z ^ 2 := by field_simp
  have e3 : √(W.totalLength * P / mu) = 2 * (qs / (alpha * D.area)) * √(alpha * W.totalLength * qs) := by
    rw [show W.totalLength * P / mu = (2 * (qs / (alpha * D.area))) ^ 2 * (alpha * W.totalLength * qs) by
      rw [hPeq]; field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have e4 : c2 / (2 * (qs / (alpha * D.area)) * tanh z) * √(W.totalLength * P / mu)
      = c2 * √(alpha * W.totalLength * qs) * tanh z / tanh z ^ 2 := by
    rw [e3]; field_simp
  rw [e1, e2, e4, ← add_div, ← add_div, ← add_div] at hmain
  refine hmain.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : qs * (tanh z - tanh z ^ 3 / 3) + qs / 3 ≤ qs := by nlinarith [sub_cube_le ht.le]
  have h2 : c2 * √(alpha * W.totalLength * qs) * tanh z ≤ c2 * √(alpha * W.totalLength * qs) :=
    mul_le_of_le_one_right (by positivity) ht1.le
  linarith

/-- Theorem 5.2, inequality (5.4), for one allowed pair `(k, h')`. Without edges the total length is 0. -/
theorem EdgedWalls.joint_bound (W : EdgedWalls D rho h) (halpha : 0 < alpha) (hmu : 0 < mu) (hrho : 0 ≤ rho)
    (hF : IsHeatFlow D alpha u T) (hT : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) {p : ℝ × ℝ}
    (hp : p ∈ allowed rho h (0 < W.num)) :
    q ≤ jointBound alpha mu D.area W.totalLength c1 c2 rho P p.1 p.2 := by
  obtain ⟨hk, h0, hle, hsm, hS⟩ := hp
  have hA := area_pos D
  have hll : 0 ≤ W.totalLength := Finset.sum_nonneg fun i _ ↦ (W.edge i).length_pos.le
  have hPnn : 0 ≤ P := hP.nonneg fun t _ ↦ powerRate_nonneg hmu t
  have hmain := (W.shrink hle h0).mean_bound (c1 := c1) (c2 := c2) (I2 := 2 / 3 * p.1) hF halpha hmu hq hP hk hrho h0
    hsm hT hc1 hc2 hc1' hc2' (by positivity) (lintegral_prof_sq_curved p.1 rho p.2 hk hrho h0)
  rw [W.shrink_totalLength hle h0] at hmain
  have hSle : Sfun rho p.1 p.2 ≤ Gam p.1 rho p.2 := by
    refine le_trans (le_of_eq ?_) (le_Gam p.1 rho p.2 hk hrho h0)
    rw [Sfun, xi]
    congr 2
    rw [mul_comm rho p.2, mul_div_assoc]
  have hS0 : 0 < Gam p.1 rho p.2 := hS.trans_le hSle
  have hb : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
  have hroot : √(W.totalLength / mu) * √P = √(W.totalLength * P / mu) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [mul_assoc _ √(W.totalLength / mu) √P, hroot] at hmain
  refine hmain.trans ?_
  rw [jointBound]
  refine add_le_add ?_ ?_
  · have h1 : alpha * (D.area * (2 / 3 * p.1) + c1 * W.totalLength) / Gam p.1 rho p.2 ^ 2
        + 1 / (12 * mu * alpha * p.1 ^ 2 * Gam p.1 rho p.2 ^ 2) * P
        = 1 / Gam p.1 rho p.2 ^ 2 *
          (2 / 3 * alpha * D.area * p.1 + P / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * W.totalLength) := by
      field_simp
      ring
    rw [h1]
    gcongr
  · gcongr

/-- Theorem 5.1, inequality (5.1): walls without edges that may bend away from the fluid with radii of at least `R`. -/
theorem theorem_5_1_finite {R : ℝ} (hR : 0 < R) (W : Walls D (1 / R) h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P)
    (hk : 0 < k) (hS : 0 < tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R)) :
    q ≤ 1 / (tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R)) ^ 2 *
      (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2)) := by
  have hSeq : Sfun (1 / R) k h = tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R) := by
    rw [Sfun]; congr 1
    · congr 2; ring
    · field_simp
  have hmem : ((k, h) : ℝ × ℝ) ∈ allowed (1 / R) h (0 < W.toEdged.num) :=
    ⟨hk, hh, le_rfl, fun h0 ↦ absurd h0 (lt_irrefl 0), by rw [hSeq]; exact hS⟩
  have hmain := W.toEdged.joint_bound (c1 := 0) (c2 := 0) halpha hmu (by positivity) hF
    (fun h0 ↦ absurd h0 (lt_irrefl 0)) hq hP le_rfl le_rfl (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hmem
  rw [jointBound, hSeq] at hmain
  simpa using hmain

/-- Theorem 5.1, inequality (5.2). -/
theorem theorem_5_1 {R : ℝ} (hR : 0 < R) (W : Walls D (1 / R) h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P)
    (hPpos : 0 < P) {lam : ℝ} (hlam : lam = alpha * D.area / qStar alpha mu D.area P)
    (hS : 0 < tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R) :
    q ≤ qStar alpha mu D.area P / (tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R) ^ 2 := by
  have hA := area_pos D
  have hqs := qStar_pos halpha hmu hA hPpos
  have hcube := qStar_cube halpha hmu hA hPpos.le
  set qs := qStar alpha mu D.area P
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hSeq : tanh (1 / lam * h / (1 + h / R)) - 2 * log 2 / (1 / lam * R)
      = tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R := by
    congr 1
    · congr 2; ring
    · field_simp
  have hmain := theorem_5_1_finite hR W hh halpha hmu hF hq hP (k := 1 / lam) (by positivity) (by rw [hSeq]; exact hS)
  rw [hSeq] at hmain
  refine hmain.trans (le_of_eq ?_)
  have hPeq : P = 4 * mu * qs ^ 3 / (alpha * D.area ^ 2) := by rw [hcube]; field_simp
  have e1 : 2 / 3 * alpha * D.area * (1 / lam) + P / (12 * mu * alpha * (1 / lam) ^ 2) = qs := by
    rw [hPeq, hlam]; field_simp; ring
  rw [e1]; ring

section Kfactor

variable {AA ll c1 c2 : ℝ} {edges : Prop}

/-- `K q_*` is the smallest value of the right side of (5.4), and this value is taken. -/
theorem Kfactor_isLeast (halpha : 0 < alpha) (hmu : 0 < mu) (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hPP : 0 < P) (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    IsLeast ((fun p : ℝ × ℝ ↦ jointBound alpha mu AA ll c1 c2 rho P p.1 p.2) '' allowed rho h edges)
      (Kfactor alpha mu AA ll c1 c2 rho h P edges * qStar alpha mu AA P) := by
  obtain ⟨p, hp, hmin⟩ := exists_min alpha mu AA ll c1 c2 rho h P edges halpha hmu hAA hc1 hc2 hrho hh hPP hyes hno
  have hleast : IsLeast ((fun p : ℝ × ℝ ↦ jointBound alpha mu AA ll c1 c2 rho P p.1 p.2) '' allowed rho h edges)
      (jointBound alpha mu AA ll c1 c2 rho P p.1 p.2) :=
    ⟨mem_image_of_mem _ hp, by rintro _ ⟨p', hp', rfl⟩; exact hmin p' hp'⟩
  rw [Kfactor, hleast.csInf_eq, div_mul_cancel₀ _ (qStar_pos halpha hmu hAA hPP).ne']
  exact hleast

/-- `K` does not grow with `P`. -/
theorem Kfactor_antitone (halpha : 0 < alpha) (hmu : 0 < mu) (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hPP : 0 < P) (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) {P' : ℝ}
    (hle : P ≤ P') :
    Kfactor alpha mu AA ll c1 c2 rho h P' edges ≤ Kfactor alpha mu AA ll c1 c2 rho h P edges := by
  have hll : 0 ≤ ll := by by_cases he : edges; exacts [(hyes he).le, (hno he).ge]
  have hP' : 0 < P' := hPP.trans_le hle
  have hm : 1 ≤ P' / P := (one_le_div hPP).2 hle
  have hm0 : 0 ≤ P' / P := zero_le_one.trans hm
  obtain ⟨⟨p, hp, hval⟩, -⟩ := Kfactor_isLeast (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho hh hPP hyes hno
  have hlow := (Kfactor_isLeast (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho hh hP' hyes hno).2
  obtain ⟨hmem, hbound⟩ := jointBound_scale alpha mu AA ll c1 c2 rho h P (P' / P) edges halpha hmu hAA hc1 hc2 hrho
    hPP hm hll p hp
  have h1 := hlow (mem_image_of_mem _ hmem)
  rw [div_mul_cancel₀ _ hPP.ne'] at hbound
  have hq : qStar alpha mu AA P' = (P' / P) ^ (1 / 3 : ℝ) * qStar alpha mu AA P := by
    rw [qStar, qStar, ← Real.mul_rpow hm0 (by positivity)]
    congr 1; field_simp
  have hq0 := qStar_pos halpha hmu hAA hPP
  have hr : 0 < (P' / P) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : Kfactor alpha mu AA ll c1 c2 rho h P' edges * qStar alpha mu AA P'
      ≤ (P' / P) ^ (1 / 3 : ℝ) * (Kfactor alpha mu AA ll c1 c2 rho h P edges * qStar alpha mu AA P) := by
    rw [← hval]; exact h1.trans hbound
  rw [hq] at h2
  have h3 : ((P' / P) ^ (1 / 3 : ℝ) * qStar alpha mu AA P) * Kfactor alpha mu AA ll c1 c2 rho h P' edges
      ≤ ((P' / P) ^ (1 / 3 : ℝ) * qStar alpha mu AA P) * Kfactor alpha mu AA ll c1 c2 rho h P edges := by
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The explicit bound (5.6), with `λ = alpha A / q_*`, for every `h'` for which the pair `(1/λ, h')` is allowed. -/
theorem Kfactor_le (halpha : 0 < alpha) (hmu : 0 < mu) (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hPP : 0 < P) (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) {lam hp : ℝ}
    (hlam : lam = alpha * AA / qStar alpha mu AA P) (h0 : 0 < hp) (hle : hp ≤ h) (hR : edges → 2 * hp * rho < 1)
    (hS : 0 < tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho) :
    Kfactor alpha mu AA ll c1 c2 rho h P edges
      ≤ (1 + bfun rho hp * c2 * √(lam * ll / AA) + c1 * lam * ll / AA) /
        (tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho) ^ 2 := by
  have hll : 0 ≤ ll := by by_cases he : edges; exacts [(hyes he).le, (hno he).ge]
  have hq0 := qStar_pos (P := P) halpha hmu hAA hPP
  have hSeq : Sfun rho (qStar alpha mu AA P / (alpha * AA)) hp
      = tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho := by
    rw [Sfun, hlam]; congr 1
    · congr 2; field_simp
    · field_simp
  have hmem : ((qStar alpha mu AA P / (alpha * AA), hp) : ℝ × ℝ) ∈ allowed rho h edges :=
    ⟨by positivity, h0, hle, hR, by rw [hSeq]; exact hS⟩
  have h1 := (Kfactor_isLeast (alpha := alpha) (mu := mu) halpha hmu hAA hc1 hc2 hrho hh hPP hyes hno).2
    (mem_image_of_mem _ hmem)
  have h2 := jointBound_at_lambda alpha mu AA ll c1 c2 rho h P hp edges halpha hmu hAA hc1 hc2 hrho hPP hll hmem
  rw [hSeq, ← hlam] at h2
  have h3 := h1.trans h2
  rw [mul_comm] at h3
  have h4 := le_of_mul_le_mul_left h3 hq0
  simpa [mul_div_assoc] using h4

end Kfactor

/-- Inequality (5.4) for all allowed pairs `(k, h')`. -/
theorem JointCase.bound {hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P)
    {p : ℝ × ℝ} (hp : p ∈ allowed rho h (0 < W.num)) :
    q ≤ jointBound alpha mu D.area W.totalLength c1 c2 rho P p.1 p.2 := by
  refine W.joint_bound H.alpha_pos H.mu_pos H.rho_nonneg H.flow H.temp_mem H.heat_mean H.power_mean H.c1_pos.le
    H.c2_pos.le H.c1_ge H.c2_ge ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2⟩
  rcases H.height with h1 | ⟨h1, h2⟩
  · exact hp.2.2.1.trans h1
  · have h3 := hp.2.2.2.1 h1
    by_contra hlt
    have h4 : hW ≤ p.2 := (not_le.1 hlt).le
    nlinarith [mul_le_mul_of_nonneg_right h4 H.rho_nonneg]

/-- Theorem 5.2, without the statements on `K`: inequality (5.4) for all allowed `k` and `h'`. -/
theorem theorem_5_2_finite {hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P)
    {hp : ℝ} (hk : 0 < k) (h0 : 0 < hp) (hle : hp ≤ h) (hR : 0 < W.num → 2 * hp * rho < 1)
    (hS : 0 < tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k) :
    q ≤ 1 / (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k) ^ 2 *
          (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2) + c1 * alpha * W.totalLength)
        + √((1 + hp * rho) / (1 - 2 * hp * rho)) * c2 /
          (2 * k * (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k)) * √(W.totalLength * P / mu) :=
  H.bound (p := (k, hp)) ⟨hk, h0, hle, hR, hS⟩

theorem EdgedWalls.totalLength_pos (W : EdgedWalls D rho h) (hn : 0 < W.num) : 0 < W.totalLength :=
  Finset.sum_pos (fun i _ ↦ (W.edge i).length_pos) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem EdgedWalls.totalLength_zero (W : EdgedWalls D rho h) (hn : ¬ 0 < W.num) : W.totalLength = 0 :=
  Finset.sum_eq_zero fun i _ ↦ absurd (Nat.pos_of_ne_zero fun h0 ↦ by have := i.2; omega) hn

/-- Theorem 5.2, inequality (5.5): `q ≤ K q_*`. -/
theorem theorem_5_2 {hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P)
    (hPpos : 0 < P) :
    q ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P := by
  obtain ⟨⟨p, hp, hval⟩, -⟩ := Kfactor_isLeast H.alpha_pos H.mu_pos (area_pos D) H.c1_pos H.c2_pos H.rho_nonneg
    H.h_pos hPpos W.totalLength_pos W.totalLength_zero
  rw [← hval]
  exact H.bound hp

end HeatLimit
