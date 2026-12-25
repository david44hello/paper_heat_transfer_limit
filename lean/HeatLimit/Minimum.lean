-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # The factor `K` of Theorem 5.2 -/

@[expose] public section

namespace HeatLimit

open Set Real Filter Topology

/-! ### Private helper lemmas on `tanh` and `Sfun` -/

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have hexp : exp (2 * x) = exp x * exp x := by
    rw [← exp_add]; ring_nf
  have hinv : exp (-x) = (exp x)⁻¹ := exp_neg x
  have hpos : 0 < exp x := exp_pos x
  have hpos2 : 0 < exp (2 * x) + 1 := by positivity
  have hden : (exp x + exp (-x)) / 2 ≠ 0 := by
    rw [hinv]
    have : 0 < exp x + (exp x)⁻¹ := by positivity
    linarith
  rw [hexp, hinv]
  field_simp
  ring

private lemma continuous_tanh_aux : Continuous tanh := by
  have heq : tanh = fun x : ℝ => 1 - 2 / (exp (2 * x) + 1) := by
    ext x; exact tanh_eq_one_sub_two_div x
  rw [heq]
  refine continuous_const.sub (continuous_const.div ?_ ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  · intro x; positivity

private lemma tanh_mono_aux : Monotone tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub_two_div x, tanh_eq_one_sub_two_div y]
  have h1 : exp (2 * x) + 1 ≤ exp (2 * y) + 1 := by
    have : exp (2 * x) ≤ exp (2 * y) := exp_le_exp.mpr (by linarith)
    linarith
  have h2 : 2 / (exp (2 * y) + 1) ≤ 2 / (exp (2 * x) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
  linarith

private lemma tendsto_tanh_atTop_aux : Tendsto tanh atTop (𝓝 1) := by
  have heq : tanh = fun x : ℝ => 1 - 2 / (exp (2 * x) + 1) := by
    ext x; exact tanh_eq_one_sub_two_div x
  rw [heq]
  have h1 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have h2 : Tendsto (fun x : ℝ => exp (2 * x)) atTop atTop :=
    tendsto_exp_atTop.comp h1
  have h3 : Tendsto (fun x : ℝ => exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 h2
  have h4 : Tendsto (fun x : ℝ => 2 / (exp (2 * x) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h3
  simpa using tendsto_const_nhds.sub h4

private lemma tanh_le_one_aux (x : ℝ) : tanh x ≤ 1 := by
  rw [tanh_eq_sinh_div_cosh, div_le_one (cosh_pos x)]
  rw [sinh_eq, cosh_eq]
  have h1 : -exp (-x) ≤ exp (-x) := neg_le_self (exp_nonneg (-x))
  linarith

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos x)]
  let g := fun t : ℝ => t * cosh t - sinh t
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : ∀ t, HasDerivAt g (t * sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun t => t * cosh t) (1 * cosh t + t * sinh t) t :=
      (hasDerivAt_id t).mul (hasDerivAt_cosh t)
    have h2 : HasDerivAt sinh (cosh t) t := hasDerivAt_sinh t
    convert h1.sub h2 using 1
    ring
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hgd t).deriv]
      have hs : 0 ≤ sinh t := by
        rw [sinh_eq]
        have : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith [mem_Ioi.mp ht])
        linarith
      exact mul_nonneg (le_of_lt ht) hs
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hx_mem : x ∈ Ici (0 : ℝ) := hx
  have hgx : g 0 ≤ g x := hg_mono h0_mem hx_mem hx
  rw [hg0] at hgx
  dsimp [g] at hgx
  linarith

private lemma Sfun_le_one {rho k hp : ℝ} (hrho : 0 ≤ rho) (hk : 0 < k) :
    Sfun rho k hp ≤ 1 := by
  unfold Sfun
  have h1 : tanh (k * hp / (1 + hp * rho)) ≤ 1 := tanh_le_one_aux _
  have h2 : 0 ≤ 2 * log 2 * rho / k := by
    have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
    positivity
  linarith

private lemma Sfun_le_khp {rho k hp : ℝ} (hrho : 0 ≤ rho) (hk : 0 < k) (hhp : 0 < hp) :
    Sfun rho k hp ≤ k * hp := by
  unfold Sfun
  have hden : 1 ≤ 1 + hp * rho := by linarith [mul_nonneg hhp.le hrho]
  have hden_pos : 0 < 1 + hp * rho := by linarith
  have hx : 0 ≤ k * hp / (1 + hp * rho) := by positivity
  have h1 : tanh (k * hp / (1 + hp * rho)) ≤ k * hp / (1 + hp * rho) :=
    tanh_le_self_of_nonneg hx
  have h2 : k * hp / (1 + hp * rho) ≤ k * hp :=
    div_le_self (by positivity) hden
  have h3 : 0 ≤ 2 * log 2 * rho / k := by
    have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
    positivity
  linarith

private lemma Sfun_mono_k {rho k1 k2 hp : ℝ} (hrho : 0 ≤ rho) (hk1 : 0 < k1)
    (hhp : 0 < hp) (hk : k1 ≤ k2) :
    Sfun rho k1 hp ≤ Sfun rho k2 hp := by
  have hden : 0 < 1 + hp * rho := by linarith [mul_nonneg hhp.le hrho]
  unfold Sfun
  have h1 : tanh (k1 * hp / (1 + hp * rho)) ≤ tanh (k2 * hp / (1 + hp * rho)) := by
    apply tanh_mono_aux
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right hk hhp.le
  have hlog : 0 ≤ 2 * log 2 * rho := by
    have : 0 ≤ log 2 := log_nonneg (by norm_num)
    positivity
  have h2 : 2 * log 2 * rho / k2 ≤ 2 * log 2 * rho / k1 :=
    div_le_div_of_nonneg_left hlog hk1 hk
  linarith

private lemma tendsto_Sfun_atTop {rho hp : ℝ} (hhp : 0 < hp) (hrho : 0 ≤ rho) :
    Tendsto (fun k => Sfun rho k hp) atTop (𝓝 1) := by
  unfold Sfun
  have hden : 0 < 1 + hp * rho := by linarith [mul_nonneg hhp.le hrho]
  have hc : 0 < hp / (1 + hp * rho) := div_pos hhp hden
  have h_lin : Tendsto (fun k : ℝ => k * hp / (1 + hp * rho)) atTop atTop := by
    have heq : (fun k : ℝ => k * hp / (1 + hp * rho)) = (fun k : ℝ => k * (hp / (1 + hp * rho))) := by
      ext k; ring
    rw [heq]
    exact Tendsto.atTop_mul_const hc tendsto_id
  have h_tanh : Tendsto (fun k : ℝ => tanh (k * hp / (1 + hp * rho))) atTop (𝓝 1) :=
    tendsto_tanh_atTop_aux.comp h_lin
  have h_div : Tendsto (fun k : ℝ => 2 * log 2 * rho / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using h_tanh.sub h_div

private lemma exists_allowed (rho h : ℝ) (edges : Prop) (hrho : 0 ≤ rho) (hh : 0 < h) :
    ∃ p, p ∈ allowed rho h edges := by
  let h1 := min h (1 / (4 * rho + 1))
  have hh1_pos : 0 < h1 := by
    apply lt_min hh
    positivity
  have hh1_le : h1 ≤ h := min_le_left _ _
  have hh1_rho : 2 * h1 * rho < 1 := by
    have hle : h1 ≤ 1 / (4 * rho + 1) := min_le_right _ _
    have hden : 0 < 4 * rho + 1 := by positivity
    calc 2 * h1 * rho ≤ 2 * (1 / (4 * rho + 1)) * rho := by
          nlinarith
      _ = 2 * rho / (4 * rho + 1) := by ring
      _ < 1 := by
          rw [div_lt_one hden]
          linarith
  have htend := tendsto_Sfun_atTop hh1_pos hrho
  have hev : ∀ᶠ k in atTop, (1 / 2 : ℝ) < Sfun rho k h1 :=
    htend.eventually (lt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k in atTop, (1 : ℝ) < k := eventually_gt_atTop 1
  obtain ⟨k0, hk0S, hk01⟩ := (hev.and hev2).exists
  refine ⟨(k0, h1), ?_⟩
  refine ⟨by linarith, hh1_pos, hh1_le, fun _ => hh1_rho, by linarith⟩

/-! ### Proofs of `jointBound_scale` and `jointBound_at_lambda` -/

/-- Theorem 5.2, step 10: with `m P` for `P` and `m ^ (1/3) k` for `k` the right side grows at most by `m ^ (1/3)`. -/
theorem jointBound_scale (alpha mu AA ll c1 c2 rho h PP mm : ℝ) (edges : Prop) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho) (hPP : 0 < PP) (hmm : 1 ≤ mm)
    (hll : 0 ≤ ll) (p : ℝ × ℝ) (hp : p ∈ allowed rho h edges) :
    (mm ^ (1 / 3 : ℝ) * p.1, p.2) ∈ allowed rho h edges ∧
    jointBound alpha mu AA ll c1 c2 rho (mm * PP) (mm ^ (1 / 3 : ℝ) * p.1) p.2
      ≤ mm ^ (1 / 3 : ℝ) * jointBound alpha mu AA ll c1 c2 rho PP p.1 p.2 := by
  rcases hp with ⟨hk, hhp_pos, hhp_le, hedges, hS⟩
  set r := mm ^ (1 / 3 : ℝ)
  have hmm_pos : 0 < mm := lt_of_lt_of_le zero_lt_one hmm
  have hr_ge : 1 ≤ r := one_le_rpow hmm (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hr3 : r ^ 3 = mm := by
    dsimp [r]
    rw [← rpow_natCast, ← rpow_mul hmm_pos.le]
    norm_num
  have hr2 : r ^ 2 = mm ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [← rpow_natCast, ← rpow_mul hmm_pos.le]
    norm_num
  have hk' : 0 < r * p.1 := mul_pos hr_pos hk
  have hkle : p.1 ≤ r * p.1 := le_mul_of_one_le_left hk.le hr_ge
  have hS_mono : Sfun rho p.1 p.2 ≤ Sfun rho (r * p.1) p.2 :=
    Sfun_mono_k hrho hk hhp_pos hkle
  have hS' : 0 < Sfun rho (r * p.1) p.2 := lt_of_lt_of_le hS hS_mono
  refine ⟨⟨hk', hhp_pos, hhp_le, hedges, hS'⟩, ?_⟩
  unfold jointBound
  set S1 := Sfun rho p.1 p.2
  set S2 := Sfun rho (r * p.1) p.2
  have hS1_sq : S1 ^ 2 ≤ S2 ^ 2 := sq_le_sq' (by linarith) hS_mono
  have h_invS2 : 1 / S2 ^ 2 ≤ 1 / S1 ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hS) hS1_sq
  have ht1 : 2 / 3 * alpha * AA * (r * p.1) = r * (2 / 3 * alpha * AA * p.1) := by ring
  have ht2 : mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) = r * (PP / (12 * mu * alpha * p.1 ^ 2)) := by
    rw [← hr3]
    field_simp
  have ht3 : c1 * alpha * ll ≤ r * (c1 * alpha * ll) :=
    le_mul_of_one_le_left (by positivity) hr_ge
  have hsum_le : 2 / 3 * alpha * AA * (r * p.1) + mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) + c1 * alpha * ll
      ≤ r * (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll) := by
    rw [ht1, ht2]
    linarith
  have hsum_nonneg : 0 ≤ 2 / 3 * alpha * AA * (r * p.1) + mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) + c1 * alpha * ll := by
    positivity
  have hpart1 : 1 / S2 ^ 2 * (2 / 3 * alpha * AA * (r * p.1) + mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) + c1 * alpha * ll)
      ≤ r * (1 / S1 ^ 2 * (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll)) := by
    calc 1 / S2 ^ 2 * (2 / 3 * alpha * AA * (r * p.1) + mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) + c1 * alpha * ll)
        ≤ 1 / S1 ^ 2 * (2 / 3 * alpha * AA * (r * p.1) + mm * PP / (12 * mu * alpha * (r * p.1) ^ 2) + c1 * alpha * ll) :=
          mul_le_mul_of_nonneg_right h_invS2 hsum_nonneg
      _ ≤ 1 / S1 ^ 2 * (r * (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = r * (1 / S1 ^ 2 * (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll)) := by ring
  have hb_nonneg : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
  have h_sqrt_eq : √(ll * (mm * PP) / mu) = √mm * √(ll * PP / mu) := by
    have : ll * (mm * PP) / mu = mm * (ll * PP / mu) := by ring
    rw [this, Real.sqrt_mul hmm_pos.le]
  have h_sqrt_mm_le : √mm ≤ r ^ 2 := by
    rw [Real.sqrt_eq_rpow, hr2]
    exact rpow_le_rpow_of_exponent_le hmm (by norm_num)
  have hpart2 : bfun rho p.2 * c2 / (2 * (r * p.1) * S2) * √(ll * (mm * PP) / mu)
      ≤ r * (bfun rho p.2 * c2 / (2 * p.1 * S1) * √(ll * PP / mu)) := by
    rw [h_sqrt_eq]
    have h_num_le : √mm * √(ll * PP / mu) ≤ r ^ 2 * √(ll * PP / mu) :=
      mul_le_mul_of_nonneg_right h_sqrt_mm_le (Real.sqrt_nonneg _)
    have h_den_le : 1 / (2 * (r * p.1) * S2) ≤ 1 / (2 * (r * p.1) * S1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hS_mono (by positivity)
    calc bfun rho p.2 * c2 / (2 * (r * p.1) * S2) * (√mm * √(ll * PP / mu))
        = (bfun rho p.2 * c2) * (1 / (2 * (r * p.1) * S2)) * (√mm * √(ll * PP / mu)) := by ring
      _ ≤ (bfun rho p.2 * c2) * (1 / (2 * (r * p.1) * S1)) * (r ^ 2 * √(ll * PP / mu)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h_den_le (by positivity)
          · exact h_num_le
          · positivity
          · positivity
      _ = r * (bfun rho p.2 * c2 / (2 * p.1 * S1) * √(ll * PP / mu)) := by
          field_simp
  linarith

/-- Theorem 5.2, step 11: the choice `k = 1 / λ = q_* / (alpha A)`. -/
theorem jointBound_at_lambda (alpha mu AA ll c1 c2 rho h PP hp : ℝ) (edges : Prop) (halpha : 0 < alpha)
    (hmu : 0 < mu) (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho) (hPP : 0 < PP) (hll : 0 ≤ ll)
    (hmem : (qStar alpha mu AA PP / (alpha * AA), hp) ∈ allowed rho h edges) :
    jointBound alpha mu AA ll c1 c2 rho PP (qStar alpha mu AA PP / (alpha * AA)) hp
      ≤ qStar alpha mu AA PP *
        ((1 + bfun rho hp * c2 * √(alpha * AA / qStar alpha mu AA PP * ll / AA) +
            c1 * (alpha * AA / qStar alpha mu AA PP) * ll / AA) /
          Sfun rho (qStar alpha mu AA PP / (alpha * AA)) hp ^ 2) := by
  rcases hmem with ⟨hk, hhp_pos, _, _, hS⟩
  set q := qStar alpha mu AA PP
  set k := q / (alpha * AA)
  set S := Sfun rho k hp
  have hbase_pos : 0 < alpha * AA ^ 2 * PP / (4 * mu) := by positivity
  have hq_pos : 0 < q := rpow_pos_of_pos hbase_pos _
  have hq3 : q ^ 3 = alpha * AA ^ 2 * PP / (4 * mu) := by
    dsimp [q, qStar]
    rw [← rpow_natCast, ← rpow_mul hbase_pos.le]
    norm_num
  have hPP_eq : PP = 4 * mu * q ^ 3 / (alpha * AA ^ 2) := by
    rw [hq3]
    field_simp
  have hk_pos : 0 < k := div_pos hq_pos (mul_pos halpha hAA)
  have hS_le_one : S ≤ 1 := Sfun_le_one hrho hk_pos
  have h_invS : 1 / S ≤ 1 / S ^ 2 := by
    rw [div_le_div_iff₀ hS (sq_pos_of_pos hS)]
    nlinarith
  have h_first : 2 / 3 * alpha * AA * k + PP / (12 * mu * alpha * k ^ 2) + c1 * alpha * ll =
      q + c1 * alpha * ll := by
    dsimp [k]
    rw [hPP_eq]
    field_simp
    ring
  have h_sqrt1 : √(ll * PP / mu) / (2 * k) = √(alpha * ll * q) := by
    have h_lhs_nonneg : 0 ≤ √(ll * PP / mu) / (2 * k) := by positivity
    rw [← Real.sqrt_sq h_lhs_nonneg]
    congr 1
    rw [div_pow, Real.sq_sqrt (by positivity)]
    dsimp [k]
    rw [hPP_eq]
    field_simp
    ring
  have h_sqrt2 : q * √(alpha * AA / q * ll / AA) = √(alpha * ll * q) := by
    have h_lhs_nonneg : 0 ≤ q * √(alpha * AA / q * ll / AA) := by positivity
    rw [← Real.sqrt_sq h_lhs_nonneg]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have h_c1 : q * (c1 * (alpha * AA / q) * ll / AA) = c1 * alpha * ll := by
    field_simp
  unfold jointBound
  change 1 / S ^ 2 * (2 / 3 * alpha * AA * k + PP / (12 * mu * alpha * k ^ 2) + c1 * alpha * ll) +
      bfun rho hp * c2 / (2 * k * S) * √(ll * PP / mu) ≤
    q * ((1 + bfun rho hp * c2 * √(alpha * AA / q * ll / AA) + c1 * (alpha * AA / q) * ll / AA) / S ^ 2)
  rw [h_first]
  have h_mid : bfun rho hp * c2 / (2 * k * S) * √(ll * PP / mu) =
      (bfun rho hp * c2 * √(alpha * ll * q)) * (1 / S) := by
    rw [← h_sqrt1]
    field_simp
  rw [h_mid]
  have h_rhs_eq : q * ((1 + bfun rho hp * c2 * √(alpha * AA / q * ll / AA) + c1 * (alpha * AA / q) * ll / AA) / S ^ 2) =
      1 / S ^ 2 * (q + c1 * alpha * ll) + (bfun rho hp * c2 * √(alpha * ll * q)) * (1 / S ^ 2) := by
    have : q * ((1 + bfun rho hp * c2 * √(alpha * AA / q * ll / AA) + c1 * (alpha * AA / q) * ll / AA) / S ^ 2) =
        (q + bfun rho hp * c2 * (q * √(alpha * AA / q * ll / AA)) + q * (c1 * (alpha * AA / q) * ll / AA)) / S ^ 2 := by
      ring
    rw [this, h_sqrt2, h_c1]
    ring
  rw [h_rhs_eq]
  have hb_nonneg : 0 ≤ bfun rho hp * c2 * √(alpha * ll * q) := by
    have : 0 ≤ bfun rho hp := Real.sqrt_nonneg _
    positivity
  have h_le : (bfun rho hp * c2 * √(alpha * ll * q)) * (1 / S) ≤
      (bfun rho hp * c2 * √(alpha * ll * q)) * (1 / S ^ 2) :=
    mul_le_mul_of_nonneg_left h_invS hb_nonneg
  linarith

/-! ### Proof of `exists_min` -/

private lemma continuousOn_Sfun (rho : ℝ) (hrho : 0 ≤ rho) {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2) :
    ContinuousOn (fun p : ℝ × ℝ => Sfun rho p.1 p.2) K := by
  unfold Sfun
  refine ContinuousOn.sub ?_ ?_
  · refine continuous_tanh_aux.comp_continuousOn ?_
    refine ContinuousOn.div (continuousOn_fst.mul continuousOn_snd) ?_ ?_
    · exact continuousOn_const.add (continuousOn_snd.mul continuousOn_const)
    · intro p hp
      rcases hK p hp with ⟨_, hp2⟩
      have : 0 ≤ p.2 * rho := mul_nonneg hp2.le hrho
      linarith
  · refine ContinuousOn.div continuousOn_const continuousOn_fst ?_
    intro p hp
    exact (hK p hp).1.ne'

private lemma continuousOn_jointBound_no_edges (alpha mu AA c1 c2 rho PP : ℝ)
    (halpha : 0 < alpha) (hmu : 0 < mu) (hrho : 0 ≤ rho) {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2 ∧ 0 < Sfun rho p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ => jointBound alpha mu AA 0 c1 c2 rho PP p.1 p.2) K := by
  have heq : (fun p : ℝ × ℝ => jointBound alpha mu AA 0 c1 c2 rho PP p.1 p.2) =
      (fun p : ℝ × ℝ => 1 / Sfun rho p.1 p.2 ^ 2 *
        (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2))) := by
    ext p
    unfold jointBound
    simp
  rw [heq]
  have hS_cont : ContinuousOn (fun p : ℝ × ℝ => Sfun rho p.1 p.2) K :=
    continuousOn_Sfun rho hrho (fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩)
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div continuousOn_const (hS_cont.pow 2) ?_
    intro p hp
    exact pow_ne_zero 2 (hK p hp).2.2.ne'
  · refine ContinuousOn.add (continuousOn_const.mul continuousOn_fst) ?_
    refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_fst.pow 2)) ?_
    intro p hp
    have hk := (hK p hp).1
    positivity

private lemma continuousOn_jointBound_edges (alpha mu AA ll c1 c2 rho PP : ℝ)
    (halpha : 0 < alpha) (hmu : 0 < mu) (hrho : 0 ≤ rho) {K : Set (ℝ × ℝ)}
    (hK : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 * rho < 1 ∧ 0 < Sfun rho p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ => jointBound alpha mu AA ll c1 c2 rho PP p.1 p.2) K := by
  unfold jointBound
  have hS_cont : ContinuousOn (fun p : ℝ × ℝ => Sfun rho p.1 p.2) K :=
    continuousOn_Sfun rho hrho (fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩)
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div continuousOn_const (hS_cont.pow 2) ?_
      intro p hp
      exact pow_ne_zero 2 (hK p hp).2.2.2.ne'
    · refine ContinuousOn.add ?_ continuousOn_const
      refine ContinuousOn.add (continuousOn_const.mul continuousOn_fst) ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_fst.pow 2)) ?_
      intro p hp
      have hk := (hK p hp).1
      positivity
  · refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ continuousOn_const
      unfold bfun
      refine Real.continuous_sqrt.comp_continuousOn ?_
      refine ContinuousOn.div (continuousOn_const.add (continuousOn_snd.mul continuousOn_const))
        (continuousOn_const.sub ((continuousOn_const.mul continuousOn_snd).mul continuousOn_const)) ?_
      intro p hp
      have hed := (hK p hp).2.2.1
      linarith
    · exact (continuousOn_const.mul continuousOn_fst).mul hS_cont
    · intro p hp
      have hk := (hK p hp).1
      have hS := (hK p hp).2.2.2
      positivity

/-- Theorem 5.2, step 9: the right side has a smallest value, for every `P > 0`. -/
theorem exists_min (alpha mu AA ll c1 c2 rho h PP : ℝ) (edges : Prop) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho : 0 ≤ rho) (hh : 0 < h) (hPP : 0 < PP)
    (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    ∃ p ∈ allowed rho h edges, ∀ p' ∈ allowed rho h edges,
      jointBound alpha mu AA ll c1 c2 rho PP p.1 p.2 ≤ jointBound alpha mu AA ll c1 c2 rho PP p'.1 p'.2 := by
  have hll_nonneg : 0 ≤ ll := by
    by_cases he : edges
    · exact (hyes he).le
    · rw [hno he]
  obtain ⟨p0, hp0⟩ := exists_allowed rho h edges hrho hh
  let f : ℝ × ℝ → ℝ := fun p => jointBound alpha mu AA ll c1 c2 rho PP p.1 p.2
  let B0 := f p0
  have hB_pos : ∀ p ∈ allowed rho h edges, 0 < f p := by
    intro p hp
    rcases hp with ⟨hk, hhp, _, _, hS⟩
    dsimp [f, jointBound]
    have h1 : 0 < 1 / Sfun rho p.1 p.2 ^ 2 *
        (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll) := by
      apply mul_pos (by positivity)
      have : 0 < 2 / 3 * alpha * AA * p.1 := by positivity
      have : 0 < PP / (12 * mu * alpha * p.1 ^ 2) := by positivity
      have : 0 ≤ c1 * alpha * ll := by positivity
      linarith
    have h2 : 0 ≤ bfun rho p.2 * c2 / (2 * p.1 * Sfun rho p.1 p.2) * √(ll * PP / mu) := by
      have : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
      positivity
    linarith
  have hB0_pos : 0 < B0 := hB_pos p0 hp0
  let k1 := B0 / (2 / 3 * alpha * AA)
  let k0 := √(PP / (12 * mu * alpha * B0))
  let h0 := √(2 / 3 * alpha * AA / (k1 * B0))
  let S0 := √(2 / 3 * alpha * AA * k0 / B0)
  have hk1_pos : 0 < k1 := by positivity
  have hk0_pos : 0 < k0 := Real.sqrt_pos.mpr (by positivity)
  have hh0_pos : 0 < h0 := Real.sqrt_pos.mpr (by positivity)
  have hS0_pos : 0 < S0 := Real.sqrt_pos.mpr (by positivity)
  have h_bounds : ∀ p ∈ allowed rho h edges, f p ≤ B0 →
      k0 ≤ p.1 ∧ p.1 ≤ k1 ∧ h0 ≤ p.2 ∧ p.2 ≤ h ∧ S0 ≤ Sfun rho p.1 p.2 := by
    intro p hp hfp
    rcases hp with ⟨hk, hhp_pos, hhp_le, _, hS⟩
    have hS_le1 : Sfun rho p.1 p.2 ≤ 1 := Sfun_le_one hrho hk
    have hS_le_kh : Sfun rho p.1 p.2 ≤ p.1 * p.2 := Sfun_le_khp hrho hk hhp_pos
    have h1_inv : 1 ≤ 1 / Sfun rho p.1 p.2 ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hS)]
      nlinarith
    have h_term2_nonneg : 0 ≤ bfun rho p.2 * c2 / (2 * p.1 * Sfun rho p.1 p.2) * √(ll * PP / mu) := by
      have : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
      positivity
    have h_first_le : 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * p.1) ≤ B0 := by
      have : 0 ≤ PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll := by positivity
      have hsub : 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * p.1) ≤ f p := by
        dsimp [f, jointBound]
        nlinarith [sq_pos_of_pos hS]
      exact hsub.trans hfp
    have h_second_le : 1 / Sfun rho p.1 p.2 ^ 2 * (PP / (12 * mu * alpha * p.1 ^ 2)) ≤ B0 := by
      have : 0 ≤ 2 / 3 * alpha * AA * p.1 + c1 * alpha * ll := by positivity
      have hsub : 1 / Sfun rho p.1 p.2 ^ 2 * (PP / (12 * mu * alpha * p.1 ^ 2)) ≤ f p := by
        dsimp [f, jointBound]
        nlinarith [sq_pos_of_pos hS]
      exact hsub.trans hfp
    -- (1) p.1 ≤ k1
    have hp1_le : p.1 ≤ k1 := by
      have h_lin : 2 / 3 * alpha * AA * p.1 ≤ B0 := by
        calc 2 / 3 * alpha * AA * p.1
            ≤ 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * p.1) :=
              le_mul_of_one_le_left (by positivity) h1_inv
          _ ≤ B0 := h_first_le
      dsimp [k1]
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- (2) k0 ≤ p.1
    have hp1_ge : k0 ≤ p.1 := by
      have h_quad : PP / (12 * mu * alpha * p.1 ^ 2) ≤ B0 := by
        calc PP / (12 * mu * alpha * p.1 ^ 2)
            ≤ 1 / Sfun rho p.1 p.2 ^ 2 * (PP / (12 * mu * alpha * p.1 ^ 2)) :=
              le_mul_of_one_le_left (by positivity) h1_inv
          _ ≤ B0 := h_second_le
      rw [div_le_iff₀ (by positivity)] at h_quad
      have hsq : PP / (12 * mu * alpha * B0) ≤ p.1 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      dsimp [k0]
      rw [← Real.sqrt_sq hk.le]
      exact Real.sqrt_le_sqrt hsq
    -- (3) h0 ≤ p.2
    have hp2_ge : h0 ≤ p.2 := by
      have hS2_le : Sfun rho p.1 p.2 ^ 2 ≤ (p.1 * p.2) ^ 2 :=
        sq_le_sq' (by linarith) hS_le_kh
      have h_inv_kh : 1 / (p.1 * p.2) ^ 2 ≤ 1 / Sfun rho p.1 p.2 ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hS) hS2_le
      have h_kh : 2 / 3 * alpha * AA / (p.1 * p.2 ^ 2) ≤ B0 := by
        have heq : 2 / 3 * alpha * AA / (p.1 * p.2 ^ 2) =
            1 / (p.1 * p.2) ^ 2 * (2 / 3 * alpha * AA * p.1) := by
          field_simp
        rw [heq]
        calc 1 / (p.1 * p.2) ^ 2 * (2 / 3 * alpha * AA * p.1)
            ≤ 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * p.1) :=
              mul_le_mul_of_nonneg_right h_inv_kh (by positivity)
          _ ≤ B0 := h_first_le
      rw [div_le_iff₀ (by positivity)] at h_kh
      have h_k1 : 2 / 3 * alpha * AA ≤ B0 * (k1 * p.2 ^ 2) := by
        have : p.1 * p.2 ^ 2 ≤ k1 * p.2 ^ 2 :=
          mul_le_mul_of_nonneg_right hp1_le (sq_nonneg p.2)
        have : B0 * (p.1 * p.2 ^ 2) ≤ B0 * (k1 * p.2 ^ 2) :=
          mul_le_mul_of_nonneg_left this hB0_pos.le
        linarith
      have hsq : 2 / 3 * alpha * AA / (k1 * B0) ≤ p.2 ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      dsimp [h0]
      rw [← Real.sqrt_sq hhp_pos.le]
      exact Real.sqrt_le_sqrt hsq
    -- (4) S0 ≤ Sfun
    have hS_ge : S0 ≤ Sfun rho p.1 p.2 := by
      have h_S2 : 2 / 3 * alpha * AA * k0 ≤ B0 * Sfun rho p.1 p.2 ^ 2 := by
        have hc_pos : 0 ≤ 2 / 3 * alpha * AA := by positivity
        have h_mul : 2 / 3 * alpha * AA * k0 ≤ 2 / 3 * alpha * AA * p.1 :=
          mul_le_mul_of_nonneg_left hp1_ge hc_pos
        have h1 : 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * k0) ≤ B0 := by
          calc 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * k0)
              ≤ 1 / Sfun rho p.1 p.2 ^ 2 * (2 / 3 * alpha * AA * p.1) :=
                mul_le_mul_of_nonneg_left h_mul (by positivity)
            _ ≤ B0 := h_first_le
        rw [one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hS)] at h1
        linarith
      have hsq : 2 / 3 * alpha * AA * k0 / B0 ≤ Sfun rho p.1 p.2 ^ 2 := by
        rw [div_le_iff₀ hB0_pos]
        linarith
      dsimp [S0]
      rw [← Real.sqrt_sq hS.le]
      exact Real.sqrt_le_sqrt hsq
    exact ⟨hp1_ge, hp1_le, hp2_ge, hhp_le, hS_ge⟩
  -- Common rectangle R = [k0, k1] × [h0, h]
  let R : Set (ℝ × ℝ) := Icc k0 k1 ×ˢ Icc h0 h
  have hR_compact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_closed : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hR_pos : ∀ p ∈ R, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    exact ⟨lt_of_lt_of_le hk0_pos hp.1.1, lt_of_lt_of_le hh0_pos hp.2.1⟩
  have hS_cont_R : ContinuousOn (fun p : ℝ × ℝ => Sfun rho p.1 p.2) R :=
    continuousOn_Sfun rho hrho hR_pos
  let D_base : Set (ℝ × ℝ) := R ∩ (fun p : ℝ × ℝ => Sfun rho p.1 p.2) ⁻¹' Ici S0
  have hD_base_closed : IsClosed D_base :=
    hS_cont_R.preimage_isClosed_of_isClosed hR_closed isClosed_Ici
  -- Split by whether edges holds
  by_cases he : edges
  · have hll_pos : 0 < ll := hyes he
    let b1 := 2 * k1 * B0 / (c2 * √(ll * PP / mu))
    let e0 := 1 / (b1 ^ 2 + 1)
    have hb1_pos : 0 < b1 := by positivity
    have he0_pos : 0 < e0 := by positivity
    have h_edge_bound : ∀ p ∈ allowed rho h edges, f p ≤ B0 → e0 ≤ 1 - 2 * p.2 * rho := by
      intro p hp hfp
      obtain ⟨_, hp1_le, _, _, _⟩ := h_bounds p hp hfp
      rcases hp with ⟨hk, hhp_pos, _, hedges_p, hS⟩
      have h_one_sub : 0 < 1 - 2 * p.2 * rho := by linarith [hedges_p he]
      have hS_le1 : Sfun rho p.1 p.2 ≤ 1 := Sfun_le_one hrho hk
      have h_first_nonneg : 0 ≤ 1 / Sfun rho p.1 p.2 ^ 2 *
          (2 / 3 * alpha * AA * p.1 + PP / (12 * mu * alpha * p.1 ^ 2) + c1 * alpha * ll) := by
        positivity
      have h_second_le : bfun rho p.2 * c2 / (2 * p.1 * Sfun rho p.1 p.2) * √(ll * PP / mu) ≤ B0 := by
        have hsub : bfun rho p.2 * c2 / (2 * p.1 * Sfun rho p.1 p.2) * √(ll * PP / mu) ≤ f p := by
          dsimp [f, jointBound]
          linarith
        exact hsub.trans hfp
      have h_den_le : 2 * p.1 * Sfun rho p.1 p.2 ≤ 2 * k1 := by
        calc 2 * p.1 * Sfun rho p.1 p.2 ≤ 2 * p.1 * 1 :=
              mul_le_mul_of_nonneg_left hS_le1 (by positivity)
          _ = 2 * p.1 := by ring
          _ ≤ 2 * k1 := by linarith
      have hb_le : bfun rho p.2 ≤ b1 := by
        have h_mul : bfun rho p.2 * (c2 * √(ll * PP / mu)) ≤ B0 * (2 * p.1 * Sfun rho p.1 p.2) := by
          have h1 := h_second_le
          have heq : bfun rho p.2 * c2 / (2 * p.1 * Sfun rho p.1 p.2) * √(ll * PP / mu) =
              bfun rho p.2 * (c2 * √(ll * PP / mu)) / (2 * p.1 * Sfun rho p.1 p.2) := by ring
          rw [heq, div_le_iff₀ (by positivity)] at h1
          exact h1
        have h_mul2 : bfun rho p.2 * (c2 * √(ll * PP / mu)) ≤ 2 * k1 * B0 := by
          calc bfun rho p.2 * (c2 * √(ll * PP / mu))
              ≤ B0 * (2 * p.1 * Sfun rho p.1 p.2) := h_mul
            _ ≤ B0 * (2 * k1) := mul_le_mul_of_nonneg_left h_den_le hB0_pos.le
            _ = 2 * k1 * B0 := by ring
        dsimp [b1]
        rw [le_div_iff₀ (by positivity)]
        exact h_mul2
      have hb_sq : 1 / (1 - 2 * p.2 * rho) ≤ b1 ^ 2 + 1 := by
        have h_num : 1 ≤ 1 + p.2 * rho := by linarith [mul_nonneg hhp_pos.le hrho]
        have h_frac : 1 / (1 - 2 * p.2 * rho) ≤ (1 + p.2 * rho) / (1 - 2 * p.2 * rho) :=
          div_le_div_of_nonneg_right h_num h_one_sub.le
        have h_sq_b : (1 + p.2 * rho) / (1 - 2 * p.2 * rho) = bfun rho p.2 ^ 2 := by
          unfold bfun
          rw [Real.sq_sqrt (by positivity)]
        have hb_nonneg : 0 ≤ bfun rho p.2 := Real.sqrt_nonneg _
        have h_b2 : bfun rho p.2 ^ 2 ≤ b1 ^ 2 :=
          sq_le_sq' (by linarith) hb_le
        linarith
      dsimp [e0]
      have h1 : 1 / (b1 ^ 2 + 1) ≤ 1 / (1 / (1 - 2 * p.2 * rho)) :=
        one_div_le_one_div_of_le (by positivity) hb_sq
      simpa using h1
    let D : Set (ℝ × ℝ) := D_base ∩ {p | e0 ≤ 1 - 2 * p.2 * rho}
    have hD_closed : IsClosed D := by
      refine hD_base_closed.inter ?_
      exact isClosed_le continuous_const (continuous_const.sub ((continuous_const.mul continuous_snd).mul continuous_const))
    have hD_compact : IsCompact D :=
      hR_compact.of_isClosed_subset hD_closed (fun p hp => hp.1.1)
    have hp0_D : p0 ∈ D := by
      obtain ⟨hk0_p0, hk1_p0, hh0_p0, hh_p0, hS0_p0⟩ := h_bounds p0 hp0 le_rfl
      have he0_p0 := h_edge_bound p0 hp0 le_rfl
      exact ⟨⟨⟨⟨hk0_p0, hk1_p0⟩, ⟨hh0_p0, hh_p0⟩⟩, hS0_p0⟩, he0_p0⟩
    have hD_sub_allowed : D ⊆ allowed rho h edges := by
      intro p hp
      rcases hp with ⟨⟨⟨⟨hp1_ge, _⟩, ⟨hp2_ge, hp2_le⟩⟩, hS_ge⟩, he_ge⟩
      have he_ge' : e0 ≤ 1 - 2 * p.2 * rho := he_ge
      have hS_ge' : S0 ≤ Sfun rho p.1 p.2 := hS_ge
      refine ⟨lt_of_lt_of_le hk0_pos hp1_ge, lt_of_lt_of_le hh0_pos hp2_ge, hp2_le, ?_, lt_of_lt_of_le hS0_pos hS_ge'⟩
      intro _
      linarith
    have hf_cont_D : ContinuousOn f D := by
      apply continuousOn_jointBound_edges alpha mu AA ll c1 c2 rho PP halpha hmu hrho
      intro p hp
      have hp_all := hD_sub_allowed hp
      rcases hp_all with ⟨hk, hhp, _, hedges_p, hS⟩
      exact ⟨hk, hhp, hedges_p he, hS⟩
    obtain ⟨p_min, hp_min_D, h_isMin⟩ := hD_compact.exists_isMinOn ⟨p0, hp0_D⟩ hf_cont_D
    refine ⟨p_min, hD_sub_allowed hp_min_D, ?_⟩
    intro p' hp'
    by_cases hfp' : f p' ≤ B0
    · obtain ⟨hk0_p', hk1_p', hh0_p', hh_p', hS0_p'⟩ := h_bounds p' hp' hfp'
      have he0_p' := h_edge_bound p' hp' hfp'
      have hp'_D : p' ∈ D := ⟨⟨⟨⟨hk0_p', hk1_p'⟩, ⟨hh0_p', hh_p'⟩⟩, hS0_p'⟩, he0_p'⟩
      exact h_isMin hp'_D
    · push Not at hfp'
      have h_min_le_B0 : f p_min ≤ B0 := h_isMin hp0_D
      linarith
  · have hll_zero : ll = 0 := hno he
    have hD_compact : IsCompact D_base :=
      hR_compact.of_isClosed_subset hD_base_closed (fun p hp => hp.1)
    have hp0_D : p0 ∈ D_base := by
      obtain ⟨hk0_p0, hk1_p0, hh0_p0, hh_p0, hS0_p0⟩ := h_bounds p0 hp0 le_rfl
      exact ⟨⟨⟨hk0_p0, hk1_p0⟩, ⟨hh0_p0, hh_p0⟩⟩, hS0_p0⟩
    have hD_sub_allowed : D_base ⊆ allowed rho h edges := by
      intro p hp
      rcases hp with ⟨⟨⟨hp1_ge, _⟩, ⟨hp2_ge, hp2_le⟩⟩, hS_ge⟩
      have hS_ge' : S0 ≤ Sfun rho p.1 p.2 := hS_ge
      refine ⟨lt_of_lt_of_le hk0_pos hp1_ge, lt_of_lt_of_le hh0_pos hp2_ge, hp2_le, ?_, lt_of_lt_of_le hS0_pos hS_ge'⟩
      intro h_abs
      exact False.elim (he h_abs)
    have hf_cont_D : ContinuousOn f D_base := by
      have heq_f : f = fun p : ℝ × ℝ => jointBound alpha mu AA 0 c1 c2 rho PP p.1 p.2 := by
        ext p; dsimp [f]; rw [hll_zero]
      rw [heq_f]
      apply continuousOn_jointBound_no_edges alpha mu AA c1 c2 rho PP halpha hmu hrho
      intro p hp
      have hp_all := hD_sub_allowed hp
      rcases hp_all with ⟨hk, hhp, _, _, hS⟩
      exact ⟨hk, hhp, hS⟩
    obtain ⟨p_min, hp_min_D, h_isMin⟩ := hD_compact.exists_isMinOn ⟨p0, hp0_D⟩ hf_cont_D
    refine ⟨p_min, hD_sub_allowed hp_min_D, ?_⟩
    intro p' hp'
    by_cases hfp' : f p' ≤ B0
    · obtain ⟨hk0_p', hk1_p', hh0_p', hh_p', hS0_p'⟩ := h_bounds p' hp' hfp'
      have hp'_D : p' ∈ D_base := ⟨⟨⟨hk0_p', hk1_p'⟩, ⟨hh0_p', hh_p'⟩⟩, hS0_p'⟩
      exact h_isMin hp'_D
    · push Not at hfp'
      have h_min_le_B0 : f p_min ≤ B0 := h_isMin hp0_D
      linarith

end HeatLimit
