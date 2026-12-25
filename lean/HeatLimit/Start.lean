-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
public import HeatLimit.StartAux
public import HeatLimit.StartNear
public import HeatLimit.StartEdge

/-! # "The start does not matter" (after the proof of Theorem 4.1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h alpha mu : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ}
  {T T1 T2 : ℝ → E3 → ℝ} {q1 q2 P : ℝ}

/-- Step 3: the flow term of a temperature that vanishes on `G`, with the trial function of the height `h / 2`. -/
theorem EdgedWalls.flow_term_zero (W : EdgedWalls D rho h) (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T)
    (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2) :
    ∃ CC : ℝ, 0 ≤ CC ∧ ∀ t > 0,
      |∫ x in D.Om, T t x * ⟪u t x, gradient (trial 1 rho (h / 2) (W.delta hrho hh (fun _ ↦ by linarith))) x⟫|
      ≤ CC * (√(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) * √(∫ x in D.Om, strainSq (u t) x)) := by
  have hp0 : 0 < h / 2 := by positivity
  have hsm : 2 * h * rho < 1 := by linarith
  have hS := Gam_pos 1 rho (h / 2) one_pos hrho hp0
  set del := W.delta hrho hh (fun _ ↦ hsm) with hdel
  have hww : IsWeight (trial 1 rho (h / 2) del) := trial_isWeight one_pos hrho hp0 (W.delta_lipschitz hrho hh (fun _ ↦ hsm))
  choose CC hCC0 hCC using fun i ↦ W.flow_edge_zero (k := 1) (hp := h / 2) i hW one_pos hrho hh hsmall hp0 le_rfl
  have hsum0 : 0 ≤ ∑ i, CC i := Finset.sum_nonneg fun i _ ↦ hCC0 i
  refine ⟨1 / (2 * 1 * Gam 1 rho (h / 2)) + ∑ i, CC i, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨hint1, hint3⟩ := integrable_flow_product hW.regular hww ht
  have hstr := hW.regular.strain_sq t ht
  set W2 := W.shrink (show h / 2 ≤ h by linarith) hp0 with hW2
  refine abs_integral_le_integral_abs.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hint3.abs (Eventually.of_forall fun x ↦ abs_nonneg _)]
  have hgrad0 : ∀ x, h / 2 ≤ del x → gradient (trial 1 rho (h / 2) del) x = 0 := fun x hx ↦
    trial_gradient_eq_zero one_pos hrho hp0 (Or.inl hx)
  have hsplit : ∫⁻ x in D.Om, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
      ≤ (∫⁻ x in W2.near, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|) +
        ∑ i, ∫⁻ x in (W2.edge i).point '' (W2.edge i).beyond,
          ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫| := by
    set UU : Set E3 := W2.near ∪ ⋃ i, (W2.edge i).point '' (W2.edge i).beyond
    have step1 : ∫⁻ x in D.Om, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
        ≤ ∫⁻ x in D.Om, UU.indicator (fun x ↦ ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|) x := by
      refine lintegral_mono_ae ?_
      filter_upwards [W.delta_covered hrho hh (fun _ ↦ hsm)] with x hx
      by_cases hlt : del x < h / 2
      · have hmem : x ∈ UU := by
          rcases hx (hlt.trans (by linarith)) with h1 | ⟨i, c, hc, rfl⟩
          · exact Or.inl ⟨h1, (W.delta_ge_infDist hrho hh (fun _ ↦ hsm) x).trans_lt hlt⟩
          · refine Or.inr (mem_iUnion.2 ⟨i, c, ((W.edge i).shrink_beyond (show h / 2 ≤ h by linarith) c).2 ⟨hc, ?_⟩, rfl⟩)
            rwa [← W.delta_beyond hrho hh (fun _ ↦ hsm) i c hc]
        rw [indicator_of_mem hmem]
      · simp [hgrad0 x (not_lt.1 hlt)]
    have step2 : ∫⁻ x in D.Om, UU.indicator (fun x ↦ ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|) x
        ≤ ∫⁻ x in UU, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫| :=
      (setLIntegral_le_lintegral _ _).trans (lintegral_indicator_le _ _)
    have step3 : ∫⁻ x in UU, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
        ≤ (∫⁻ x in W2.near, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|) +
          ∫⁻ x in ⋃ i, (W2.edge i).point '' (W2.edge i).beyond,
            ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫| :=
      lintegral_union_le _ _ _
    have step4 : ∫⁻ x in ⋃ i, (W2.edge i).point '' (W2.edge i).beyond,
          ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
        ≤ ∑ i, ∫⁻ x in (W2.edge i).point '' (W2.edge i).beyond,
          ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫| := by
      refine (lintegral_iUnion_le _ _).trans ?_; rw [tsum_fintype]
    exact step1.trans (step2.trans (step3.trans (add_le_add le_rfl step4)))
  refine hsplit.trans ?_
  have hnear : ∫⁻ x in W2.near, ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
      ≤ ENNReal.ofReal (1 / (2 * 1 * Gam 1 rho (h / 2))) *
        ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) * ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x) := by
    refine (W2.toFaces.flow_term_zero hW one_pos hrho hp0 (W.delta_lipschitz hrho hh (fun _ ↦ hsm))
      (fun y hy s hs ↦ W.delta_near hrho hh (fun _ ↦ hsm) y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (fun y hy s hs ↦ W.delta_le hrho hh (fun _ ↦ hsm) y hy s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩) ht).trans ?_
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) ?_
    · exact rpow_half_setLIntegral_le hint1 (fun x ↦ by positivity) W2.near_subset
    · refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_) (by norm_num))
        (rpow_half_setLIntegral_le hstr (fun x ↦ strainSq_nonneg _ x) W2.near_subset)
      linarith [strainSq_nonneg (u t) x]
  have hedge : ∀ i, ∫⁻ x in (W2.edge i).point '' (W2.edge i).beyond,
        ENNReal.ofReal |T t x * ⟪u t x, gradient (trial 1 rho (h / 2) del) x⟫|
      ≤ ENNReal.ofReal (CC i) * ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) *
        ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x) := by
    intro i
    have hset : (W2.edge i).beyond = (W.edge i).part (h / 2) :=
      Set.ext fun c ↦ (W.edge i).shrink_beyond (show h / 2 ≤ h by linarith) c
    rw [hset]
    exact hCC i t ht
  have hsum : ∑ i : Fin W2.num, ENNReal.ofReal (CC i) = ENNReal.ofReal (∑ i, CC i) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hCC0 i).symm
  refine (add_le_add hnear (Finset.sum_le_sum fun i _ ↦ hedge i)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) hsum0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- For walls as in Theorem 5.2: two temperatures for the same flow, the same inlets and outlets and the same
temperatures at the walls and in the entering fluid give the same mean heat, whatever they are at the start. The
difference of the two is regular in the sense of (H6), too. -/
theorem start_does_not_matter (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2)
    (hreg : IsRegular D u fun t x ↦ T1 t x - T2 t x)
    (hq1 : IsMean (heatRate D alpha T1) q1) (hq2 : IsMean (heatRate D alpha T2) q2)
    (hP : IsMean (powerRate D mu u) P) : q1 = q2 := by
  -- the difference is a temperature with the boundary values 0
  have hW := h1.diff h2 hreg
  have hq : IsMean (heatRate D alpha fun t x ↦ T1 t x - T2 t x) (q1 - q2) := by
    have h3 := hq1.add (hq2.const_mul (-1))
    rw [show q1 + -1 * q2 = q1 - q2 by ring] at h3
    refine h3.congr fun t ht ↦ ?_
    rw [heatRate_diff h1 h2 ht]
    ring
  -- a smaller height
  set hs := min h (1 / (4 * rho + 4)) with hhs
  have hs0 : 0 < hs := lt_min hh (by positivity)
  have hsmall : 2 * hs * rho ≤ 1 / 2 := by
    have h3 : hs * (4 * rho + 4) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith
  have hsm : 2 * hs * rho < 1 := by linarith
  set W1 := W.shrink (min_le_left h (1 / (4 * rho + 4))) hs0
  have hp0 : 0 < hs / 2 := by positivity
  -- the weight
  set del := W1.delta hrho hs0 (fun _ ↦ hsm) with hdel
  set phi := trial 1 rho (hs / 2) del with hphi
  have hww : IsWeight phi := trial_isWeight one_pos hrho hp0 (W1.delta_lipschitz hrho hs0 (fun _ ↦ hsm))
  have hG : ∀ z ∈ D.G, phi (D.pos z) = 1 := by
    intro z hz
    have h0 := W1.toFaces.delta_wall (W1.delta_lipschitz hrho hs0 (fun _ ↦ hsm))
      (W1.delta_near hrho hs0 (fun _ ↦ hsm)) z hz
    rw [hphi, trial_of_mem one_pos hrho hp0 h0.ge (h0.le.trans hp0.le), h0]
    simp [Gam]
  have hout : ∀ z ∈ D.Cold ∪ D.Op, phi (D.pos z) = 0 := fun z hz ↦
    trial_of_le one_pos hrho hp0 ((by linarith : hs / 2 ≤ hs).trans (W1.delta_apart hrho hs0 (fun _ ↦ hsm) z hz))
  -- the bound at each moment
  obtain ⟨CC, hCC0, hCC⟩ := W1.flow_term_zero hW hrho hs0 hsmall
  set C1 := alpha * √(∫ x in D.Om, ‖gradient phi x‖ ^ 2) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine sub_eq_zero.mp (mean_eq_zero_of_bound hW halpha hmu hww hq hP (add_nonneg hC10 hCC0) fun t ht ↦ ?_)
  rw [weight_balance_zero hW hww hG (fun z hz ↦ hout z (Or.inl hz)) (fun z hz ↦ hout z (Or.inr hz)) ht]
  have e1 := conduction_le hreg hww ht
  have e2 := hCC t ht
  set aa := √(∫ x in D.Om, ‖gradient (fun x ↦ T1 t x - T2 t x) x‖ ^ 2)
  set pp := √(∫ x in D.Om, strainSq (u t) x)
  have haa : 0 ≤ aa := Real.sqrt_nonneg _
  have hpp : 0 ≤ pp := Real.sqrt_nonneg _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos halpha]
  have e3 := mul_le_mul_of_nonneg_left e1 halpha.le
  rw [← mul_assoc, ← hC1] at e3
  nlinarith [mul_nonneg hC10 (mul_nonneg haa hpp), mul_nonneg hCC0 haa]

end HeatLimit
