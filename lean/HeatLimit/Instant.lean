-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Balance
public import HeatLimit.NormalEstimate
public import HeatLimit.EdgeEstimate

/-! # The inequality at one moment (Theorems 3.2, 4.1 and 5.2 before the average) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h k : ℝ} {alpha mu : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ}

/-- Up to volume zero the places with `delta < h` lie on normals or beyond edges. -/
theorem EdgedWalls.lintegral_split (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) (F : E3 → ℝ≥0∞)
    (hF : ∀ x, h ≤ W.delta hrho hh hsmall x → F x = 0) :
    ∫⁻ x in D.Om, F x ≤ (∫⁻ x in W.near, F x) +
      ∑ i, ∫⁻ x in (W.edge i).point '' (W.edge i).beyond, F x := by
  set UU : Set E3 := W.near ∪ ⋃ i, (W.edge i).point '' (W.edge i).beyond with hUU
  have step1 : ∫⁻ x in D.Om, F x ≤ ∫⁻ x in D.Om, UU.indicator F x := by
    refine lintegral_mono_ae ?_
    filter_upwards [W.delta_covered hrho hh hsmall] with x hx
    by_cases hlt : W.delta hrho hh hsmall x < h
    · have hmem : x ∈ UU := by
        rcases hx hlt with h1 | ⟨i, hi⟩
        · exact Or.inl h1
        · exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
      rw [indicator_of_mem hmem]
    · rw [hF x (not_lt.1 hlt)]; exact zero_le
  have step2 : ∫⁻ x in D.Om, UU.indicator F x ≤ ∫⁻ x in UU, F x :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_indicator_le _ _)
  have step3 : ∫⁻ x in UU, F x ≤ (∫⁻ x in W.near, F x) +
      ∫⁻ x in ⋃ i, (W.edge i).point '' (W.edge i).beyond, F x := lintegral_union_le _ _ _
  have step4 : ∫⁻ x in ⋃ i, (W.edge i).point '' (W.edge i).beyond, F x
      ≤ ∑ i, ∫⁻ x in (W.edge i).point '' (W.edge i).beyond, F x := by
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
  exact step1.trans (step2.trans (step3.trans (add_le_add le_rfl step4)))

/-- A square root of an integral over a part of the region. -/
theorem rpow_half_setLIntegral_le {ff : E3 → ℝ} (hint : IntegrableOn ff D.Om) (hnn : ∀ x, 0 ≤ ff x) {sset : Set E3}
    (hs : sset ⊆ D.Om) :
    (∫⁻ x in sset, ENNReal.ofReal (ff x)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √(∫ x in D.Om, ff x) := by
  have h1 : ∫⁻ x in sset, ENNReal.ofReal (ff x) ≤ ENNReal.ofReal (∫ x in D.Om, ff x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact lintegral_mono_set hs
  calc (∫⁻ x in sset, ENNReal.ofReal (ff x)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (∫ x in D.Om, ff x)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal √(∫ x in D.Om, ff x) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (by norm_num), Real.sqrt_eq_rpow]

/-- Several edges (Theorem 4.1, step 10). -/
theorem EdgedWalls.sum_edges (W : EdgedWalls D rho h) (hh : 0 < h) {ff : E3 → ℝ} (hint : IntegrableOn ff D.Om)
    (hnn : ∀ x, 0 ≤ ff x) (hmeas : ∀ i, MeasurableSet ((W.edge i).point '' (W.edge i).chart)) :
    ∑ i, ENNReal.ofReal √(W.edge i).length *
        (∫⁻ x in (W.edge i).point '' (W.edge i).chart, ENNReal.ofReal (ff x)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (√W.totalLength * √(∫ x in D.Om, ff x)) := by
  have hII : ∀ i, IntegrableOn ff ((W.edge i).point '' (W.edge i).chart) := fun i ↦ hint.mono_set (W.fluid i)
  have hterm : ∀ i, ENNReal.ofReal √(W.edge i).length *
        (∫⁻ x in (W.edge i).point '' (W.edge i).chart, ENNReal.ofReal (ff x)) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (√(W.edge i).length * √(∫ x in (W.edge i).point '' (W.edge i).chart, ff x)) := by
    intro i
    rw [← ofReal_integral_eq_lintegral_ofReal (hII i) (Eventually.of_forall hnn),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hnn) (by norm_num), ← Real.sqrt_eq_rpow,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcs := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ) (f := fun i ↦ (W.edge i).length)
    (g := fun i ↦ ∫ x in (W.edge i).point '' (W.edge i).chart, ff x) (fun i ↦ (W.edge i).length_pos.le)
    (fun i ↦ integral_nonneg hnn)
  refine hcs.trans (mul_le_mul le_rfl ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine Real.sqrt_le_sqrt ?_
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ (W.edge i).point '' (W.edge i).chart) :=
    fun i j hij ↦ W.separate_charts hh hij
  rw [← integral_iUnion_fintype hmeas hdisj hII]
  exact setIntegral_mono_set hint (Eventually.of_forall hnn) (iUnion_subset W.fluid).eventuallyLE

/-- The elementary inequality of step 7, `a b / (k S) ≤ alpha a² + b² / (4 alpha k² S²)`, and the sum of all terms. -/
theorem instant_arith {qq oo a2 s2 g2 i3 st AA ll I2 S0 c1 c2 bb : ℝ} (halpha : 0 < alpha) (hmu : 0 < mu) (hk : 0 < k)
    (hS0 : 0 < S0) (hoo : 0 ≤ oo) (ha2 : 0 ≤ a2) (hs2 : 0 ≤ s2)
    (hbal : qq + 1 / 2 * oo + alpha * a2 = alpha * g2 - 2 * i3 + st)
    (hg2 : g2 ≤ (AA * I2 + c1 * ll) / S0 ^ 2)
    (hi3 : -i3 ≤ 1 / (2 * k * S0) * √a2 * √(2 / 3 * s2) + bb * c2 / (4 * k * S0) * (√ll * √(2 * s2))) :
    qq ≤ alpha * (AA * I2 + c1 * ll) / S0 ^ 2 + 1 / (12 * mu * alpha * k ^ 2 * S0 ^ 2) * (2 * mu * s2)
      + bb * c2 / (2 * k * S0) * √(ll / mu) * √(2 * mu * s2) + st := by
  have hroot : √ll * √(2 * s2) = √(ll / mu) * √(2 * mu * s2) := by
    rw [show 2 * mu * s2 = mu * (2 * s2) by ring, Real.sqrt_mul hmu.le, ← mul_assoc,
      Real.sqrt_div' _ hmu.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hmu).ne']
  have hamgm : 1 / (k * S0) * √a2 * √(2 / 3 * s2)
      ≤ alpha * a2 + 1 / (12 * mu * alpha * k ^ 2 * S0 ^ 2) * (2 * mu * s2) := by
    have e1 := Real.sq_sqrt ha2
    have e2 := Real.sq_sqrt (show 0 ≤ 2 / 3 * s2 by positivity)
    set xx := √a2
    set yy := √(2 / 3 * s2)
    have hs : s2 = 3 / 2 * yy ^ 2 := by rw [e2]; ring
    rw [← e1, hs]
    have hsq : 0 ≤ alpha * (xx - yy / (2 * alpha * k * S0)) ^ 2 := by positivity
    have hexp : alpha * (xx - yy / (2 * alpha * k * S0)) ^ 2
        = alpha * xx ^ 2 + 1 / (12 * mu * alpha * k ^ 2 * S0 ^ 2) * (2 * mu * (3 / 2 * yy ^ 2))
          - 1 / (k * S0) * xx * yy := by
      field_simp
      ring
    linarith
  have hg3 : alpha * g2 ≤ alpha * (AA * I2 + c1 * ll) / S0 ^ 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hg2 halpha.le
  have e3 : 2 * (1 / (2 * k * S0) * √a2 * √(2 / 3 * s2)) = 1 / (k * S0) * √a2 * √(2 / 3 * s2) := by
    field_simp
  have e4 : 2 * (bb * c2 / (4 * k * S0) * (√ll * √(2 * s2)))
      = bb * c2 / (2 * k * S0) * √(ll / mu) * √(2 * mu * s2) := by
    rw [hroot]; field_simp; ring
  nlinarith [hbal, hg3, hamgm, hi3, e3, e4]

/-- The inequality at one moment. `I2` bounds the integral of `g²` along a normal. -/
theorem EdgedWalls.instant (W : EdgedWalls D rho h) (hF : IsHeatFlow D alpha u T) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 0 < W.num → 2 * h * rho < 1)
    (hT : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1) {c1 c2 I2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) (hI2 : 0 ≤ I2)
    (hI2' : ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) ≤ ENNReal.ofReal I2)
    {t : ℝ} (ht : 0 < t) :
    heatRate D alpha T t ≤ alpha * (D.area * I2 + c1 * W.totalLength) / Gam k rho h ^ 2
      + 1 / (12 * mu * alpha * k ^ 2 * Gam k rho h ^ 2) * powerRate D mu u t
      + bfun rho h * c2 / (2 * k * Gam k rho h) * √(W.totalLength / mu) * √(powerRate D mu u t)
      + storage D T (trial k rho h (W.delta hrho hh hsmall)) t := by
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  set S0 := Gam k rho h with hS0def
  set del := W.delta hrho hh hsmall with hdel
  set phi := trial k rho h del with hphi
  have hw : IsWeight phi := trial_isWeight hk hrho hh (W.delta_lipschitz hrho hh hsmall)
  have hG : ∀ z ∈ D.G, phi (D.pos z) = 1 := by
    intro z hz
    have h0 := W.toFaces.delta_wall (W.delta_lipschitz hrho hh hsmall) (W.delta_near hrho hh hsmall) z hz
    rw [hphi, trial_of_mem hk hrho hh h0.ge (h0.le.trans hh.le), h0]
    simp [Gam]
  have hbal := balance hF hw 0 hG (fun z hz ↦ trial_of_le hk hrho hh (W.delta_apart hrho hh hsmall z (Or.inl hz)))
    (fun z hz ↦ trial_of_le hk hrho hh (W.delta_apart hrho hh hsmall z (Or.inr hz))) ht
  have hO := carriedOutSq_nonneg hF ht
  obtain ⟨hint1, hint2, hint3⟩ := integrable_terms hF hw ht
  have hgrad0 : ∀ x, h ≤ del x → gradient phi x = 0 := fun x hx ↦
    trial_gradient_eq_zero hk hrho hh (Or.inl hx)
  have hlen : ∀ i, 0 < (W.edge i).length := fun i ↦ (W.edge i).length_pos
  have hltot : 0 ≤ W.totalLength := Finset.sum_nonneg fun i _ ↦ (hlen i).le
  have hsm : ∀ _ : Fin W.num, 2 * h * rho < 1 := fun i ↦ hsmall (Nat.pos_of_ne_zero fun h0 ↦ by
    have := i.2; omega)
  have hTi : ∀ _ : Fin W.num, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1 := fun i ↦ hT (Nat.pos_of_ne_zero fun h0 ↦ by
    have := i.2; omega) t ht
  obtain ⟨In, hW⟩ := id hF
  have hstr : IntegrableOn (strainSq (u t)) D.Om := hW.regular.strain_sq t ht
  have hstr2 : IntegrableOn (fun x ↦ 2 / 3 * strainSq (u t) x) D.Om := hstr.const_mul _
  have hstr3 : IntegrableOn (fun x ↦ 2 * strainSq (u t) x) D.Om := hstr.const_mul _
  have hbeyond : ∀ i, (W.edge i).point '' (W.edge i).beyond ⊆ D.Om := fun i ↦
    (image_mono ((W.edge i).beyond_subset_chart hh)).trans (W.fluid i)
  -- conduction
  have hcond : ∫ x in D.Om, ‖gradient phi x‖ ^ 2 ≤ (D.area * I2 + c1 * W.totalLength) / S0 ^ 2 := by
    have hA : 0 ≤ D.area := ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun x ↦ by positivity)]
    refine (W.lintegral_split hrho hh hsmall _ fun x hx ↦ by simp [hgrad0 x hx]).trans ?_
    have h1 := W.toFaces.conduction_term hk hrho hh (W.delta_lipschitz hrho hh hsmall)
      (W.delta_near hrho hh hsmall) (W.delta_le hrho hh hsmall)
    have h2 : ENNReal.ofReal (D.area / S0 ^ 2) *
        ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2)
        ≤ ENNReal.ofReal (D.area * I2 / S0 ^ 2) := by
      refine (mul_le_mul_right hI2' _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have h3 : ∑ i, ∫⁻ x in (W.edge i).point '' (W.edge i).beyond, ENNReal.ofReal (‖gradient phi x‖ ^ 2)
        ≤ ENNReal.ofReal (c1 * W.totalLength / S0 ^ 2) := by
      calc _ ≤ ∑ i, ENNReal.ofReal (c1 * (W.edge i).length / S0 ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hce := W.conduction_edge i hk hrho hh (hsm i)
            have heq : (fun _ : 0 < W.num ↦ hsm i) = hsmall := rfl
            rw [heq] at hce
            refine hce.trans ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have := hc1' i; have := (hlen i).le
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := (hlen i).le; positivity]
            congr 1
            rw [EdgedWalls.totalLength, Finset.mul_sum, Finset.sum_div]
    refine (add_le_add (h1.trans h2) h3).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- the flow term
  have hflow : -∫ x in D.Om, (T t x - phi x) * ⟪u t x, gradient phi x⟫
      ≤ 1 / (2 * k * S0) * √(∫ x in D.Om, ‖gradient (T t) x - gradient phi x‖ ^ 2)
          * √(2 / 3 * ∫ x in D.Om, strainSq (u t) x)
        + bfun rho h * c2 / (4 * k * S0) * (√W.totalLength * √(2 * ∫ x in D.Om, strainSq (u t) x)) := by
    have hb : 0 ≤ bfun rho h := Real.sqrt_nonneg _
    have hle : -∫ x in D.Om, (T t x - phi x) * ⟪u t x, gradient phi x⟫
        ≤ ∫ x in D.Om, |(T t x - phi x) * ⟪u t x, gradient phi x⟫| :=
      (neg_le_abs _).trans abs_integral_le_integral_abs
    refine hle.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hint3.abs (Eventually.of_forall fun x ↦ abs_nonneg _)]
    refine (W.lintegral_split hrho hh hsmall _ fun x hx ↦ by simp [hgrad0 x hx]).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · refine (W.toFaces.flow_term hF hk hrho hh (W.delta_lipschitz hrho hh hsmall)
        (W.delta_near hrho hh hsmall) (W.delta_le hrho hh hsmall) ht).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← integral_const_mul]
      refine mul_le_mul' (mul_le_mul' le_rfl ?_) ?_
      · exact rpow_half_setLIntegral_le hint1 (fun x ↦ by positivity) W.near_subset
      · exact rpow_half_setLIntegral_le hstr2
          (fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg _ _)) W.near_subset
    · have hmeas : ∀ i, MeasurableSet ((W.edge i).point '' (W.edge i).chart) := fun i ↦
        ((W.edge i).lintegral_image hrho hh (hsm i) (W.injective hrho hh hsmall i) _ (W.edge i).measurableSet_chart
          subset_rfl fun _ ↦ 0).1
      have hsum := W.sum_edges hh hstr3 (fun x ↦ mul_nonneg (by norm_num) (strainSq_nonneg _ _)) hmeas
      rw [ENNReal.ofReal_mul (by positivity), ← integral_const_mul]
      refine le_trans ?_ (mul_le_mul' le_rfl hsum)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ∫⁻ x in (W.edge i).point '' (W.edge i).beyond,
            ENNReal.ofReal |(T t x - phi x) * ⟪u t x, gradient phi x⟫|
          ≤ ∫⁻ x in (W.edge i).point '' (W.edge i).beyond, ENNReal.ofReal |⟪u t x, gradient phi x⟫| := by
        have hmb : MeasurableSet ((W.edge i).point '' (W.edge i).beyond) :=
          ((W.edge i).lintegral_image hrho hh (hsm i) (W.injective hrho hh hsmall i) _ (W.edge i).measurableSet_beyond
            ((W.edge i).beyond_subset_chart hh) fun _ ↦ 0).1
        refine setLIntegral_mono' hmb fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ?_)
        have h2 := hTi i x (hbeyond i hx)
        have h3 : 0 ≤ phi x := trial_nonneg x
        have h4 : phi x ≤ 1 := trial_le_one hk hrho hh x
        constructor <;> linarith [h2.1, h2.2]
      have hfe := W.flow_edge i hW.toIsFlow hk hrho hh (hsm i) ht
      have heq : (fun _ : 0 < W.num ↦ hsm i) = hsmall := rfl
      rw [heq] at hfe
      refine h1.trans (hfe.trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have := hc2' i
      gcongr
  have hfin := instant_arith (mu := mu) (k := k) (bb := bfun rho h) (c2 := c2) (ll := W.totalLength) halpha hmu hk hS0
    hO (integral_nonneg fun x ↦ by positivity) (integral_nonneg fun x ↦ strainSq_nonneg _ x)
    (by simpa using hbal) hcond hflow
  simpa [powerRate] using hfin

end HeatLimit
