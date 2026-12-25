-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Segments in the plane across the edge of a thin plate (Appendix A, thin plates) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real
open scoped ENNReal

/-- The point `Y_τ` on the segment from `(x, s)`, `τ = 1`, to the plate, `τ = 0`. -/
noncomputable def segPoint (gam tau : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - (1 - tau) / gam ^ 2), tau * p.2)

private lemma lintegral_scale_one (c : ℝ) (hc : c ≠ 0) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : ℝ, g (c * x) = ENNReal.ofReal |c⁻¹| * ∫⁻ x : ℝ, g x := by
  have h := lintegral_map (μ := (volume : Measure ℝ)) hg (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

private lemma lintegral_scale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f (a * p.1, b * p.2)
      = ENNReal.ofReal |a⁻¹| * (ENNReal.ofReal |b⁻¹| * ∫⁻ p : ℝ × ℝ, f p) := by
  have hm : Measurable (fun p : ℝ × ℝ => f (a * p.1, b * p.2)) :=
    hf.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (a * p.1, b * p.2))
  have h1 : ∫⁻ p : ℝ × ℝ, f (a * p.1, b * p.2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (a * x, b * y) :=
    lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun p : ℝ × ℝ => f (a * p.1, b * p.2)) hm.aemeasurable
  have h3 : ∫⁻ p : ℝ × ℝ, f p = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (x, y) :=
    lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) f hf.aemeasurable
  have h2 : ∀ x : ℝ, ∫⁻ y : ℝ, f (a * x, b * y)
      = ENNReal.ofReal |b⁻¹| * ∫⁻ y : ℝ, f (a * x, y) := fun x =>
    lintegral_scale_one b hb (fun y => f (a * x, y))
      (hf.comp (by fun_prop : Measurable fun y : ℝ => (a * x, y)))
  have hG : Measurable (fun x : ℝ => ∫⁻ y : ℝ, f (x, y)) := hf.lintegral_prod_right'
  have hGa : Measurable (fun x : ℝ => ∫⁻ y : ℝ, f (a * x, y)) :=
    hG.comp (measurable_const_mul a)
  calc ∫⁻ p : ℝ × ℝ, f (a * p.1, b * p.2)
      = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (a * x, b * y) := h1
    _ = ∫⁻ x : ℝ, ENNReal.ofReal |b⁻¹| * ∫⁻ y : ℝ, f (a * x, y) := lintegral_congr h2
    _ = ENNReal.ofReal |b⁻¹| * ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (a * x, y) := lintegral_const_mul _ hGa
    _ = ENNReal.ofReal |b⁻¹| * (ENNReal.ofReal |a⁻¹| * ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (x, y)) :=
        congrArg (fun t => ENNReal.ofReal |b⁻¹| * t)
          (lintegral_scale_one a ha (fun x => ∫⁻ y : ℝ, f (x, y)) hG)
    _ = ENNReal.ofReal |a⁻¹| * (ENNReal.ofReal |b⁻¹| * ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (x, y)) :=
        mul_left_comm _ _ _
    _ = ENNReal.ofReal |a⁻¹| * (ENNReal.ofReal |b⁻¹| * ∫⁻ p : ℝ × ℝ, f p) := by rw [h3]

private lemma measurable_segPoint (gam : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => segPoint gam q.2 q.1) := by
  unfold segPoint
  first
    | exact Continuous.measurable (by fun_prop)
    | fun_prop

private lemma measurableSet_half : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
  measurableSet_lt measurable_const measurable_fst

/-- The bound for one fixed `tau`. -/
private lemma plate_fixed (gam : ℝ) (h0 : 0 < gam)
    (Hw : ℝ × ℝ → ℝ≥0∞) (hHw : Measurable Hw) (eps : ℝ × ℝ → ℝ≥0∞) (heps : Measurable eps)
    (tau : ℝ) (ht0 : 0 < tau) (htne : tau ≠ 1 - gam ^ 2) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p * eps (segPoint gam tau p)
      ≤ ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) *
        ((∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ)) := by
  have hgpos : 0 < gam ^ 2 := by positivity
  have hg2 : gam ^ 2 ≠ 0 := hgpos.ne'
  have hd : 0 < |tau - (1 - gam ^ 2)| := abs_pos.2 (sub_ne_zero.2 htne)
  have hD : 0 < tau * |tau - (1 - gam ^ 2)| := mul_pos ht0 hd
  have hc : 1 - (1 - tau) / gam ^ 2 = (tau - (1 - gam ^ 2)) / gam ^ 2 := by
    first
      | (field_simp; ring1)
      | (field_simp; done)
      | (rw [eq_div_iff hg2, sub_mul, div_mul_cancel₀ _ hg2]; ring1)
  have hcne : 1 - (1 - tau) / gam ^ 2 ≠ 0 := by
    rw [hc]
    exact div_ne_zero (sub_ne_zero.2 htne) hg2
  have hx : 0 ≤ gam / √(tau * |tau - (1 - gam ^ 2)|) :=
    div_nonneg h0.le (Real.sqrt_nonneg _)
  have hreal : |(1 - (1 - tau) / gam ^ 2)⁻¹| * |tau⁻¹|
      = (gam / √(tau * |tau - (1 - gam ^ 2)|)) ^ 2 := by
    rw [hc, inv_div, abs_div, abs_inv, abs_of_pos hgpos, abs_of_pos ht0, div_pow,
      Real.sq_sqrt hD.le, ← div_eq_mul_inv, div_div, mul_comm (|tau - (1 - gam ^ 2)|) tau]
  have hseg : ∀ p : ℝ × ℝ,
      segPoint gam tau p = ((1 - (1 - tau) / gam ^ 2) * p.1, tau * p.2) := by
    intro p
    unfold segPoint
    rw [mul_comm p.1]
  have hscale : ∫⁻ p : ℝ × ℝ, eps (segPoint gam tau p) ^ 2
      = ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) ^ 2 * ∫⁻ p, eps p ^ 2 := by
    calc ∫⁻ p : ℝ × ℝ, eps (segPoint gam tau p) ^ 2
        = ∫⁻ p : ℝ × ℝ, eps ((1 - (1 - tau) / gam ^ 2) * p.1, tau * p.2) ^ 2 :=
          lintegral_congr fun p => by rw [hseg p]
      _ = ENNReal.ofReal |(1 - (1 - tau) / gam ^ 2)⁻¹| *
            (ENNReal.ofReal |tau⁻¹| * ∫⁻ p, eps p ^ 2) :=
          lintegral_scale _ _ hcne ht0.ne' (fun p => eps p ^ 2) (heps.pow_const 2)
      _ = ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) ^ 2 * ∫⁻ p, eps p ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hreal, ENNReal.ofReal_pow hx]
  have hsq : (ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) ^ 2) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) := by
    rw [← ENNReal.ofReal_pow hx,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hx]
  have hs : Measurable (fun p : ℝ × ℝ => eps (segPoint gam tau p)) :=
    heps.comp ((measurable_segPoint gam).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ => ((p, tau) : (ℝ × ℝ) × ℝ)))
  have hconj : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
    ((volume : Measure (ℝ × ℝ)).restrict {p : ℝ × ℝ | 0 < p.1}) hconj
    hHw.aemeasurable hs.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p * eps (segPoint gam tau p)
      ≤ (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, eps (segPoint gam tau p) ^ 2) ^ (1 / 2 : ℝ) := h
    _ ≤ (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p : ℝ × ℝ, eps (segPoint gam tau p) ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num))
    _ = ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) *
        ((∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hsq]
        exact mul_left_comm _ _ _

/-- Exchange of the integrations over the points beyond the edge and along their segments. -/
theorem plate_segments (gam : ℝ) (h0 : 0 < gam) (h1 : gam < 1)
    (Hw : ℝ × ℝ → ℝ≥0∞) (hHw : Measurable Hw) (eps : ℝ × ℝ → ℝ≥0∞) (heps : Measurable eps) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p * ∫⁻ tau in Ioo (0 : ℝ) 1, eps (segPoint gam tau p)
      ≤ (∫⁻ tau in Ioo (0 : ℝ) 1, ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|))) *
        (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ) := by
  have hq : Measurable (fun q : (ℝ × ℝ) × ℝ => eps (segPoint gam q.2 q.1)) :=
    heps.comp (measurable_segPoint gam)
  have hp : ∀ p : ℝ × ℝ, Measurable (fun tau : ℝ => eps (segPoint gam tau p)) := fun p =>
    hq.comp (by fun_prop : Measurable fun tau : ℝ => ((p, tau) : (ℝ × ℝ) × ℝ))
  have hunc : Measurable (Function.uncurry
      (fun (p : ℝ × ℝ) (tau : ℝ) => Hw p * eps (segPoint gam tau p))) :=
    (hHw.comp measurable_fst).mul hq
  have hmeas : Measurable
      (fun tau : ℝ => ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|))) := by
    have hcont : Continuous (fun tau : ℝ => √(tau * |tau - (1 - gam ^ 2)|)) := by fun_prop
    exact (measurable_const.div hcont.measurable).ennreal_ofReal
  have hne0 : ({1 - gam ^ 2}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton _)
  have hne1 : ∀ᵐ tau ∂(volume : Measure ℝ), tau ≠ 1 - gam ^ 2 := by
    filter_upwards [hne0] with tau h
    exact fun e => h (Set.mem_singleton_iff.2 e)
  have hne : ∀ᵐ tau ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)), tau ≠ 1 - gam ^ 2 :=
    ae_restrict_of_ae hne1
  calc ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p * ∫⁻ tau in Ioo (0 : ℝ) 1, eps (segPoint gam tau p)
      = ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, ∫⁻ tau in Ioo (0 : ℝ) 1,
          Hw p * eps (segPoint gam tau p) :=
        lintegral_congr fun p => (lintegral_const_mul _ (hp p)).symm
    _ = ∫⁻ tau in Ioo (0 : ℝ) 1, ∫⁻ p in {p : ℝ × ℝ | 0 < p.1},
          Hw p * eps (segPoint gam tau p) :=
        lintegral_lintegral_swap
          (f := fun (p : ℝ × ℝ) (tau : ℝ) => Hw p * eps (segPoint gam tau p)) hunc.aemeasurable
    _ ≤ ∫⁻ tau in Ioo (0 : ℝ) 1, ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|)) *
        ((∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with tau ht htne
        exact plate_fixed gam h0 Hw hHw eps heps tau ht.1 htne
    _ = (∫⁻ tau in Ioo (0 : ℝ) 1, ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|))) *
        ((∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ)) := lintegral_mul_const _ hmeas
    _ = (∫⁻ tau in Ioo (0 : ℝ) 1, ENNReal.ofReal (gam / √(tau * |tau - (1 - gam ^ 2)|))) *
        (∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw p ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ p, eps p ^ 2) ^ (1 / 2 : ℝ) := (mul_assoc _ _ _).symm

private lemma cos_nonpos_outside (b : ℝ) (hb : b ∈ Ioo (-π) π)
    (hbb : b ∉ Ioo (-(π / 2)) (π / 2)) : Real.cos b ≤ 0 := by
  have hpi := Real.pi_pos
  have hb1 : -π < b := hb.1
  have hb2 : b < π := hb.2
  rcases le_or_gt (π / 2) b with h | h
  · exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
  · have h' : b ≤ -(π / 2) := by
      by_contra hh
      exact hbb ⟨not_le.1 hh, h⟩
    rw [← Real.cos_neg b]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- Elliptic polar coordinates `x = γ ϱ cos β`, `s = ϱ sin β` in the half-plane `x > 0`, for functions of the form
`F ϱ * A (sin² β + cos² β / γ²)`, where `sin² β + cos² β / γ² = (s² + x² / γ⁴) / ϱ²`. -/
theorem lintegral_elliptic (gam : ℝ) (h0 : 0 < gam) (Fun Ang : ℝ → ℝ≥0∞) (hFun : Measurable Fun)
    (hAng : Measurable Ang) :
    ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Fun √(p.2 ^ 2 + p.1 ^ 2 / gam ^ 2) *
        Ang ((p.2 ^ 2 + p.1 ^ 2 / gam ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gam ^ 2))
      = ENNReal.ofReal gam * (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * Fun r) *
        ∫⁻ beta in Ioo (-(π / 2)) (π / 2), Ang (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) := by
  have hinv : 0 < gam⁻¹ := inv_pos.2 h0
  -- the integrand after the scaling, as a function on the whole plane
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ≥0∞, H = Set.indicator {p : ℝ × ℝ | 0 < p.1}
      (fun p : ℝ × ℝ => Fun √(p.2 ^ 2 + p.1 ^ 2) *
        Ang ((p.2 ^ 2 + p.1 ^ 2 / gam ^ 2) / (p.2 ^ 2 + p.1 ^ 2))) := ⟨_, rfl⟩
  have hHpos : ∀ x s : ℝ, 0 < x → H (x, s) = Fun √(s ^ 2 + x ^ 2) *
      Ang ((s ^ 2 + x ^ 2 / gam ^ 2) / (s ^ 2 + x ^ 2)) := by
    intro x s hx
    rw [hH]
    exact Set.indicator_of_mem (show (x, s) ∈ {p : ℝ × ℝ | 0 < p.1} from hx) _
  have hHneg : ∀ x s : ℝ, ¬ 0 < x → H (x, s) = 0 := by
    intro x s hx
    rw [hH]
    exact Set.indicator_of_notMem (show (x, s) ∉ {p : ℝ × ℝ | 0 < p.1} from hx) _
  have hHm : Measurable H := by
    have c1 : Continuous (fun p : ℝ × ℝ => √(p.2 ^ 2 + p.1 ^ 2)) := by fun_prop
    have c2 : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 + p.1 ^ 2 / gam ^ 2) := by fun_prop
    have c3 : Continuous (fun p : ℝ × ℝ => p.2 ^ 2 + p.1 ^ 2) := by fun_prop
    have m1 : Measurable (fun p : ℝ × ℝ => Fun √(p.2 ^ 2 + p.1 ^ 2)) := hFun.comp c1.measurable
    have m2 : Measurable (fun p : ℝ × ℝ =>
        Ang ((p.2 ^ 2 + p.1 ^ 2 / gam ^ 2) / (p.2 ^ 2 + p.1 ^ 2))) :=
      hAng.comp (c2.measurable.div c3.measurable)
    rw [hH]
    exact (m1.mul m2).indicator measurableSet_half
  -- the angular factor
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ≥0∞, J = Set.indicator (Ioo (-(π / 2)) (π / 2))
      (fun b : ℝ => Ang (sin b ^ 2 + cos b ^ 2 / gam ^ 2)) := ⟨_, rfl⟩
  have hJpos : ∀ b : ℝ, b ∈ Ioo (-(π / 2)) (π / 2) →
      J b = Ang (sin b ^ 2 + cos b ^ 2 / gam ^ 2) := by
    intro b hb
    rw [hJ]
    exact Set.indicator_of_mem hb _
  have hJneg : ∀ b : ℝ, b ∉ Ioo (-(π / 2)) (π / 2) → J b = 0 := by
    intro b hb
    rw [hJ]
    exact Set.indicator_of_notMem hb _
  have hJm : Measurable J := by
    have c1 : Continuous (fun b : ℝ => sin b ^ 2 + cos b ^ 2 / gam ^ 2) := by fun_prop
    have m1 : Measurable (fun b : ℝ => Ang (sin b ^ 2 + cos b ^ 2 / gam ^ 2)) :=
      hAng.comp c1.measurable
    rw [hJ]
    exact m1.indicator measurableSet_Ioo
  have hfm : Measurable (fun r : ℝ => ENNReal.ofReal r * Fun r) :=
    ENNReal.measurable_ofReal.mul hFun
  have hG : ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Fun √(p.2 ^ 2 + p.1 ^ 2 / gam ^ 2) *
        Ang ((p.2 ^ 2 + p.1 ^ 2 / gam ^ 4) / (p.2 ^ 2 + p.1 ^ 2 / gam ^ 2))
      = ∫⁻ p : ℝ × ℝ, H (gam⁻¹ * p.1, 1 * p.2) := by
    refine (lintegral_indicator measurableSet_half _).symm.trans (lintegral_congr fun p => ?_)
    by_cases hp : 0 < p.1
    · have e1 : (1 * p.2) ^ 2 + (gam⁻¹ * p.1) ^ 2 = p.2 ^ 2 + p.1 ^ 2 / gam ^ 2 := by ring
      have e2 : (1 * p.2) ^ 2 + (gam⁻¹ * p.1) ^ 2 / gam ^ 2
          = p.2 ^ 2 + p.1 ^ 2 / gam ^ 4 := by ring
      refine (Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < p.1} from hp) _).trans ?_
      rw [hHpos _ _ (mul_pos hinv hp), e1, e2]
    · have hn : ¬ 0 < gam⁻¹ * p.1 := by
        have hp' : p.1 ≤ 0 := not_lt.1 hp
        have : gam⁻¹ * p.1 ≤ 0 := by nlinarith
        exact not_lt.2 this
      refine (Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 0 < p.1} from hp) _).trans ?_
      rw [hHneg _ _ hn]
  have htar : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hpol : ∫⁻ p : ℝ × ℝ, H p
      = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (ENNReal.ofReal p.1 * Fun p.1) * J p.2 := by
    rw [← lintegral_comp_polarCoord_symm H, htar]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
    obtain ⟨r, b⟩ := q
    obtain ⟨hr, hb⟩ := hq
    have hr' : 0 < r := hr
    have hb' : b ∈ Ioo (-π) π := hb
    have hsym : polarCoord.symm (r, b) = (r * cos b, r * sin b) := rfl
    change ENNReal.ofReal r * H (polarCoord.symm (r, b)) = ENNReal.ofReal r * Fun r * J b
    rw [hsym]
    by_cases hbb : b ∈ Ioo (-(π / 2)) (π / 2)
    · have e1 : (r * sin b) ^ 2 + (r * cos b) ^ 2 = r ^ 2 := by
        calc (r * sin b) ^ 2 + (r * cos b) ^ 2 = r ^ 2 * (sin b ^ 2 + cos b ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq b, mul_one]
      have e2 : ((r * sin b) ^ 2 + (r * cos b) ^ 2 / gam ^ 2) / r ^ 2
          = sin b ^ 2 + cos b ^ 2 / gam ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hr'.ne')]
        ring
      rw [hHpos _ _ (mul_pos hr' (Real.cos_pos_of_mem_Ioo hbb)), e1, Real.sqrt_sq hr'.le, e2,
        hJpos b hbb, mul_assoc]
    · have hcos : cos b ≤ 0 := cos_nonpos_outside b hb' hbb
      have hn : ¬ 0 < r * cos b := by
        have : r * cos b ≤ 0 := by nlinarith
        exact not_lt.2 this
      rw [hHneg _ _ hn, hJneg b hbb, mul_zero, mul_zero]
  have hprod : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (ENNReal.ofReal p.1 * Fun p.1) * J p.2
      = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * Fun r) * ∫⁻ b in Ioo (-π) π, J b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r * Fun r) (g := J)
      hfm.aemeasurable hJm.aemeasurable
  have hsub : Ioo (-(π / 2)) (π / 2) ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hJint : ∫⁻ b in Ioo (-π) π, J b
      = ∫⁻ beta in Ioo (-(π / 2)) (π / 2), Ang (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) := by
    rw [hJ, setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.2 hsub]
  rw [hG, lintegral_scale gam⁻¹ 1 hinv.ne' one_ne_zero H hHm, hpol, hprod, hJint, inv_inv,
    abs_of_pos h0, inv_one, abs_one, ENNReal.ofReal_one, one_mul, mul_assoc]

end HeatLimit
