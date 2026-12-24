-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Lines in the plane across a rim or a square edge (Theorem 4.1, steps 3 to 6) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real
open scoped ENNReal

/-- The indicator of a proposition, with values in `[0,∞]`. -/
private noncomputable def ind (P : Prop) : ℝ≥0∞ := by
  classical exact if P then 1 else 0

private theorem ind_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; exact ite_eq_left h

private theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; exact ite_eq_right h

private theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

private theorem ind_mul (P Q : Prop) : ind P * ind Q = ind (P ∧ Q) := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ind_true hP, ind_true hQ, ind_true (And.intro hP hQ), one_mul]
    · rw [ind_true hP, ind_false hQ, ind_false (fun h : P ∧ Q => hQ h.2), one_mul]
  · rw [ind_false hP, ind_false (fun h : P ∧ Q => hP h.1), zero_mul]

private theorem ind_ne_top (P : Prop) : ind P ≠ ∞ := by
  by_cases hP : P
  · rw [ind_true hP]; exact ENNReal.one_ne_top
  · rw [ind_false hP]; exact ENNReal.zero_ne_top

private theorem measurable_ind {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (h : MeasurableSet {x | P x}) : Measurable fun x => ind (P x) := by
  unfold ind
  exact Measurable.ite h measurable_const measurable_const

private theorem setL {α : Type*} [MeasurableSpace α] (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) (f : α → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x, ind (x ∈ s) * f x ∂μ := by
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ind_true hx, one_mul]
  · rw [Set.indicator_of_notMem hx, ind_false hx, zero_mul]

private theorem dbl (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), F x s
      = ∫⁻ x : ℝ, ∫⁻ s : ℝ, ind (0 < x ∧ 0 < s) * F x s := by
  refine (setL volume measurableSet_Ioi _).trans (lintegral_congr fun x => ?_)
  calc ind (x ∈ Ioi (0 : ℝ)) * ∫⁻ s in Ioi (0 : ℝ), F x s
      = ind (0 < x) * ∫⁻ s : ℝ, ind (0 < s) * F x s :=
        congrArg (fun t => ind (0 < x) * t) (setL volume measurableSet_Ioi (F x))
    _ = ∫⁻ s : ℝ, ind (0 < x) * (ind (0 < s) * F x s) :=
        (lintegral_const_mul' _ _ (ind_ne_top _)).symm
    _ = ∫⁻ s : ℝ, ind (0 < x ∧ 0 < s) * F x s :=
        lintegral_congr fun s => by rw [← mul_assoc, ind_mul]

private theorem tonelli (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f p = ∫⁻ a : ℝ, ∫⁻ b : ℝ, f (a, b) := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod f hf.aemeasurable

/-- The length of `(0, z)`. -/
private theorem length_ind (z : ℝ) : ∫⁻ x : ℝ, ind (0 < x ∧ x < z) = ENNReal.ofReal z := by
  have h := setL volume (measurableSet_Ioo (a := (0 : ℝ)) (b := z)) (fun _ => (1 : ℝ≥0∞))
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul] at h
  rw [h]
  exact lintegral_congr fun x => (mul_one _).symm

/-- `∫∫ f (x + s) = ∫ z f z` over the quadrant. -/
theorem lintegral_quadrant (Fun : ℝ → ℝ≥0∞) (hFun : Measurable Fun) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Fun (x + s) = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * Fun z := by
  have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hm : Measurable (Function.uncurry fun x z : ℝ => ind (0 < x ∧ x < z) * Fun z) :=
    (measurable_ind hs).mul (hFun.comp measurable_snd)
  have hz : ∀ z : ℝ, Measurable fun x : ℝ => ind (0 < x ∧ x < z) := fun z =>
    measurable_ind ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const) : MeasurableSet {x : ℝ | 0 < x ∧ x < z})
  calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Fun (x + s)
      = ∫⁻ x : ℝ, ∫⁻ s : ℝ, ind (0 < x ∧ 0 < s) * Fun (x + s) := dbl fun x s => Fun (x + s)
    _ = ∫⁻ x : ℝ, ∫⁻ z : ℝ, ind (0 < x ∧ 0 < z - x) * Fun (x + (z - x)) :=
        lintegral_congr fun x =>
          (lintegral_sub_right_eq_self (fun s : ℝ => ind (0 < x ∧ 0 < s) * Fun (x + s)) x).symm
    _ = ∫⁻ x : ℝ, ∫⁻ z : ℝ, ind (0 < x ∧ x < z) * Fun z := by
        refine lintegral_congr fun x => lintegral_congr fun z => ?_
        rw [show x + (z - x) = z by ring,
          ind_congr (show (0 < x ∧ 0 < z - x) ↔ (0 < x ∧ x < z) from
            and_congr_right fun _ => sub_pos)]
    _ = ∫⁻ z : ℝ, ∫⁻ x : ℝ, ind (0 < x ∧ x < z) * Fun z :=
        lintegral_lintegral_swap (f := fun x z : ℝ => ind (0 < x ∧ x < z) * Fun z) hm.aemeasurable
    _ = ∫⁻ z : ℝ, ind (z ∈ Ioi (0 : ℝ)) * (ENNReal.ofReal z * Fun z) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const _ (hz z), length_ind z]
        by_cases h : 0 < z
        · rw [ind_true (show z ∈ Ioi (0 : ℝ) from h), one_mul]
        · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_mul, mul_zero]
    _ = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * Fun z :=
        (setL volume measurableSet_Ioi fun z => ENNReal.ofReal z * Fun z).symm

/-- The mean of the squared factor along the lines, `∫ z (∫_z^∞ G)² dz`. -/
noncomputable def lineMoment (Gw : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal z * (∫⁻ d in Ioi z, Gw d) ^ 2

private noncomputable def tailG (Gw : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ := ∫⁻ d in Ioi z, Gw d

/-- The line upwards from `(a, b)` enters the quadrant at `x + s = entry a b`. -/
private noncomputable def entry (a b : ℝ) : ℝ := max (a + b) |a - b|

private theorem measurable_tailG (Gw : ℝ → ℝ≥0∞) : Measurable (tailG Gw) := by
  have h : Antitone (tailG Gw) := fun a b hab => by
    unfold tailG
    exact lintegral_mono_set (Ioi_subset_Ioi hab)
  exact h.measurable

private theorem measurable_entry : Measurable fun p : ℝ × ℝ => entry p.1 p.2 := by
  unfold entry
  exact ((continuous_fst.add continuous_snd).max (continuous_fst.sub continuous_snd).abs).measurable

private theorem measurable_tail_entry (Gw : ℝ → ℝ≥0∞) :
    Measurable fun p : ℝ × ℝ => tailG Gw (entry p.1 p.2) :=
  (measurable_tailG Gw).comp measurable_entry

private theorem entry_comm (a b : ℝ) : entry a b = entry b a := by
  unfold entry; rw [add_comm a b, abs_sub_comm a b]

private theorem entry_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : entry a b = a + b := by
  unfold entry
  exact max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem entry_neg {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) : entry a b = b - a := by
  unfold entry
  rw [abs_of_nonpos (by linarith : a - b ≤ 0), max_eq_right (by linarith : a + b ≤ -(a - b)),
    neg_sub]

private theorem entry_lt_iff (a b r : ℝ) :
    entry a b < a + b + 2 * r ↔ (0 < r ∧ 0 < a + r ∧ 0 < b + r) := by
  unfold entry
  rw [max_lt_iff, abs_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The substitution `d = c + 2 r`. -/
private theorem lintegral_double (g : ℝ → ℝ≥0∞) (hg : Measurable g) (c : ℝ) :
    ∫⁻ r : ℝ, 2 * g (c + 2 * r) = ∫⁻ d : ℝ, g d := by
  have h2 : ENNReal.ofReal |(2 : ℝ)| • Measure.map (fun x : ℝ => 2 * x) volume = volume :=
    Real.smul_map_volume_mul_left (two_ne_zero : (2 : ℝ) ≠ 0)
  have ha : ENNReal.ofReal |(2 : ℝ)| = 2 := by
    rw [abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_ofNat 2
  have hc : Measurable fun d : ℝ => g (c + d) := hg.comp (measurable_const.add measurable_id)
  have hd : Measurable fun x : ℝ => 2 * x := measurable_const.mul measurable_id
  symm
  calc ∫⁻ d : ℝ, g d = ∫⁻ d : ℝ, g (c + d) := (lintegral_add_left_eq_self g c).symm
    _ = ∫⁻ d : ℝ, g (c + d)
          ∂(ENNReal.ofReal |(2 : ℝ)| • Measure.map (fun x : ℝ => 2 * x) volume) := by rw [h2]
    _ = ENNReal.ofReal |(2 : ℝ)| • ∫⁻ d : ℝ, g (c + d) ∂(Measure.map (fun x : ℝ => 2 * x) volume) :=
        lintegral_smul_measure _ _
    _ = 2 * ∫⁻ r : ℝ, g (c + 2 * r) := by
        rw [lintegral_map hc hd, ha, smul_eq_mul]
    _ = ∫⁻ r : ℝ, 2 * g (c + 2 * r) := (lintegral_const_mul' _ _ ENNReal.ofNat_ne_top).symm

/-- The integral over the part of the line in the quadrant. -/
private theorem line_factor (Gw : ℝ → ℝ≥0∞) (hGw : Measurable Gw) (a b : ℝ) :
    ∫⁻ r : ℝ, ind (0 < r ∧ 0 < a + r ∧ 0 < b + r) * (2 * Gw (a + b + 2 * r))
      = tailG Gw (entry a b) := by
  have hm : Measurable fun d : ℝ => ind (d ∈ Ioi (entry a b)) * Gw d :=
    (measurable_ind (P := fun d : ℝ => d ∈ Ioi (entry a b)) measurableSet_Ioi).mul hGw
  calc ∫⁻ r : ℝ, ind (0 < r ∧ 0 < a + r ∧ 0 < b + r) * (2 * Gw (a + b + 2 * r))
      = ∫⁻ r : ℝ, 2 * (ind (a + b + 2 * r ∈ Ioi (entry a b)) * Gw (a + b + 2 * r)) := by
        refine lintegral_congr fun r => ?_
        rw [ind_congr (show a + b + 2 * r ∈ Ioi (entry a b) ↔ (0 < r ∧ 0 < a + r ∧ 0 < b + r) from
          entry_lt_iff a b r), mul_left_comm]
    _ = ∫⁻ d : ℝ, ind (d ∈ Ioi (entry a b)) * Gw d :=
        lintegral_double (fun d : ℝ => ind (d ∈ Ioi (entry a b)) * Gw d) hm (a + b)
    _ = tailG Gw (entry a b) := (setL volume measurableSet_Ioi Gw).symm

private theorem rot (H : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) :
    ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ, H x s r = ∫⁻ r : ℝ, ∫⁻ x : ℝ, ∫⁻ s : ℝ, H x s r := by
  have h1 : ∀ x : ℝ, Measurable (Function.uncurry fun s r : ℝ => H x s r) := fun x =>
    hH.comp (measurable_const.prodMk measurable_id : Measurable fun q : ℝ × ℝ => (x, q))
  have hφ : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun p : (ℝ × ℝ) × ℝ => H p.1.1 p.2 p.1.2 := hH.comp hφ
  have h2 : Measurable (Function.uncurry fun x r : ℝ => ∫⁻ s : ℝ, H x s r) :=
    h3.lintegral_prod_right'
  calc ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ, H x s r
      = ∫⁻ x : ℝ, ∫⁻ r : ℝ, ∫⁻ s : ℝ, H x s r :=
        lintegral_congr fun x =>
          lintegral_lintegral_swap (f := fun s r : ℝ => H x s r) (h1 x).aemeasurable
    _ = ∫⁻ r : ℝ, ∫⁻ x : ℝ, ∫⁻ s : ℝ, H x s r :=
        lintegral_lintegral_swap (f := fun x r : ℝ => ∫⁻ s : ℝ, H x s r) h2.aemeasurable

/-- Tonelli and the shear along the direction `(1, 1)`. -/
private theorem shear (H : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) :
    ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ, H x s r
      = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ r : ℝ, H (a + r) (b + r) r := by
  have m2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_fst.comp measurable_snd
  have m3 : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.comp measurable_snd
  have hφ : Measurable fun p : ℝ × ℝ × ℝ => (p.1 + p.2.2, p.2.1 + p.2.2, p.2.2) :=
    (measurable_fst.add m3).prodMk ((m2.add m3).prodMk m3)
  have hH' : Measurable fun p : ℝ × ℝ × ℝ => H (p.1 + p.2.2) (p.2.1 + p.2.2) p.2.2 := hH.comp hφ
  calc ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ, H x s r
      = ∫⁻ r : ℝ, ∫⁻ x : ℝ, ∫⁻ s : ℝ, H x s r := rot H hH
    _ = ∫⁻ r : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, H (a + r) (b + r) r := by
        refine lintegral_congr fun r => ?_
        calc ∫⁻ x : ℝ, ∫⁻ s : ℝ, H x s r
            = ∫⁻ a : ℝ, ∫⁻ s : ℝ, H (a + r) s r :=
              (lintegral_add_right_eq_self (fun x : ℝ => ∫⁻ s : ℝ, H x s r) r).symm
          _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, H (a + r) (b + r) r :=
              lintegral_congr fun a =>
                (lintegral_add_right_eq_self (fun s : ℝ => H (a + r) s r) r).symm
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ r : ℝ, H (a + r) (b + r) r :=
        (rot (fun a b r : ℝ => H (a + r) (b + r) r) hH').symm

/-- The change of variables from the upper point to the lower point of a line. -/
private theorem lines_eq (Gw : ℝ → ℝ≥0∞) (hGw : Measurable Gw) (E : ℝ × ℝ → ℝ≥0∞)
    (hE : Measurable E) :
    ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ,
        ind (0 < x ∧ 0 < s) * (Gw (x + s) * (ind (0 < r) * (2 * E (x - r, s - r))))
      = ∫⁻ p : ℝ × ℝ, tailG Gw (entry p.1 p.2) * E p := by
  have m2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_fst.comp measurable_snd
  have m3 : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.comp measurable_snd
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const m2)
  have hr : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.2.2} := measurableSet_lt measurable_const m3
  have hG : Measurable fun p : ℝ × ℝ × ℝ => Gw (p.1 + p.2.1) := hGw.comp (measurable_fst.add m2)
  have hφ : Measurable fun p : ℝ × ℝ × ℝ => (p.1 - p.2.2, p.2.1 - p.2.2) :=
    (measurable_fst.sub m3).prodMk (m2.sub m3)
  have hE' : Measurable fun p : ℝ × ℝ × ℝ => E (p.1 - p.2.2, p.2.1 - p.2.2) := hE.comp hφ
  have hH : Measurable fun p : ℝ × ℝ × ℝ => ind (0 < p.1 ∧ 0 < p.2.1) *
      (Gw (p.1 + p.2.1) * (ind (0 < p.2.2) * (2 * E (p.1 - p.2.2, p.2.1 - p.2.2)))) :=
    (measurable_ind hs).mul (hG.mul ((measurable_ind hr).mul (measurable_const.mul hE')))
  have hK : ∀ a b : ℝ, Measurable fun r : ℝ =>
      ind (0 < r ∧ 0 < a + r ∧ 0 < b + r) * (2 * Gw (a + b + 2 * r)) := by
    intro a b
    have ht : MeasurableSet {r : ℝ | 0 < r ∧ 0 < a + r ∧ 0 < b + r} :=
      (measurableSet_lt measurable_const measurable_id).inter
        ((measurableSet_lt measurable_const (measurable_const.add measurable_id)).inter
          (measurableSet_lt measurable_const (measurable_const.add measurable_id)))
    have hl : Measurable fun r : ℝ => a + b + 2 * r :=
      measurable_const.add (measurable_const.mul measurable_id)
    exact (measurable_ind ht).mul (measurable_const.mul (hGw.comp hl))
  calc ∫⁻ x : ℝ, ∫⁻ s : ℝ, ∫⁻ r : ℝ,
        ind (0 < x ∧ 0 < s) * (Gw (x + s) * (ind (0 < r) * (2 * E (x - r, s - r))))
      = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ r : ℝ, ind (0 < a + r ∧ 0 < b + r) *
          (Gw (a + r + (b + r)) * (ind (0 < r) * (2 * E (a + r - r, b + r - r)))) :=
        shear (fun x s r : ℝ =>
          ind (0 < x ∧ 0 < s) * (Gw (x + s) * (ind (0 < r) * (2 * E (x - r, s - r))))) hH
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, tailG Gw (entry a b) * E (a, b) := by
        refine lintegral_congr fun a => lintegral_congr fun b => ?_
        rw [← line_factor Gw hGw a b, ← lintegral_mul_const _ (hK a b)]
        refine lintegral_congr fun r => ?_
        rw [add_sub_cancel_right, add_sub_cancel_right,
          show a + r + (b + r) = a + b + 2 * r by ring, ← ind_mul (0 < r)]
        ring
    _ = ∫⁻ p : ℝ × ℝ, tailG Gw (entry p.1 p.2) * E p :=
        (tonelli (fun p : ℝ × ℝ => tailG Gw (entry p.1 p.2) * E p)
          ((measurable_tail_entry Gw).mul hE)).symm

private theorem ind_mul_sq (P : Prop) (x : ℝ≥0∞) : (ind P * x) ^ (2 : ℝ) = ind P * x ^ 2 := by
  rw [ENNReal.rpow_two]
  by_cases h : P
  · rw [ind_true h, one_mul, one_mul]
  · rw [ind_false h, zero_mul, zero_mul]
    exact zero_pow two_ne_zero

/-- Cauchy-Schwarz over the set `A` of lower points. -/
private theorem cauchy (Gw : ℝ → ℝ≥0∞) (eps : ℝ × ℝ → ℝ≥0∞) (heps : Measurable eps)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (C : ℝ≥0∞)
    (hC : ∫⁻ p : ℝ × ℝ, ind (p ∈ A) * tailG Gw (entry p.1 p.2) ^ 2 ≤ C) :
    ∫⁻ p : ℝ × ℝ, tailG Gw (entry p.1 p.2) * (ind (p ∈ A) * eps p)
      ≤ C ^ (1 / 2 : ℝ) * (∫⁻ p in A, eps p ^ 2) ^ (1 / 2 : ℝ) := by
  have hi : Measurable fun p : ℝ × ℝ => ind (p ∈ A) :=
    measurable_ind (P := fun p : ℝ × ℝ => p ∈ A) hA
  have hf : Measurable fun p : ℝ × ℝ => ind (p ∈ A) * tailG Gw (entry p.1 p.2) :=
    hi.mul (measurable_tail_entry Gw)
  have hg : Measurable fun p : ℝ × ℝ => ind (p ∈ A) * eps p := hi.mul heps
  have h1 : ∫⁻ p : ℝ × ℝ, (ind (p ∈ A) * tailG Gw (entry p.1 p.2)) ^ (2 : ℝ) ≤ C :=
    le_trans (le_of_eq (lintegral_congr fun p => ind_mul_sq _ _)) hC
  have h2 : ∫⁻ p : ℝ × ℝ, (ind (p ∈ A) * eps p) ^ (2 : ℝ) = ∫⁻ p in A, eps p ^ 2 :=
    (lintegral_congr fun p => ind_mul_sq _ _).trans
      (setL volume hA fun p : ℝ × ℝ => eps p ^ 2).symm
  calc ∫⁻ p : ℝ × ℝ, tailG Gw (entry p.1 p.2) * (ind (p ∈ A) * eps p)
      = ∫⁻ p : ℝ × ℝ, ((fun p : ℝ × ℝ => ind (p ∈ A) * tailG Gw (entry p.1 p.2)) *
          (fun p : ℝ × ℝ => ind (p ∈ A) * eps p)) p := by
        refine lintegral_congr fun p => ?_
        rw [Pi.mul_apply]
        by_cases h : p ∈ A
        · simp only [ind_true h, one_mul]
        · simp only [ind_false h, zero_mul, mul_zero]
    _ ≤ (∫⁻ p : ℝ × ℝ, (ind (p ∈ A) * tailG Gw (entry p.1 p.2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ p : ℝ × ℝ, (ind (p ∈ A) * eps p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          hf.aemeasurable hg.aemeasurable
    _ ≤ C ^ (1 / 2 : ℝ) * (∫⁻ p in A, eps p ^ 2) ^ (1 / 2 : ℝ) := by
        rw [h2]
        exact mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) le_rfl

/-- The estimate for a general set `A` of lower points. -/
private theorem lines_le (Gw : ℝ → ℝ≥0∞) (hGw : Measurable Gw) (eps : ℝ × ℝ → ℝ≥0∞)
    (heps : Measurable eps) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (S : ℝ → ℝ → Set ℝ) (hS : ∀ x s, MeasurableSet (S x s))
    (hSA : ∀ x s r : ℝ, 0 < x → 0 < s → (r ∈ S x s ↔ 0 < r ∧ (x - r, s - r) ∈ A)) (C : ℝ≥0∞)
    (hC : ∫⁻ p : ℝ × ℝ, ind (p ∈ A) * tailG Gw (entry p.1 p.2) ^ 2 ≤ C) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        Gw (x + s) * ∫⁻ r in S x s, 2 * eps (x - r, s - r)
      ≤ C ^ (1 / 2 : ℝ) * (∫⁻ p in A, eps p ^ 2) ^ (1 / 2 : ℝ) := by
  have hE : Measurable fun p : ℝ × ℝ => ind (p ∈ A) * eps p :=
    (measurable_ind (P := fun p : ℝ × ℝ => p ∈ A) hA).mul heps
  have hr : Measurable fun r : ℝ => ind (0 < r) :=
    measurable_ind (measurableSet_lt measurable_const measurable_id : MeasurableSet {r : ℝ | 0 < r})
  have hin : ∀ x s : ℝ, Measurable fun r : ℝ =>
      ind (0 < r) * (2 * (ind ((x - r, s - r) ∈ A) * eps (x - r, s - r))) := by
    intro x s
    have hφ : Measurable fun r : ℝ => (x - r, s - r) :=
      (measurable_const.sub measurable_id).prodMk (measurable_const.sub measurable_id)
    exact hr.mul (measurable_const.mul (hE.comp hφ))
  refine le_trans (le_of_eq ?_) (cauchy Gw eps heps A hA C hC)
  refine Eq.trans ?_ (lines_eq Gw hGw (fun p : ℝ × ℝ => ind (p ∈ A) * eps p) hE)
  refine (dbl fun x s : ℝ => Gw (x + s) * ∫⁻ r in S x s, 2 * eps (x - r, s - r)).trans ?_
  refine lintegral_congr fun x => lintegral_congr fun s => ?_
  by_cases h : 0 < x ∧ 0 < s
  · simp only [ind_true h, one_mul]
    rw [lintegral_const_mul _ (hin x s), setL volume (hS x s)]
    refine congrArg (fun t => Gw (x + s) * t) (lintegral_congr fun r => ?_)
    rw [ind_congr (hSA x s r h.1 h.2), ← ind_mul]
    ring
  · simp only [ind_false h, zero_mul, lintegral_zero]

private theorem moment_pp (Gw : ℝ → ℝ≥0∞) :
    ∫⁻ a : ℝ, ∫⁻ b : ℝ, ind (0 < a ∧ 0 < b) * tailG Gw (a + b) ^ 2 = lineMoment Gw :=
  (dbl fun a b : ℝ => tailG Gw (a + b) ^ 2).symm.trans
    (lintegral_quadrant (fun z : ℝ => tailG Gw z ^ 2) ((measurable_tailG Gw).pow_const (2 : ℕ)))

private theorem mset_pp : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

private theorem mset_np : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∧ 0 < p.2} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)

/-- The lower points inside the quadrant. -/
private theorem part_pp (Gw : ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × ℝ, ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 = lineMoment Gw := by
  refine (tonelli (fun p : ℝ × ℝ => ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2)
    ((measurable_ind mset_pp).mul ((measurable_tail_entry Gw).pow_const (2 : ℕ)))).trans ?_
  refine Eq.trans ?_ (moment_pp Gw)
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  by_cases h : 0 < a ∧ 0 < b
  · simp only [entry_pos h.1 h.2]
  · simp only [ind_false h, zero_mul]

/-- The lower points to the left of the quadrant. -/
private theorem part_np (Gw : ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × ℝ, ind (p.1 ≤ 0 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 = lineMoment Gw := by
  refine (tonelli (fun p : ℝ × ℝ => ind (p.1 ≤ 0 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2)
    ((measurable_ind mset_np).mul ((measurable_tail_entry Gw).pow_const (2 : ℕ)))).trans ?_
  refine Eq.trans ?_ (moment_pp Gw)
  refine (lintegral_neg_eq_self (μ := (volume : Measure ℝ)) (fun a : ℝ => ∫⁻ b : ℝ,
    ind (a ≤ 0 ∧ 0 < b) * tailG Gw (entry a b) ^ 2)).symm.trans ?_
  have h0 : ({0}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with a ha
  have ha0 : a ≠ 0 := ha
  refine lintegral_congr fun b => ?_
  by_cases h : 0 < a ∧ 0 < b
  · have hna : -a ≤ 0 := by linarith [h.1]
    have h' : -a ≤ 0 ∧ 0 < b := ⟨hna, h.2⟩
    have e : entry (-a) b = a + b := by rw [entry_neg hna h.2]; ring
    simp only [ind_true h, ind_true h', e]
  · have h' : ¬ (-a ≤ 0 ∧ 0 < b) := fun k =>
      h ⟨lt_of_le_of_ne (by linarith [k.1]) (Ne.symm ha0), k.2⟩
    simp only [ind_false h, ind_false h', zero_mul]

/-- The lower points below the quadrant: the mirror image. -/
private theorem part_pn (Gw : ℝ → ℝ≥0∞) :
    ∫⁻ p : ℝ × ℝ, ind (0 < p.1 ∧ p.2 ≤ 0) * tailG Gw (entry p.1 p.2) ^ 2 = lineMoment Gw := by
  refine Eq.trans ?_ (part_np Gw)
  have h := lintegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p : ℝ × ℝ => ind (0 < p.1 ∧ p.2 ≤ 0) * tailG Gw (entry p.1 p.2) ^ 2)
  refine Eq.trans h.symm (lintegral_congr fun p => ?_)
  change ind (0 < p.2 ∧ p.1 ≤ 0) * tailG Gw (entry p.2 p.1) ^ 2 = _
  rw [ind_congr (and_comm : (0 < p.2 ∧ p.1 ≤ 0) ↔ _), entry_comm p.2 p.1]

/-- Rims. From the point `(x, s)` follow the line in the direction `-(1, 1)` down to the wall `s = 0`. -/
theorem rim_lines (Gw : ℝ → ℝ≥0∞) (hGw : Measurable Gw) (eps : ℝ × ℝ → ℝ≥0∞) (heps : Measurable eps) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Gw (x + s) * ∫⁻ r in Ioo 0 s, 2 * eps (x - r, s - r)
      ≤ (2 * lineMoment Gw) ^ (1 / 2 : ℝ) * (∫⁻ p in {p : ℝ × ℝ | 0 < p.2}, eps p ^ 2) ^ (1 / 2 : ℝ) := by
  have hA : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hW := (measurable_tail_entry Gw).pow_const (2 : ℕ)
  have hpp : Measurable fun p : ℝ × ℝ =>
      ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 := (measurable_ind mset_pp).mul hW
  refine lines_le Gw hGw eps heps {p : ℝ × ℝ | 0 < p.2} hA (fun _ s => Ioo 0 s)
    (fun _ _ => measurableSet_Ioo) (fun x s r _ _ => ?_) (2 * lineMoment Gw) (le_of_eq ?_)
  · change (0 < r ∧ r < s) ↔ (0 < r ∧ 0 < s - r)
    exact and_congr_right fun _ => sub_pos.symm
  · calc ∫⁻ p : ℝ × ℝ, ind (p ∈ {p : ℝ × ℝ | 0 < p.2}) * tailG Gw (entry p.1 p.2) ^ 2
        = ∫⁻ p : ℝ × ℝ, (ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 +
            ind (p.1 ≤ 0 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2) := by
          refine lintegral_congr fun p => ?_
          change ind (0 < p.2) * _ = _
          by_cases h2 : 0 < p.2
          · by_cases h1 : 0 < p.1
            · have k : ¬ (p.1 ≤ 0 ∧ 0 < p.2) := fun k => absurd h1 (not_lt.2 k.1)
              rw [ind_true h2, ind_true (And.intro h1 h2), ind_false k, zero_mul, add_zero]
            · have k : ¬ (0 < p.1 ∧ 0 < p.2) := fun k => h1 k.1
              rw [ind_true h2, ind_false k, ind_true (And.intro (not_lt.1 h1) h2), zero_mul,
                zero_add]
          · have k1 : ¬ (0 < p.1 ∧ 0 < p.2) := fun k => h2 k.2
            have k2 : ¬ (p.1 ≤ 0 ∧ 0 < p.2) := fun k => h2 k.2
            rw [ind_false h2, ind_false k1, ind_false k2, zero_mul, add_zero]
      _ = lineMoment Gw + lineMoment Gw := by
          rw [lintegral_add_left hpp, part_pp, part_np]
      _ = 2 * lineMoment Gw := (two_mul _).symm

/-- Square edges. From the point `(x, s)` follow the same line until it reaches one of the two faces,
`s = 0, x ≤ 0` or `x = 0, s ≤ 0`. -/
theorem square_lines (Gw : ℝ → ℝ≥0∞) (hGw : Measurable Gw) (eps : ℝ × ℝ → ℝ≥0∞) (heps : Measurable eps) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), Gw (x + s) * ∫⁻ r in Ioo 0 (max x s), 2 * eps (x - r, s - r)
      ≤ (3 * lineMoment Gw) ^ (1 / 2 : ℝ) *
        (∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}, eps p ^ 2) ^ (1 / 2 : ℝ) := by
  have hA : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd)
  have hW := (measurable_tail_entry Gw).pow_const (2 : ℕ)
  have hpp : Measurable fun p : ℝ × ℝ =>
      ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 := (measurable_ind mset_pp).mul hW
  have hnp : Measurable fun p : ℝ × ℝ =>
      ind (p.1 ≤ 0 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 := (measurable_ind mset_np).mul hW
  refine lines_le Gw hGw eps heps {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} hA (fun x s => Ioo 0 (max x s))
    (fun _ _ => measurableSet_Ioo) (fun x s r _ _ => ?_) (3 * lineMoment Gw) (le_of_eq ?_)
  · change (0 < r ∧ r < max x s) ↔ (0 < r ∧ (0 < x - r ∨ 0 < s - r))
    rw [lt_max_iff, sub_pos, sub_pos]
  · calc ∫⁻ p : ℝ × ℝ, ind (p ∈ {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}) * tailG Gw (entry p.1 p.2) ^ 2
        = ∫⁻ p : ℝ × ℝ, (ind (0 < p.1 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 +
            (ind (p.1 ≤ 0 ∧ 0 < p.2) * tailG Gw (entry p.1 p.2) ^ 2 +
              ind (0 < p.1 ∧ p.2 ≤ 0) * tailG Gw (entry p.1 p.2) ^ 2)) := by
          refine lintegral_congr fun p => ?_
          change ind (0 < p.1 ∨ 0 < p.2) * _ = _
          by_cases h1 : 0 < p.1
          · have n1 : ¬ (p.1 ≤ 0 ∧ 0 < p.2) := fun k => absurd h1 (not_lt.2 k.1)
            by_cases h2 : 0 < p.2
            · have n2 : ¬ (0 < p.1 ∧ p.2 ≤ 0) := fun k => absurd h2 (not_lt.2 k.2)
              rw [ind_true (Or.inl h1 : 0 < p.1 ∨ 0 < p.2), ind_true (And.intro h1 h2),
                ind_false n1, ind_false n2, zero_mul, add_zero, add_zero]
            · have n2 : ¬ (0 < p.1 ∧ 0 < p.2) := fun k => h2 k.2
              rw [ind_true (Or.inl h1 : 0 < p.1 ∨ 0 < p.2), ind_false n2, ind_false n1,
                ind_true (And.intro h1 (not_lt.1 h2)), zero_mul, zero_add, zero_add]
          · have n1 : ¬ (0 < p.1 ∧ 0 < p.2) := fun k => h1 k.1
            have n2 : ¬ (0 < p.1 ∧ p.2 ≤ 0) := fun k => h1 k.1
            by_cases h2 : 0 < p.2
            · rw [ind_true (Or.inr h2 : 0 < p.1 ∨ 0 < p.2), ind_false n1, ind_false n2,
                ind_true (And.intro (not_lt.1 h1) h2), zero_mul, zero_add, add_zero]
            · have n3 : ¬ (p.1 ≤ 0 ∧ 0 < p.2) := fun k => h2 k.2
              have n4 : ¬ (0 < p.1 ∨ 0 < p.2) := fun k => k.elim h1 h2
              rw [ind_false n1, ind_false n2, ind_false n3, ind_false n4, zero_mul, add_zero,
                add_zero]
      _ = lineMoment Gw + (lineMoment Gw + lineMoment Gw) := by
          rw [lintegral_add_left hpp,
            lintegral_add_left hnp, part_pp, part_np, part_pn]
      _ = 3 * lineMoment Gw := by ring

end HeatLimit
