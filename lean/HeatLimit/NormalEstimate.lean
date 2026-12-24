-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Hardy
public import HeatLimit.Strain
public import HeatLimit.Trial
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The estimate along the normals (Theorem 3.2, steps 5 to 8, and Theorem 5.1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h k : ℝ}

private lemma factor_antitone {kap rho len : ℝ} (hrho : 0 ≤ rho) (hkap : -rho ≤ kap) :
    AntitoneOn (fun s ↦ (1 - kap * s) / (1 + rho * s)) (Ioo 0 len) := by
  intro r hr s hs hrs
  have hpr : 0 < 1 + rho * r := by nlinarith [hr.1]
  have hps : 0 < 1 + rho * s := by nlinarith [hs.1]
  rw [div_le_div_iff₀ hps hpr]
  nlinarith

/-- The volume element on a normal is `(1 + rho s)²` times a function that does not increase. -/
theorem Faces.volume_antitone (W : Faces D rho h) (hrho : 0 ≤ rho) {y : D.Bd} (hy : y ∈ D.G) :
    AntitoneOn (fun s ↦ (1 - W.kap1 y * s) * (1 - W.kap2 y * s) / (1 + rho * s) ^ 2) (Ioo 0 (W.len y)) := by
  intro r hr s hs hrs
  have h1 := factor_antitone (len := W.len y) hrho (W.kap1_ge y hy) hr hs hrs
  have h2 := factor_antitone (len := W.len y) hrho (W.kap2_ge y hy) hr hs hrs
  have hmul : ((1 - W.kap1 y * s) / (1 + rho * s)) * ((1 - W.kap2 y * s) / (1 + rho * s)) ≤
      ((1 - W.kap1 y * r) / (1 + rho * r)) * ((1 - W.kap2 y * r) / (1 + rho * r)) :=
    mul_le_mul h1 h2 (div_nonneg (W.volume_pos y hy s hs).2.le (by nlinarith [hs.1]))
      (div_nonneg (W.volume_pos y hy r hr).1.le (by nlinarith [hr.1]))
  have eq1 : ((1 - W.kap1 y * s) / (1 + rho * s)) * ((1 - W.kap2 y * s) / (1 + rho * s)) =
      (1 - W.kap1 y * s) * (1 - W.kap2 y * s) / (1 + rho * s) ^ 2 := by
    rw [div_mul_div_comm, sq]
  have eq2 : ((1 - W.kap1 y * r) / (1 + rho * r)) * ((1 - W.kap2 y * r) / (1 + rho * r)) =
      (1 - W.kap1 y * r) * (1 - W.kap2 y * r) / (1 + rho * r) ^ 2 := by
    rw [div_mul_div_comm, sq]
  rwa [eq1, eq2] at hmul

theorem Faces.volume_le (W : Faces D rho h) (hrho : 0 ≤ rho) {y : D.Bd} (hy : y ∈ D.G) {s : ℝ}
    (hs : s ∈ Ioo 0 (W.len y)) : (1 - W.kap1 y * s) * (1 - W.kap2 y * s) ≤ (1 + rho * s) ^ 2 := by
  have hk1 := W.kap1_ge y hy
  have hk2 := W.kap2_ge y hy
  have hv := W.volume_pos y hy s hs
  have h1 : 1 - W.kap1 y * s ≤ 1 + rho * s := by nlinarith [hs.1]
  have h2 : 1 - W.kap2 y * s ≤ 1 + rho * s := by nlinarith [hs.1]
  calc (1 - W.kap1 y * s) * (1 - W.kap2 y * s)
      ≤ (1 + rho * s) * (1 + rho * s) := mul_le_mul h1 h2 hv.2.le (by nlinarith [hs.1])
    _ = (1 + rho * s) ^ 2 := by ring

private lemma seg_coe_real (b : ℝ) : seg (b : EReal) = Ioo 0 b := by
  ext s
  simp [seg, EReal.coe_lt_coe_iff]

private lemma single_normal_hardy (W : Faces D rho h) (hk : 0 < k) (hrho : 0 ≤ rho)
    {y : D.Bd} (hy : y ∈ D.G) (f df : ℝ → ℝ) (hfm : Measurable df)
    (hf0 : f 0 = 0) (hfc : ContinuousOn f (Ico 0 (W.len y)))
    (hfd : ∀ s ∈ Ioo 0 (W.len y), HasDerivAt f (df s) s) :
    ENNReal.ofReal (2 * k) * ∫⁻ s in Ioo 0 (W.len y),
        ENNReal.ofReal (prof k rho s * f s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))
      ≤ ∫⁻ s in Ioo 0 (W.len y),
        ENNReal.ofReal (df s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) := by
  by_cases htop : (∫⁻ s in Ioo 0 (W.len y),
      ENNReal.ofReal (df s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) = ⊤
  · rw [htop]; exact le_top
  let J0 : ℝ → ℝ := fun s ↦ (1 - W.kap1 y * s) * (1 - W.kap2 y * s) / (1 + rho * s) ^ 2
  have hseg : seg (W.len y : EReal) = Ioo 0 (W.len y) := seg_coe_real (W.len y)
  have hJ0 : ∀ s ∈ seg (W.len y : EReal), 0 ≤ J0 s := by
    rw [hseg]
    intro s hs
    have hv := W.volume_pos y hy s hs
    exact div_nonneg (mul_nonneg hv.1.le hv.2.le) (sq_nonneg _)
  have hanti : AntitoneOn J0 (seg (W.len y : EReal)) := by
    rw [hseg]; exact W.volume_antitone hrho hy
  have hJeq : ∀ s ∈ Ioo 0 (W.len y), (1 + rho * s) ^ 2 * J0 s = (1 - W.kap1 y * s) * (1 - W.kap2 y * s) := by
    intro s hs
    have hp : (1 + rho * s) ^ 2 ≠ 0 := by
      have : 0 < 1 + rho * s := by nlinarith [hs.1]
      exact pow_ne_zero 2 this.ne'
    dsimp [J0]
    exact mul_div_cancel₀ _ hp
  have hint : ∀ b ∈ seg (W.len y : EReal), IntervalIntegrable df volume 0 b := by
    rw [hseg]
    intro b hb
    have hJb_pos : 0 < J0 b := by
      have hv := W.volume_pos y hy b hb
      have hp : 0 < 1 + rho * b := by nlinarith [hb.1]
      exact div_pos (mul_pos hv.1 hv.2) (pow_pos hp 2)
    have h_l2 : ∫⁻ s in Ioo 0 b, ENNReal.ofReal (df s ^ 2) < ⊤ := by
      have hsub : Ioo 0 b ⊆ Ioo 0 (W.len y) := Ioo_subset_Ioo_right hb.2.le
      have hle : ∀ s ∈ Ioo 0 b, ENNReal.ofReal (J0 b) * ENNReal.ofReal (df s ^ 2) ≤
          ENNReal.ofReal (df s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) := by
        intro s hs
        have hs' : s ∈ Ioo 0 (W.len y) := hsub hs
        have hJle : J0 b ≤ (1 - W.kap1 y * s) * (1 - W.kap2 y * s) := by
          calc J0 b ≤ J0 s := W.volume_antitone hrho hy hs' hb hs.2.le
            _ ≤ (1 + rho * s) ^ 2 * J0 s := by
              have h1ps : 1 ≤ 1 + rho * s := by linarith [mul_nonneg hrho hs.1.le]
              have hp : 1 ≤ (1 + rho * s) ^ 2 := by nlinarith
              exact le_mul_of_one_le_left (hJ0 s (by rwa [hseg])) hp
            _ = (1 - W.kap1 y * s) * (1 - W.kap2 y * s) := hJeq s hs'
        rw [mul_comm]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hJle) _
      have h1 : ENNReal.ofReal (J0 b) * ∫⁻ s in Ioo 0 b, ENNReal.ofReal (df s ^ 2) < ⊤ := by
        rw [← lintegral_const_mul _ (hfm.pow_const 2).ennreal_ofReal]
        calc ∫⁻ s in Ioo 0 b, ENNReal.ofReal (J0 b) * ENNReal.ofReal (df s ^ 2)
            ≤ ∫⁻ s in Ioo 0 b, ENNReal.ofReal (df s ^ 2) *
                ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) :=
              setLIntegral_mono' measurableSet_Ioo hle
          _ ≤ ∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df s ^ 2) *
                ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) :=
              lintegral_mono_set hsub
          _ < ⊤ := lt_top_iff_ne_top.mpr htop
      have hpos' : ENNReal.ofReal (J0 b) ≠ 0 := (ENNReal.ofReal_pos.mpr hJb_pos).ne'
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top hpos'] at h1
      exact lt_irrefl ⊤ h1
    have h_int_on : IntegrableOn df (Ioo 0 b) volume := by
      let μb : Measure ℝ := volume.restrict (Ioo 0 b)
      have hfin : volume (Ioo 0 b) < ⊤ := by simp
      have h_int_lint : HasFiniteIntegral df μb := by
        rw [hasFiniteIntegral_iff_norm]
        have h_le1 : ∀ s : ℝ, ENNReal.ofReal ‖df s‖ ≤ 1 + ENNReal.ofReal (df s ^ 2) := by
          intro s
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs]
          nlinarith [sq_abs (df s), sq_nonneg (|df s| - 1)]
        calc ∫⁻ s, ENNReal.ofReal ‖df s‖ ∂μb
            ≤ ∫⁻ s, (1 + ENNReal.ofReal (df s ^ 2)) ∂μb := lintegral_mono h_le1
          _ = (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μb) + ∫⁻ s, ENNReal.ofReal (df s ^ 2) ∂μb :=
              lintegral_add_left measurable_const _
          _ = μb univ + ∫⁻ s in Ioo 0 b, ENNReal.ofReal (df s ^ 2) := by simp [μb]
          _ < ⊤ := ENNReal.add_lt_top.mpr ⟨by simpa [μb] using hfin, h_l2⟩
      exact ⟨hfm.aestronglyMeasurable, h_int_lint⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le]
    exact h_int_on
  have hff_eq : ∀ b ∈ seg (W.len y : EReal), f b = ∫ r in (0 : ℝ)..b, df r := by
    rw [hseg]
    intro b hb
    have hcont : ContinuousOn f (Icc 0 b) := hfc.mono (Icc_subset_Ico_right hb.2)
    have hder : ∀ s ∈ Ioo 0 b, HasDerivAt f (df s) s :=
      fun s hs ↦ hfd s ⟨hs.1, hs.2.trans hb.2⟩
    have hint_b : IntervalIntegrable df volume 0 b := hint b (by rwa [hseg])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hcont hder hint_b
    linarith [hf0]
  have hhardy := hardy_weighted k rho hk hrho (W.len y : EReal) J0 hJ0 hanti f df hint hff_eq
  rw [hseg] at hhardy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (2 * k) *
        (ENNReal.ofReal (prof k rho s * f s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)))
      = ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (2 * k * prof k rho s * f s ^ 2 * ((1 + rho * s) ^ 2 * J0 s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hprof : 0 ≤ prof k rho s := (prof_pos k rho s hk hrho hs.1.le).le
        have hvol : 0 ≤ (1 - W.kap1 y * s) * (1 - W.kap2 y * s) :=
          mul_nonneg (W.volume_pos y hy s hs).1.le (W.volume_pos y hy s hs).2.le
        rw [hJeq s hs, ← ENNReal.ofReal_mul (mul_nonneg hprof (sq_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
    _ ≤ ∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df s ^ 2 * ((1 + rho * s) ^ 2 * J0 s)) := hhardy
    _ = ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (df s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hJeq s hs, ENNReal.ofReal_mul (sq_nonneg _)]

/-- Lemma 3.1 on all normals, with the inequality of Cauchy and Schwarz: two functions `ff`, `vv` that vanish at the
wall, with the derivatives `df`, `dv` along the normals. -/
theorem Faces.normal_estimate (W : Faces D rho h) (hk : 0 < k) (hrho : 0 ≤ rho)
    (ff df vv dv : D.Bd → ℝ → ℝ) (hffm : Measurable (Function.uncurry ff)) (hdfm : Measurable (Function.uncurry df))
    (hvvm : Measurable (Function.uncurry vv)) (hdvm : Measurable (Function.uncurry dv))
    (hff0 : ∀ y ∈ D.G, ff y 0 = 0) (hffc : ∀ y ∈ D.G, ContinuousOn (ff y) (Ico 0 (W.len y)))
    (hffd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (ff y) (df y s) s)
    (hvv0 : ∀ y ∈ D.G, vv y 0 = 0) (hvvc : ∀ y ∈ D.G, ContinuousOn (vv y) (Ico 0 (W.len y)))
    (hvvd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (vv y) (dv y s) s) :
    ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ENNReal.ofReal (1 / (2 * k)) *
        (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
        (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) := by
  haveI : IsFiniteMeasure (D.surf.restrict D.G) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.area_ne_top.lt_top⟩
  let mu : Measure (D.Bd × ℝ) := (D.surf.restrict D.G).prod (volume : Measure ℝ)
  let S : Set (D.Bd × ℝ) := {p | 0 < p.2 ∧ p.2 < W.len p.1}
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : D.Bd × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {p : D.Bd × ℝ | p.2 < W.len p.1} :=
      measurableSet_lt measurable_snd (W.measurable_len.comp measurable_fst)
    exact h1.inter h2
  let J : D.Bd × ℝ → ℝ := fun p ↦ (1 - W.kap1 p.1 * p.2) * (1 - W.kap2 p.1 * p.2)
  have hJm : Measurable J := by
    refine ((measurable_const.sub ((W.measurable_kap1.comp measurable_fst).mul measurable_snd)).mul
      (measurable_const.sub ((W.measurable_kap2.comp measurable_fst).mul measurable_snd)))
  have hprofm : Measurable (fun s : ℝ ↦ prof k rho s) := by
    unfold prof xi
    fun_prop
  let A : D.Bd × ℝ → ℝ≥0∞ := S.indicator fun p ↦
    (ENNReal.ofReal (prof k rho p.2 * ff p.1 p.2 ^ 2) * ENNReal.ofReal (J p)) ^ (1 / 2 : ℝ)
  let B : D.Bd × ℝ → ℝ≥0∞ := S.indicator fun p ↦
    (ENNReal.ofReal (prof k rho p.2 * vv p.1 p.2 ^ 2) * ENNReal.ofReal (J p)) ^ (1 / 2 : ℝ)
  have hAm : Measurable A := by
    refine Measurable.indicator ?_ hSm
    exact (((hprofm.comp measurable_snd).mul (hffm.pow_const 2)).ennreal_ofReal.mul
      hJm.ennreal_ofReal).pow_const _
  have hBm : Measurable B := by
    refine Measurable.indicator ?_ hSm
    exact (((hprofm.comp measurable_snd).mul (hvvm.pow_const 2)).ennreal_ofReal.mul
      hJm.ennreal_ofReal).pow_const _
  have hLHS : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf = ∫⁻ p, A p * B p ∂mu := by
    have hprod := lintegral_prod (μ := D.surf.restrict D.G) (ν := (volume : Measure ℝ))
      (fun p ↦ A p * B p) (hAm.mul hBm).aemeasurable
    rw [hprod]
    refine setLIntegral_congr_fun D.measurable_G fun y hy ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo 0 (W.len y)
    · have hpS : (y, s) ∈ S := hs
      simp only [hs, indicator_of_mem, A, B, hpS, J]
      have hpr : 0 ≤ prof k rho s := (prof_pos k rho s hk hrho hs.1.le).le
      have hj : 0 ≤ (1 - W.kap1 y * s) * (1 - W.kap2 y * s) :=
        mul_nonneg (W.volume_pos y hy s hs).1.le (W.volume_pos y hy s hs).2.le
      have hL1 : ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) =
          ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s| * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
      have hR1 : (ENNReal.ofReal (prof k rho s * ff y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (prof k rho s * vv y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (((prof k rho s * ff y s ^ 2 * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) *
            (prof k rho s * vv y s ^ 2 * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)))) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg hpr (sq_nonneg _)),
          ← ENNReal.ofReal_mul (mul_nonneg hpr (sq_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      rw [hL1, hR1]
      congr 1
      have hsq : (prof k rho s * ff y s ^ 2 * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) *
          (prof k rho s * vv y s ^ 2 * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) =
          (prof k rho s * |ff y s| * |vv y s| * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ^ 2 := by
        rw [← sq_abs (ff y s), ← sq_abs (vv y s)]
        ring
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    · have hpS : (y, s) ∉ S := hs
      simp [hs, hpS, A, B]
  have hCS : ∫⁻ p, A p * B p ∂mu ≤ (∫⁻ p, A p ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) *
      (∫⁻ p, B p ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) := by
    have hpq : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    simpa [one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq mu hpq hAm.aemeasurable hBm.aemeasurable
  have hA2 : ∫⁻ p, A p ^ (2 : ℝ) ∂mu ≤ ENNReal.ofReal (1 / (2 * k)) *
      ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    have hprod := lintegral_prod (μ := D.surf.restrict D.G) (ν := (volume : Measure ℝ))
      (fun p ↦ A p ^ (2 : ℝ)) (hAm.pow_const 2).aemeasurable
    rw [hprod]
    have h1 : ∫⁻ y in D.G, (∫⁻ s : ℝ, A (y, s) ^ (2 : ℝ)) ∂D.surf =
        ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * ff y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
      refine setLIntegral_congr_fun D.measurable_G fun y _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 (W.len y)
      · have hpS : (y, s) ∈ S := hs
        simp only [hs, indicator_of_mem, A, hpS, J, ← ENNReal.rpow_mul]
        norm_num
      · have hpS : (y, s) ∉ S := hs
        simp [hs, hpS, A]
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' D.measurable_G fun y hy ↦ ?_
    have hdfy : Measurable (df y) := hdfm.comp (measurable_const.prodMk measurable_id)
    have hh := single_normal_hardy W hk hrho hy (ff y) (df y) hdfy (hff0 y hy) (hffc y hy) (hffd y hy)
    have h_id : ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * ff y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) =
        ENNReal.ofReal (1 / (2 * k)) * (ENNReal.ofReal (2 * k) * ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * ff y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
    rw [h_id]
    exact mul_le_mul_right hh _
  have hB2 : ∫⁻ p, B p ^ (2 : ℝ) ∂mu ≤ ENNReal.ofReal (1 / (2 * k)) *
      ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    have hprod := lintegral_prod (μ := D.surf.restrict D.G) (ν := (volume : Measure ℝ))
      (fun p ↦ B p ^ (2 : ℝ)) (hBm.pow_const 2).aemeasurable
    rw [hprod]
    have h1 : ∫⁻ y in D.G, (∫⁻ s : ℝ, B (y, s) ^ (2 : ℝ)) ∂D.surf =
        ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * vv y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
      refine setLIntegral_congr_fun D.measurable_G fun y _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioo 0 (W.len y)
      · have hpS : (y, s) ∈ S := hs
        simp only [hs, indicator_of_mem, B, hpS, J, ← ENNReal.rpow_mul]
        norm_num
      · have hpS : (y, s) ∉ S := hs
        simp [hs, hpS, B]
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' D.measurable_G fun y hy ↦ ?_
    have hdvy : Measurable (dv y) := hdvm.comp (measurable_const.prodMk measurable_id)
    have hh := single_normal_hardy W hk hrho hy (vv y) (dv y) hdvy (hvv0 y hy) (hvvc y hy) (hvvd y hy)
    have h_id : ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * vv y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s)) =
        ENNReal.ofReal (1 / (2 * k)) * (ENNReal.ofReal (2 * k) * ∫⁻ s in Ioo 0 (W.len y),
          ENNReal.ofReal (prof k rho s * vv y s ^ 2) * ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
    rw [h_id]
    exact mul_le_mul_right hh _
  rw [hLHS]
  calc ∫⁻ p, A p * B p ∂mu
      ≤ (∫⁻ p, A p ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) * (∫⁻ p, B p ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) := hCS
    _ ≤ (ENNReal.ofReal (1 / (2 * k)) *
          ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 / (2 * k)) *
          ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) := by
        exact mul_le_mul' (ENNReal.rpow_le_rpow hA2 (by positivity))
          (ENNReal.rpow_le_rpow hB2 (by positivity))
    _ = ENNReal.ofReal (1 / (2 * k)) *
        (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
        (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        have hc : ENNReal.ofReal (1 / (2 * k)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (1 / (2 * k)) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (1 / (2 * k)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
          norm_num
        have hmul_arrange : ∀ c x y : ℝ≥0∞, (c * x) * (c * y) = (c * c) * x * y := fun c x y ↦ by
          rw [mul_assoc, ← mul_assoc x c y, mul_comm x c, mul_assoc c x y, ← mul_assoc, ← mul_assoc]
        rw [hmul_arrange, hc]

variable {alpha : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {delta : E3 → ℝ}

private lemma measurable_gradient (f : E3 → ℝ) : Measurable (gradient f) := by
  unfold gradient
  exact (LinearIsometryEquiv.continuous _).measurable.comp (measurable_fderiv ℝ f)

private lemma measurable_inner_e3 {α : Type*} [MeasurableSpace α] {f g : α → E3}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ ⟪f a, g a⟫ :=
  continuous_inner.measurable.comp (hf.prodMk hg)

private lemma measurable_clm_apply_e3 {α : Type*} [MeasurableSpace α] {L : α → E3 →L[ℝ] E3} {v : α → E3}
    (hL : Measurable L) (hv : Measurable v) : Measurable fun a ↦ L a (v a) := by
  have hsum : (fun a ↦ L a (v a)) = fun a ↦ ∑ i : Fin 3, (v a i) • L a (EuclideanSpace.single i 1) := by
    ext a j
    have hv_eq : v a = ∑ i : Fin 3, (v a i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    simp [map_smul]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hvi : Measurable fun a ↦ v a i := (EuclideanSpace.proj i).continuous.measurable.comp hv
  have hLi : Measurable fun a ↦ L a (EuclideanSpace.single i 1) :=
    (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single i 1)).continuous.measurable.comp hL
  exact hvi.smul hLi

private lemma measurable_strainSq (v : E3 → E3) : Measurable (strainSq v) := by
  unfold strainSq strain
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have h1 : Measurable fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1) i :=
    (EuclideanSpace.proj i).continuous.measurable.comp (measurable_fderiv_apply_const ℝ v _)
  have h2 : Measurable fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) j :=
    (EuclideanSpace.proj j).continuous.measurable.comp (measurable_fderiv_apply_const ℝ v _)
  exact ((h1.add h2).div_const 2).pow_const 2

private lemma hasDerivAt_Gam (k rho s : ℝ) (hrho : 0 ≤ rho) (hs : 0 < s) :
    HasDerivAt (Gam k rho) (prof k rho s) s := by
  unfold Gam
  have hcont : ContinuousOn (prof k rho) (Ici 0) := prof_continuousOn k rho hrho
  have hcont_at : ContinuousAt (prof k rho) s :=
    hcont.continuousAt (Ici_mem_nhds hs)
  have hint : IntervalIntegrable (prof k rho) volume 0 s :=
    (hcont.mono (by rw [uIcc_of_le hs.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hprofm : Measurable (prof k rho) := by unfold prof xi; fun_prop
  have hmeas : StronglyMeasurableAtFilter (prof k rho) (𝓝 s) volume :=
    hprofm.stronglyMeasurable.stronglyMeasurableAtFilter
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-- Steps 6 and 8, for any function that is 1 on `G` and smooth in the fluid. -/
theorem Faces.flow_term_of_eq_one (W : Faces D rho h) (hHF : IsFlow D u) {temp : E3 → ℝ}
    (hsm : ContDiffOn ℝ 2 temp D.Om) (hct : ContinuousOn temp (D.Om ∪ D.heatedPlace))
    (hone : ∀ y ∈ D.G, temp (D.pos y) = 1) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in W.near, ENNReal.ofReal
        |(temp x - trial k rho h delta x) * ⟪u t x, gradient (trial k rho h delta) x⟫|
      ≤ ENNReal.ofReal (1 / (2 * k * Gam k rho h)) *
        (∫⁻ x in W.near, ENNReal.ofReal (‖gradient temp x - gradient (trial k rho h delta) x‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ x in W.near, ENNReal.ofReal (2 / 3 * strainSq (u t) x)) ^ (1 / 2 : ℝ) := by
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  obtain ⟨Cdel, hlip_del⟩ := hdelta
  have htr_cont : Continuous (trial k rho h delta) :=
    ((trial_isWeight hk hrho hh ⟨Cdel, hlip_del⟩).1.choose_spec).continuous
  have htr_m : Measurable (trial k rho h delta) := htr_cont.measurable
  have hgtr_m : Measurable (gradient (trial k rho h delta)) := measurable_gradient _
  have hgT_m : Measurable (gradient temp) := measurable_gradient _
  have hst_m : Measurable (strainSq (u t)) := measurable_strainSq _
  classical
  let Tm : E3 → ℝ := D.Om.piecewise temp 0
  let um : E3 → E3 := D.Om.piecewise (u t) 0
  have hTm : Measurable Tm :=
    ContinuousOn.measurable_piecewise ((hct).mono subset_union_left)
      continuous_zero.continuousOn D.isOpen_Om.measurableSet
  have hum : Measurable um :=
    ContinuousOn.measurable_piecewise ((hHF.flow_cont t ht).mono subset_union_left)
      continuous_zero.continuousOn D.isOpen_Om.measurableSet
  let Flhs : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    |(Tm x - trial k rho h delta x) * ⟪um x, gradient (trial k rho h delta) x⟫|
  have hFlhs_m : Measurable Flhs :=
    (continuous_abs.measurable.comp ((hTm.sub htr_m).mul (measurable_inner_e3 hum hgtr_m))).ennreal_ofReal
  have hFlhs_eq : ∫⁻ x in W.near, ENNReal.ofReal
        |(temp x - trial k rho h delta x) * ⟪u t x, gradient (trial k rho h delta) x⟫| =
      ∫⁻ x in W.near, Flhs x := by
    refine setLIntegral_congr_fun W.measurable_near fun x hx ↦ ?_
    have hxOm : x ∈ D.Om := W.near_subset hx
    have h1 : Tm x = temp x := Set.piecewise_eq_of_mem _ _ _ hxOm
    have h2 : um x = u t x := Set.piecewise_eq_of_mem _ _ _ hxOm
    dsimp only [Flhs]
    rw [h1, h2]
  let Frhs1 : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖gradient temp x - gradient (trial k rho h delta) x‖ ^ 2)
  have hFrhs1_m : Measurable Frhs1 := ((hgT_m.sub hgtr_m).norm.pow_const 2).ennreal_ofReal
  let Frhs2 : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 / 3 * strainSq (u t) x)
  have hFrhs2_m : Measurable Frhs2 := (measurable_const.mul hst_m).ennreal_ofReal
  let S : Set (D.Bd × ℝ) := {p | 0 < p.2 ∧ p.2 < W.len p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (W.measurable_len.comp measurable_fst))
  let pt : D.Bd → ℝ → E3 := fun y s ↦ D.pos y - s • D.normal y
  have hpt_m : Measurable (Function.uncurry pt) :=
    (D.measurable_pos.comp measurable_fst).sub
      (measurable_snd.smul (D.measurable_normal.comp measurable_fst))
  have hprofm : Measurable (prof k rho) := by unfold prof xi; fun_prop
  let ff : D.Bd → ℝ → ℝ := fun y s ↦ if s ∈ Ioo 0 (W.len y) then Tm (pt y s) - trial k rho h delta (pt y s) else 0
  let df : D.Bd → ℝ → ℝ := fun y s ↦
    if s ∈ Ioo 0 (W.len y) then ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h else 0
  let vv : D.Bd → ℝ → ℝ := fun y s ↦ if s ∈ Ioo 0 (W.len y) then ⟪um (pt y s), -D.normal y⟫ else 0
  let dv : D.Bd → ℝ → ℝ := fun y s ↦
    if s ∈ Ioo 0 (W.len y) then ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ else 0
  have hffm : Measurable (Function.uncurry ff) := by
    have heq : Function.uncurry ff = S.indicator fun p ↦ Tm (pt p.1 p.2) - trial k rho h delta (pt p.1 p.2) := by
      ext ⟨y, s⟩; simp [ff, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    exact ((hTm.comp hpt_m).sub (htr_m.comp hpt_m)).indicator hSm
  have hdfm : Measurable (Function.uncurry df) := by
    have heq : Function.uncurry df = S.indicator fun p ↦
        ⟪gradient temp (pt p.1 p.2), -D.normal p.1⟫ + prof k rho p.2 / Gam k rho h := by
      ext ⟨y, s⟩; simp [df, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    refine Measurable.indicator ?_ hSm
    exact (measurable_inner_e3 (hgT_m.comp hpt_m) (D.measurable_normal.comp measurable_fst).neg).add
      ((hprofm.comp measurable_snd).div_const _)
  have hvvm : Measurable (Function.uncurry vv) := by
    have heq : Function.uncurry vv = S.indicator fun p ↦ ⟪um (pt p.1 p.2), -D.normal p.1⟫ := by
      ext ⟨y, s⟩; simp [vv, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    exact (measurable_inner_e3 (hum.comp hpt_m) (D.measurable_normal.comp measurable_fst).neg).indicator hSm
  have hdvm : Measurable (Function.uncurry dv) := by
    have heq : Function.uncurry dv = S.indicator fun p ↦
        ⟪fderiv ℝ (u t) (pt p.1 p.2) (-D.normal p.1), -D.normal p.1⟫ := by
      ext ⟨y, s⟩; simp [dv, S, Set.indicator_apply, mem_Ioo]
    rw [heq]
    refine Measurable.indicator ?_ hSm
    have hclm : Measurable fun p : D.Bd × ℝ ↦ fderiv ℝ (u t) (pt p.1 p.2) (-D.normal p.1) :=
      measurable_clm_apply_e3 ((measurable_fderiv ℝ (u t)).comp hpt_m) (D.measurable_normal.comp measurable_fst).neg
    exact measurable_inner_e3 hclm (D.measurable_normal.comp measurable_fst).neg
  have hff0 : ∀ y ∈ D.G, ff y 0 = 0 := fun y _ ↦ by simp [ff]
  have hvv0 : ∀ y ∈ D.G, vv y 0 = 0 := fun y _ ↦ by simp [vv]
  have hffc : ∀ y ∈ D.G, ContinuousOn (ff y) (Ico 0 (W.len y)) := by
    intro y hy
    let g : ℝ → ℝ := fun s ↦ temp (pt y s) - trial k rho h delta (pt y s)
    have hpt_cont : Continuous (pt y) := continuous_const.sub (continuous_id.smul continuous_const)
    have hpt_mem : MapsTo (pt y) (Ico 0 (W.len y)) (D.Om ∪ D.heatedPlace) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · right; simp [pt, Device.heatedPlace]; exact mem_image_of_mem D.pos hy
      · left; exact W.near_subset (W.mem_near y hy s ⟨hpos, hs.2⟩)
    have hg_cont : ContinuousOn g (Ico 0 (W.len y)) :=
      ((hct).comp hpt_cont.continuousOn hpt_mem).sub (htr_cont.comp hpt_cont).continuousOn
    refine hg_cont.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · have hT0 : temp (D.pos y) = 1 := hone y hy
      have hdel0 : delta (D.pos y) = 0 := W.delta_wall ⟨Cdel, hlip_del⟩ hnear y hy
      have htr0 : trial k rho h delta (D.pos y) = 1 := by
        rw [trial_of_mem hk hrho hh (by rw [hdel0]) (by rw [hdel0]; exact hh.le), hdel0]
        simp [Gam]
      simp [ff, g, pt, hT0, htr0]
    · have hs' : s ∈ Ioo 0 (W.len y) := ⟨hpos, hs.2⟩
      have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs')
      have hTm_eq : Tm (pt y s) = temp (pt y s) := Set.piecewise_eq_of_mem _ _ _ hxOm
      dsimp only [ff, g]
      rw [if_pos hs', hTm_eq]
  have hvvc : ∀ y ∈ D.G, ContinuousOn (vv y) (Ico 0 (W.len y)) := by
    intro y hy
    let g : ℝ → ℝ := fun s ↦ ⟪u t (pt y s), -D.normal y⟫
    have hpt_cont : Continuous (pt y) := continuous_const.sub (continuous_id.smul continuous_const)
    have hpt_mem : MapsTo (pt y) (Ico 0 (W.len y)) (D.Om ∪ D.pos '' D.walls) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · right; simp [pt]; exact mem_image_of_mem D.pos (Or.inl (Or.inl hy))
      · left; exact W.near_subset (W.mem_near y hy s ⟨hpos, hs.2⟩)
    have hg_cont : ContinuousOn g (Ico 0 (W.len y)) :=
      ((hHF.flow_cont t ht).comp hpt_cont.continuousOn hpt_mem).inner continuousOn_const
    refine hg_cont.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · have hu0 : u t (D.pos y) = 0 := hHF.flow_wall t ht y (Or.inl (Or.inl hy))
      simp [vv, g, pt, hu0]
    · have hs' : s ∈ Ioo 0 (W.len y) := ⟨hpos, hs.2⟩
      have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs')
      have hum_eq : um (pt y s) = u t (pt y s) := Set.piecewise_eq_of_mem _ _ _ hxOm
      dsimp only [vv, g]
      rw [if_pos hs', hum_eq]
  have hffd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (ff y) (df y s) s := by
    intro y hy s hs
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs)
    have hT_diff : DifferentiableAt ℝ temp (pt y s) :=
      ((hsm).differentiableOn (by norm_num)).differentiableAt (D.isOpen_Om.mem_nhds hxOm)
    have hpt_der : HasDerivAt (pt y) (-D.normal y) s := by
      have h0 := (hasDerivAt_const s (D.pos y)).sub ((hasDerivAt_id s).smul_const (D.normal y))
      rw [zero_sub, one_smul] at h0
      exact h0
    have hT_der : HasDerivAt (fun r ↦ temp (pt y r)) ⟪gradient temp (pt y s), -D.normal y⟫ s := by
      have h1 := hT_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt s hpt_der
      rw [InnerProductSpace.toDual_apply_apply] at h1
      exact h1
    have hGam_der : HasDerivAt (fun r ↦ 1 - Gam k rho r / Gam k rho h) (-(prof k rho s / Gam k rho h)) s := by
      have h2 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_Gam k rho s hrho hs.1).div_const (Gam k rho h))
      rw [zero_sub] at h2
      exact h2
    have hg_der : HasDerivAt (fun r ↦ temp (pt y r) - (1 - Gam k rho r / Gam k rho h))
        (⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h) s := by
      have h3 := hT_der.sub hGam_der
      rw [sub_neg_eq_add] at h3
      exact h3
    have hdf_eq : df y s = ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h := by
      dsimp only [df]; rw [if_pos hs]
    rw [hdf_eq]
    refine hg_der.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have hrOm : pt y r ∈ D.Om := W.near_subset (W.mem_near y hy r hr)
    have hdel : delta (pt y r) = r := hnear y hy r hr
    have htr_eq : trial k rho h delta (pt y r) = 1 - Gam k rho r / Gam k rho h := by
      rw [trial_of_mem hk hrho hh (by rw [hdel]; exact hr.1.le)
        (by rw [hdel]; exact hr.2.le.trans (W.len_le y hy)), hdel]
    have hTm_eq : Tm (pt y r) = temp (pt y r) := Set.piecewise_eq_of_mem _ _ _ hrOm
    dsimp only [ff]
    rw [if_pos hr, hTm_eq, htr_eq]
  have hvvd : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), HasDerivAt (vv y) (dv y s) s := by
    intro y hy s hs
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hy s hs)
    have hu_diff : DifferentiableAt ℝ (u t) (pt y s) :=
      ((hHF.flow_smooth t ht).differentiableOn one_ne_zero).differentiableAt (D.isOpen_Om.mem_nhds hxOm)
    have hpt_der : HasDerivAt (pt y) (-D.normal y) s := by
      have h0 := (hasDerivAt_const s (D.pos y)).sub ((hasDerivAt_id s).smul_const (D.normal y))
      rw [zero_sub, one_smul] at h0
      exact h0
    have hu_der : HasDerivAt (fun r ↦ u t (pt y r)) (fderiv ℝ (u t) (pt y s) (-D.normal y)) s :=
      hu_diff.hasFDerivAt.comp_hasDerivAt s hpt_der
    have hg_der : HasDerivAt (fun r ↦ ⟪u t (pt y r), -D.normal y⟫)
        ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ s := by
      have h1 := hu_der.inner ℝ (hasDerivAt_const s (-D.normal y))
      rw [inner_zero_right, zero_add] at h1
      exact h1
    have hdv_eq : dv y s = ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ := by
      dsimp only [dv]; rw [if_pos hs]
    rw [hdv_eq]
    refine hg_der.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have hrOm : pt y r ∈ D.Om := W.near_subset (W.mem_near y hy r hr)
    have hum_eq : um (pt y r) = u t (pt y r) := Set.piecewise_eq_of_mem _ _ _ hrOm
    dsimp only [vv]
    rw [if_pos hr, hum_eq]
  have hest := W.normal_estimate (k := k) hk hrho ff df vv dv hffm hdfm hvvm hdvm
    hff0 hffc hffd hvv0 hvvc hvvd
  rw [hFlhs_eq, W.tube Flhs hFlhs_m, W.tube Frhs1 hFrhs1_m, W.tube Frhs2 hFrhs2_m]
  have hae := W.gradient_delta ⟨Cdel, hlip_del⟩ hnear hle
  have hL_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Flhs (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ENNReal.ofReal (1 / Gam k rho h) *
        ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae, ae_restrict_mem D.measurable_G] with y hy_ae hyG
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with s hs_grad hs
    have hdel : delta (pt y s) = s := hnear y hyG s hs
    have h0 : 0 < delta (pt y s) := by rw [hdel]; exact hs.1
    have hlt : delta (pt y s) < h := by rw [hdel]; exact hs.2.trans_le (W.len_le y hyG)
    have htr_gr := (trial_hasGradientAt (h := h) hk hrho hh h0 hlt hs_grad).gradient
    rw [hdel] at htr_gr
    have hpr_pos : 0 ≤ prof k rho s := (prof_pos k rho s hk hrho hs.1.le).le
    have hff_s : ff y s = Tm (pt y s) - trial k rho h delta (pt y s) := by dsimp only [ff]; rw [if_pos hs]
    have hvv_s : vv y s = ⟪um (pt y s), -D.normal y⟫ := by dsimp only [vv]; rw [if_pos hs]
    have h_eq : |(Tm (pt y s) - trial k rho h delta (pt y s)) *
        ⟪um (pt y s), gradient (trial k rho h delta) (pt y s)⟫| =
        (1 / Gam k rho h) * (prof k rho s * |ff y s| * |vv y s|) := by
      rw [← hff_s, htr_gr, inner_smul_right, ← hvv_s]
      have hdiv_nn : 0 ≤ prof k rho s / Gam k rho h := div_nonneg hpr_pos hS0.le
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hdiv_nn]
      ring
    dsimp only [Flhs, pt] at *
    rw [h_eq, ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hR1_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae, ae_restrict_mem D.measurable_G] with y hy_ae hyG
    refine lintegral_mono_ae ?_
    filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with s hs_grad hs
    have hdel : delta (pt y s) = s := hnear y hyG s hs
    have h0 : 0 < delta (pt y s) := by rw [hdel]; exact hs.1
    have hlt : delta (pt y s) < h := by rw [hdel]; exact hs.2.trans_le (W.len_le y hyG)
    have htr_gr := (trial_hasGradientAt (h := h) hk hrho hh h0 hlt hs_grad).gradient
    rw [hdel] at htr_gr
    have hdf_s : df y s = ⟪gradient temp (pt y s), -D.normal y⟫ + prof k rho s / Gam k rho h := by
      dsimp only [df]; rw [if_pos hs]
    have hnorm_n : ‖-D.normal y‖ = 1 := by rw [norm_neg, D.norm_normal]
    have hdf_inner : df y s = ⟪gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s), -D.normal y⟫ := by
      rw [inner_sub_left, htr_gr, inner_smul_left, real_inner_self_eq_norm_sq, hnorm_n]
      simp only [conj_trivial, one_pow, mul_one, hdf_s]
      ring
    have hdf_sq : df y s ^ 2 ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ ^ 2 := by
      have hcs : |df y s| ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ := by
        rw [hdf_inner]
        calc |⟪gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s), -D.normal y⟫|
            ≤ ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ * ‖-D.normal y‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖gradient temp (pt y s) - gradient (trial k rho h delta) (pt y s)‖ := by
              rw [hnorm_n, mul_one]
      rw [← sq_abs (df y s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdf_sq) _
  have hR2_le : ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
        ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := by
    refine setLIntegral_mono' D.measurable_G fun y hyG ↦ ?_
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hdv_s : dv y s = ⟪fderiv ℝ (u t) (pt y s) (-D.normal y), -D.normal y⟫ := by
      dsimp only [dv]; rw [if_pos hs]
    have hxOm : pt y s ∈ D.Om := W.near_subset (W.mem_near y hyG s hs)
    have hdiv0 : divergence (u t) (pt y s) = 0 := hHF.flow_div t ht (pt y s) hxOm
    have hnorm_n : ‖-D.normal y‖ = 1 := by rw [norm_neg, D.norm_normal]
    have hsq : dv y s ^ 2 ≤ 2 / 3 * strainSq (u t) (pt y s) := by
      rw [hdv_s]
      exact sq_deriv_le_strainSq (u t) (pt y s) (-D.normal y) hdiv0 hnorm_n
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hsq) _
  calc ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Flhs (D.pos y - s • D.normal y) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ENNReal.ofReal (1 / Gam k rho h) *
          ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (prof k rho s * |ff y s| * |vv y s|) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf := hL_le
    _ ≤ ENNReal.ofReal (1 / Gam k rho h) * (ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (df y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (dv y s ^ 2) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right hest _
    _ ≤ ENNReal.ofReal (1 / Gam k rho h) * (ENNReal.ofReal (1 / (2 * k)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_right (mul_le_mul' ?_ (ENNReal.rpow_le_rpow hR2_le (by positivity))) _
        exact mul_le_mul_right (ENNReal.rpow_le_rpow hR1_le (by positivity)) _
    _ = ENNReal.ofReal (1 / (2 * k * Gam k rho h)) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs1 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) *
          (∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), Frhs2 (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf) ^ (1 / 2 : ℝ) := by
        have hc : ENNReal.ofReal (1 / Gam k rho h) * ENNReal.ofReal (1 / (2 * k)) =
            ENNReal.ofReal (1 / (2 * k * Gam k rho h)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [← mul_assoc, ← mul_assoc, hc]

/-- Steps 6 and 8: the flow term near the faces. -/
theorem Faces.flow_term (W : Faces D rho h) (hF : IsHeatFlow D alpha u T) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in W.near, ENNReal.ofReal
        |(T t x - trial k rho h delta x) * ⟪u t x, gradient (trial k rho h delta) x⟫|
      ≤ ENNReal.ofReal (1 / (2 * k * Gam k rho h)) *
        (∫⁻ x in W.near, ENNReal.ofReal (‖gradient (T t) x - gradient (trial k rho h delta) x‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (∫⁻ x in W.near, ENNReal.ofReal (2 / 3 * strainSq (u t) x)) ^ (1 / 2 : ℝ) := by
  obtain ⟨In, hW⟩ := hF
  exact W.flow_term_of_eq_one hW.toIsFlow (hW.temp_smooth t ht) (hW.temp_cont t ht)
    (fun y hy ↦ by rw [hW.heated t ht y hy]; simp [unitTemp, hy]) hk hrho hh hdelta hnear hle ht

/-- Step 5: conduction near the faces. -/
theorem Faces.conduction_term (W : Faces D rho h) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hdelta : ∃ C, LipschitzWith C delta)
    (hnear : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s)
    (hle : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y)) :
    ∫⁻ x in W.near, ENNReal.ofReal (‖gradient (trial k rho h delta) x‖ ^ 2)
      ≤ ENNReal.ofReal (D.area / Gam k rho h ^ 2) *
        ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := by
  have hS0 : 0 < Gam k rho h := Gam_pos k rho h hk hrho hh
  have hgrad_m : Measurable (gradient (trial k rho h delta)) := measurable_gradient _
  let F : E3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖gradient (trial k rho h delta) x‖ ^ 2)
  have hFm : Measurable F := (hgrad_m.norm.pow_const 2).ennreal_ofReal
  rw [W.tube F hFm]
  have hae := W.gradient_delta hdelta hnear hle
  have hae' : ∀ᵐ y ∂D.surf.restrict D.G,
      ∫⁻ s in Ioo 0 (W.len y), F (D.pos y - s • D.normal y) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))
        ≤ ENNReal.ofReal (1 / Gam k rho h ^ 2) *
          ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := by
    filter_upwards [hae, ae_restrict_mem D.measurable_G] with y hy_ae hyG
    have h1 : ∫⁻ s in Ioo 0 (W.len y), F (D.pos y - s • D.normal y) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))
        ≤ ∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (1 / Gam k rho h ^ 2) *
          ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hy_ae, ae_restrict_mem measurableSet_Ioo] with s hs_grad hs
      have hdel : delta (D.pos y - s • D.normal y) = s := hnear y hyG s hs
      have h0 : 0 < delta (D.pos y - s • D.normal y) := by rw [hdel]; exact hs.1
      have hlt : delta (D.pos y - s • D.normal y) < h := by
        rw [hdel]; exact hs.2.trans_le (W.len_le y hyG)
      have htr := trial_hasGradientAt (h := h) hk hrho hh h0 hlt hs_grad
      have hgr_eq : gradient (trial k rho h delta) (D.pos y - s • D.normal y) =
          -(prof k rho s / Gam k rho h) • (-D.normal y) := by
        have hg := htr.gradient
        rwa [hdel] at hg
      have hnorm : ‖gradient (trial k rho h delta) (D.pos y - s • D.normal y)‖ ^ 2 =
          prof k rho s ^ 2 / Gam k rho h ^ 2 := by
        rw [hgr_eq, norm_smul, norm_neg, norm_neg, D.norm_normal y, mul_one,
          Real.norm_eq_abs, sq_abs, div_pow]
      have hvol : (1 - W.kap1 y * s) * (1 - W.kap2 y * s) ≤ (1 + rho * s) ^ 2 :=
        W.volume_le hrho hyG hs
      have hv_pos := W.volume_pos y hyG s hs
      dsimp [F]
      rw [hnorm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc prof k rho s ^ 2 / Gam k rho h ^ 2 * ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))
          ≤ prof k rho s ^ 2 / Gam k rho h ^ 2 * (1 + rho * s) ^ 2 :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = 1 / Gam k rho h ^ 2 * (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := by ring
    calc ∫⁻ s in Ioo 0 (W.len y), F (D.pos y - s • D.normal y) *
            ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))
        ≤ ∫⁻ s in Ioo 0 (W.len y), ENNReal.ofReal (1 / Gam k rho h ^ 2) *
            ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := h1
      _ ≤ ∫⁻ s in Ioo 0 h, ENNReal.ofReal (1 / Gam k rho h ^ 2) *
            ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) :=
          lintegral_mono_set (Ioo_subset_Ioo_right (W.len_le y hyG))
      _ = ENNReal.ofReal (1 / Gam k rho h ^ 2) *
            ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (W.len y), F (D.pos y - s • D.normal y) *
          ENNReal.ofReal ((1 - W.kap1 y * s) * (1 - W.kap2 y * s))) ∂D.surf
      ≤ ∫⁻ _ in D.G, (ENNReal.ofReal (1 / Gam k rho h ^ 2) *
          ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2)) ∂D.surf :=
        lintegral_mono_ae hae'
    _ = D.surf D.G * (ENNReal.ofReal (1 / Gam k rho h ^ 2) *
          ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2)) := by
        rw [setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal (D.area / Gam k rho h ^ 2) *
          ∫⁻ s in Ioo 0 h, ENNReal.ofReal (prof k rho s ^ 2 * (1 + rho * s) ^ 2) := by
        rw [← mul_assoc]
        congr 1
        have hfactor : D.surf D.G * ENNReal.ofReal (1 / Gam k rho h ^ 2) =
            ENNReal.ofReal (D.area * (1 / Gam k rho h ^ 2)) := by
          rw [ENNReal.ofReal_mul (by unfold Device.area; exact ENNReal.toReal_nonneg)]
          congr 1
          unfold Device.area
          exact (ENNReal.ofReal_toReal D.area_ne_top).symm
        rw [hfactor, mul_one_div]

end HeatLimit
