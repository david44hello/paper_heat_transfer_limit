-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Profile
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The inequality on one normal (Lemma 3.1) -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

private lemma one_le_line {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 1 ≤ 1 + rho * s := by
  have := mul_nonneg hrho hs
  linarith

private lemma line_pos {rho s : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) : 0 < 1 + rho * s :=
  lt_of_lt_of_le one_pos (one_le_line hrho hs)

private lemma prof_nonneg (k rho s : ℝ) (hk : 0 < k) : 0 ≤ prof k rho s := by
  unfold prof
  positivity

private lemma left_nonneg (k rho s y : ℝ) (hk : 0 < k) :
    0 ≤ 2 * k * prof k rho s * y ^ 2 * (1 + rho * s) ^ 2 :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (prof_nonneg k rho s hk)) (sq_nonneg _))
    (sq_nonneg _)

private lemma right_nonneg (rho s y : ℝ) : 0 ≤ y ^ 2 * (1 + rho * s) ^ 2 :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma xi_hasDerivAt (rho s : ℝ) (hp : 1 + rho * s ≠ 0) :
    HasDerivAt (fun x : ℝ => xi rho x) (1 / (1 + rho * s) ^ 2) s := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + rho * x) rho s :=
    (((hasDerivAt_id' s).const_mul rho).const_add 1).congr_deriv (mul_one rho)
  have h2 : HasDerivAt (fun x : ℝ => x / (1 + rho * x))
      ((1 * (1 + rho * s) - s * rho) / (1 + rho * s) ^ 2) s :=
    (hasDerivAt_id' s).fun_div h1 hp
  have h3 : 1 * (1 + rho * s) - s * rho = 1 := by ring
  rw [h3] at h2
  exact h2

private lemma alg1 (k S C p : ℝ) :
    (0 * (S * C) - k * (C * (k * (1 / p ^ 2)) * C + S * (S * (k * (1 / p ^ 2))))) / (S * C) ^ 2
      = -(k ^ 2 * (C ^ 2 + S ^ 2) / (p ^ 2 * (S * C) ^ 2)) := by
  ring

private lemma alg2 (k S C p f d : ℝ) (hS : S ≠ 0) (hC : C ≠ 0) (hp : p ≠ 0)
    (h : C ^ 2 = S ^ 2 + 1) :
    2 * k * (k / C ^ 2 / p ^ 4) * f ^ 2 * p ^ 2
      + ((d * f + f * d) * (k / (S * C))
        + f * f * (-(k ^ 2 * (C ^ 2 + S ^ 2) / (p ^ 2 * (S * C) ^ 2)))) ≤ d ^ 2 * p ^ 2 := by
  have key : d ^ 2 * p ^ 2 - (2 * k * (k / C ^ 2 / p ^ 4) * f ^ 2 * p ^ 2
      + ((d * f + f * d) * (k / (S * C))
        + f * f * (-(k ^ 2 * (C ^ 2 + S ^ 2) / (p ^ 2 * (S * C) ^ 2)))))
      = (d * p - f * k / (S * C * p)) ^ 2
        + f ^ 2 * k ^ 2 / (p ^ 2 * S ^ 2 * C ^ 2) * (C ^ 2 - S ^ 2 - 1) := by
    field_simp <;> ring
  have h0 : C ^ 2 - S ^ 2 - 1 = 0 := by linarith
  rw [h0, mul_zero, add_zero] at key
  refine sub_nonneg.mp ?_
  rw [key]
  exact sq_nonneg _

private lemma kxi_pos (k rho s : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hs : 0 < s) :
    0 < k * xi rho s := mul_pos hk (div_pos hs (line_pos hrho hs.le))

private lemma sinh_mul_cosh_ge (x : ℝ) (hx : 0 < x) : x ≤ sinh x * cosh x := by
  have hS : x ≤ sinh x := Real.self_le_sinh_iff.2 hx.le
  exact hS.trans (le_mul_of_one_le_right (hx.le.trans hS) (Real.one_le_cosh x))

private lemma SC_pos (k rho s : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hs : 0 < s) :
    0 < sinh (k * xi rho s) * cosh (k * xi rho s) :=
  (kxi_pos k rho s hk hrho hs).trans_le (sinh_mul_cosh_ge _ (kxi_pos k rho s hk hrho hs))

private lemma HH_deriv (k rho s : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => k / (sinh (k * xi rho x) * cosh (k * xi rho x)))
      (-(k ^ 2 * (cosh (k * xi rho s) ^ 2 + sinh (k * xi rho s) ^ 2)
        / ((1 + rho * s) ^ 2 * (sinh (k * xi rho s) * cosh (k * xi rho s)) ^ 2))) s := by
  have h1 : HasDerivAt (fun x : ℝ => k * xi rho x) (k * (1 / (1 + rho * s) ^ 2)) s :=
    (xi_hasDerivAt rho s (line_pos hrho hs.le).ne').const_mul k
  have hSC := h1.sinh.fun_mul h1.cosh
  have h := (hasDerivAt_const s k).fun_div hSC (SC_pos k rho s hk hrho hs).ne'
  exact h.congr_deriv (alg1 k _ _ _)

private lemma HH_bd (k rho s : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (hs : 0 < s) :
    0 ≤ k / (sinh (k * xi rho s) * cosh (k * xi rho s)) ∧
    k / (sinh (k * xi rho s) * cosh (k * xi rho s)) * s ≤ 1 + rho * s := by
  have hp := line_pos hrho hs.le
  have hp0 : 1 + rho * s ≠ 0 := hp.ne'
  have hpos := SC_pos k rho s hk hrho hs
  refine ⟨div_nonneg hk.le hpos.le, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have e : k * s = (1 + rho * s) * (k * xi rho s) := by
    unfold xi
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (sinh_mul_cosh_ge _ (kxi_pos k rho s hk hrho hs)) hp.le

private lemma HH_ac (k rho e aa : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (he : 0 < e) (hea : e ≤ aa) :
    AbsolutelyContinuousOnInterval
      (fun x : ℝ => k / (sinh (k * xi rho x) * cosh (k * xi rho x))) e aa := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hea]
  have hp : ContDiffOn ℝ 1 (fun s : ℝ => 1 + rho * s) (Icc e aa) := by fun_prop
  have hi : ContDiffOn ℝ 1 (fun s : ℝ => s) (Icc e aa) := by fun_prop
  have hxi : ContDiffOn ℝ 1 (fun s : ℝ => s / (1 + rho * s)) (Icc e aa) :=
    hi.fun_div hp (fun s hs => (line_pos hrho (he.le.trans hs.1)).ne')
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => k) (Icc e aa) := contDiffOn_const
  have h1 : ContDiffOn ℝ 1 (fun s : ℝ => k * xi rho s) (Icc e aa) := hc.mul hxi
  have hSC : ContDiffOn ℝ 1
      (fun s : ℝ => sinh (k * xi rho s) * cosh (k * xi rho s)) (Icc e aa) :=
    (Real.contDiff_sinh.comp_contDiffOn h1).mul (Real.contDiff_cosh.comp_contDiffOn h1)
  exact hc.fun_div hSC (fun s hs => (SC_pos k rho s hk hrho (he.trans_le hs.1)).ne')

private lemma prof_contOn (k rho : ℝ) (hrho : 0 ≤ rho) :
    ContinuousOn (fun s : ℝ => prof k rho s) (Ici 0) := by
  have hp : ContinuousOn (fun s : ℝ => 1 + rho * s) (Ici 0) := by fun_prop
  have hp0 : ∀ s ∈ Ici (0 : ℝ), 1 + rho * s ≠ 0 := fun s hs =>
    (line_pos hrho (mem_Ici.1 hs)).ne'
  have hxi : ContinuousOn (fun s : ℝ => s / (1 + rho * s)) (Ici 0) :=
    (continuousOn_id' _).div₀ hp hp0
  have h1 : ContinuousOn (fun s : ℝ => k * xi rho s) (Ici 0) := continuousOn_const.mul hxi
  have hc : ContinuousOn (fun s : ℝ => cosh (k * xi rho s) ^ 2) (Ici 0) :=
    (Real.continuous_cosh.comp_continuousOn h1).pow 2
  have hp4 : ContinuousOn (fun s : ℝ => (1 + rho * s) ^ 4) (Ici 0) := hp.pow 4
  have hk : ContinuousOn (fun _ : ℝ => k) (Ici 0) := continuousOn_const
  have h2 : ContinuousOn (fun s : ℝ => k / cosh (k * xi rho s) ^ 2) (Ici 0) :=
    hk.div₀ hc (fun s _ => pow_ne_zero 2 (Real.cosh_pos _).ne')
  exact h2.div₀ hp4 (fun s hs => pow_ne_zero 4 (hp0 s hs))

/-- Cauchy-Schwarz at the left end. -/
private lemma cs_end (rho e : ℝ) (hrho : 0 ≤ rho) (he : 0 < e) (df B : ℝ → ℝ)
    (hBeq : ∀ s, B s = df s ^ 2 * (1 + rho * s) ^ 2)
    (hd : IntervalIntegrable df volume 0 e) (hB : IntervalIntegrable B volume 0 e) :
    ∃ c : ℝ, ∫ r in 0..e, df r = c * e ∧ c ^ 2 * e ≤ ∫ r in 0..e, B r := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∫ r in 0..e, df r = c * e :=
    ⟨(∫ r in 0..e, df r) / e, (div_mul_cancel₀ _ he.ne').symm⟩
  refine ⟨c, hc, ?_⟩
  have h1 : IntervalIntegrable (fun x => 2 * c * df x) volume 0 e := hd.const_mul (2 * c)
  have h2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 e := intervalIntegrable_const
  have h12 : IntervalIntegrable (fun x => 2 * c * df x - c ^ 2) volume 0 e := h1.sub h2
  have h3 : ∫ x in 0..e, (2 * c * df x - c ^ 2) ≤ ∫ x in 0..e, B x := by
    refine intervalIntegral.integral_mono_on he.le h12 hB (fun x hx => ?_)
    rw [hBeq]
    have hp2 : 1 ≤ (1 + rho * x) ^ 2 := one_le_pow₀ (one_le_line hrho hx.1)
    have h4 : df x ^ 2 * 1 ≤ df x ^ 2 * (1 + rho * x) ^ 2 :=
      mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
    nlinarith [sq_nonneg (df x - c)]
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, hc,
    intervalIntegral.integral_const, smul_eq_mul] at h3
  have h5 : 2 * c * (c * e) - (e - 0) * c ^ 2 = c ^ 2 * e := by ring
  linarith

private lemma hardy_cut (k rho : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (aa e : ℝ) (he : 0 < e)
    (hea : e < aa) (df G A B : ℝ → ℝ)
    (hG : ∀ x, G x = ∫ r in 0..x, df r)
    (hAeq : ∀ s, A s = 2 * k * prof k rho s * G s ^ 2 * (1 + rho * s) ^ 2)
    (hBeq : ∀ s, B s = df s ^ 2 * (1 + rho * s) ^ 2)
    (hint : IntervalIntegrable df volume 0 aa)
    (hGac : AbsolutelyContinuousOnInterval G 0 aa)
    (hGd : ∀ᵐ x, x ∈ Icc 0 aa → HasDerivAt G (df x) x)
    (hA : IntervalIntegrable A volume 0 aa) (hB : IntervalIntegrable B volume 0 aa) :
    (∫ s in 0..aa, A s) - (∫ s in 0..aa, B s)
      ≤ (∫ s in 0..e, A s) + (1 + rho * aa) * ∫ s in 0..e, B s := by
  have haa : 0 < aa := he.trans hea
  have hmem : e ∈ uIcc 0 aa := by
    rw [uIcc_of_le haa.le]
    exact ⟨he.le, hea.le⟩
  have hsub1 : uIcc 0 e ⊆ uIcc 0 aa := uIcc_subset_uIcc left_mem_uIcc hmem
  have hsub2 : uIcc e aa ⊆ uIcc 0 aa := uIcc_subset_uIcc hmem right_mem_uIcc
  have hA2 := hA.mono_set hsub2
  have hB1 := hB.mono_set hsub1
  have hB2 := hB.mono_set hsub2
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun x : ℝ =>
      k / (sinh (k * xi rho x) * cosh (k * xi rho x)) := ⟨_, rfl⟩
  have hHx : ∀ x, H x = k / (sinh (k * xi rho x) * cosh (k * xi rho x)) :=
    fun x => by rw [hH]
  have hHac : AbsolutelyContinuousOnInterval H e aa := by
    rw [hH]
    exact HH_ac k rho e aa hk hrho he hea.le
  have hGe := hGac.mono hsub2
  have hg : AbsolutelyContinuousOnInterval (fun x => G x * G x * H x) e aa :=
    (hGe.fun_mul hGe).fun_mul hHac
  have hgi := hg.intervalIntegrable_deriv
  have hgint : ∫ x in e..aa, deriv (fun x => G x * G x * H x) x
      = G aa * G aa * H aa - G e * G e * H e := hg.integral_deriv_eq_sub
  have hae : ∀ᵐ x ∂(volume.restrict (Icc e aa)),
      A x + deriv (fun x => G x * G x * H x) x ≤ B x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hGd] with x hx hxm
    have hx0 : 0 < x := he.trans_le hxm.1
    have hd : HasDerivAt G (df x) x := hx ⟨hx0.le, hxm.2⟩
    have hdH := HH_deriv k rho x hk hrho hx0
    rw [← hH] at hdH
    have hdg := (hd.fun_mul hd).fun_mul hdH
    have hkx := kxi_pos k rho x hk hrho hx0
    have hS : sinh (k * xi rho x) ≠ 0 := (hkx.trans_le (Real.self_le_sinh_iff.2 hkx.le)).ne'
    have hfin := alg2 k (sinh (k * xi rho x)) (cosh (k * xi rho x)) (1 + rho * x)
      (G x) (df x) hS (Real.cosh_pos _).ne' (line_pos hrho hx0.le).ne' (Real.cosh_sq _)
    rw [hdg.deriv, hAeq, hBeq, hHx]
    unfold prof
    exact hfin
  have hmono : ∫ x in e..aa, (A x + deriv (fun x => G x * G x * H x) x) ≤ ∫ x in e..aa, B x :=
    intervalIntegral.integral_mono_ae_restrict hea.le (hA2.add hgi) hB2 hae
  rw [intervalIntegral.integral_add hA2 hgi, hgint] at hmono
  have sA := intervalIntegral.integral_add_adjacent_intervals (hA.mono_set hsub1) hA2
  have sB := intervalIntegral.integral_add_adjacent_intervals hB1 hB2
  have hIB0 : 0 ≤ ∫ s in 0..e, B s :=
    intervalIntegral.integral_nonneg he.le (fun x _ => by
      rw [hBeq]
      exact right_nonneg rho x (df x))
  have htop : 0 ≤ G aa * G aa * H aa := by
    rw [hHx]
    exact mul_nonneg (mul_self_nonneg _) (HH_bd k rho aa hk hrho haa).1
  have hend : G e * G e * H e ≤ (1 + rho * aa) * ∫ s in 0..e, B s := by
    obtain ⟨c, hc, hcI⟩ := cs_end rho e hrho he df B hBeq (hint.mono_set hsub1) hB1
    have hGc : G e = c * e := (hG e).trans hc
    have hHe : H e * e ≤ 1 + rho * aa := by
      rw [hHx]
      have h1 := (HH_bd k rho e hk hrho he).2
      have h2 := mul_le_mul_of_nonneg_left hea.le hrho
      linarith
    calc G e * G e * H e = c ^ 2 * e * (H e * e) := by
          rw [hGc]
          ring
      _ ≤ c ^ 2 * e * (1 + rho * aa) :=
          mul_le_mul_of_nonneg_left hHe (mul_nonneg (sq_nonneg _) he.le)
      _ ≤ (∫ s in 0..e, B s) * (1 + rho * aa) :=
          mul_le_mul_of_nonneg_right hcI (line_pos hrho haa.le).le
      _ = (1 + rho * aa) * ∫ s in 0..e, B s := mul_comm _ _
  linarith

private lemma hardy_core (k rho : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (aa : ℝ) (haa : 0 < aa)
    (df G A B : ℝ → ℝ)
    (hG : ∀ x, G x = ∫ r in 0..x, df r)
    (hAeq : ∀ s, A s = 2 * k * prof k rho s * G s ^ 2 * (1 + rho * s) ^ 2)
    (hBeq : ∀ s, B s = df s ^ 2 * (1 + rho * s) ^ 2)
    (hint : IntervalIntegrable df volume 0 aa) (hB : IntervalIntegrable B volume 0 aa) :
    IntervalIntegrable A volume 0 aa ∧ ∫ s in 0..aa, A s ≤ ∫ s in 0..aa, B s := by
  have hu : uIcc 0 aa = Icc 0 aa := uIcc_of_le haa.le
  have hGfun : G = fun x => ∫ r in 0..x, df r := funext hG
  have hGac : AbsolutelyContinuousOnInterval G 0 aa := by
    rw [hGfun]
    exact hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hGc : ContinuousOn G (Icc 0 aa) := by
    rw [← hu]
    exact hGac.continuousOn
  have hGd : ∀ᵐ x, x ∈ Icc 0 aa → HasDerivAt G (df x) x := by
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxm
    rw [hGfun]
    exact hx (by rw [hu]; exact hxm) 0 left_mem_uIcc
  have hAc : ContinuousOn A (Icc 0 aa) := by
    have h0 : ContinuousOn (fun _ : ℝ => 2 * k) (Icc 0 aa) := continuousOn_const
    have h1 : ContinuousOn (fun s : ℝ => prof k rho s) (Icc 0 aa) :=
      (prof_contOn k rho hrho).mono (fun s hs => mem_Ici.2 hs.1)
    have h2 : ContinuousOn (fun s : ℝ => (1 + rho * s) ^ 2) (Icc 0 aa) := by fun_prop
    have h3 : ContinuousOn (fun s : ℝ => G s ^ 2) (Icc 0 aa) := hGc.pow 2
    have h4 : ContinuousOn
        (fun s : ℝ => 2 * k * prof k rho s * G s ^ 2 * (1 + rho * s) ^ 2) (Icc 0 aa) :=
      ((h0.mul h1).mul h3).mul h2
    exact h4.congr (fun s _ => hAeq s)
  have hA : IntervalIntegrable A volume 0 aa := hAc.intervalIntegrable_of_Icc haa.le
  refine ⟨hA, ?_⟩
  have hPhi : ContinuousOn (fun e => (∫ x in 0..e, A x)
      + (1 + rho * aa) * ∫ x in 0..e, B x) (uIcc 0 aa) :=
    (intervalIntegral.continuousOn_primitive_interval' hA left_mem_uIcc).add
      (continuousOn_const.mul
        (intervalIntegral.continuousOn_primitive_interval' hB left_mem_uIcc))
  have hs : Ioo 0 aa ⊆ uIcc 0 aa := by
    rw [hu]
    exact Ioo_subset_Icc_self
  have ht := (hPhi 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_mono 0 hs)
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at ht
  haveI : NeBot (𝓝[Ioo 0 aa] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot haa
  have h5 : (∫ s in 0..aa, A s) - (∫ s in 0..aa, B s) ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact hardy_cut k rho hk hrho aa e he.1 he.2 df G A B hG hAeq hBeq hint hGac hGd hA hB
  linarith

private lemma lint_le (aa : ℝ) (f g : ℝ → ℝ) (hf : Integrable f (volume.restrict (Ioc 0 aa)))
    (hg : Integrable g (volume.restrict (Ioc 0 aa))) (hf0 : ∀ s, 0 ≤ f s) (hg0 : ∀ s, 0 ≤ g s)
    (h : ∫ s in Ioc 0 aa, f s ≤ ∫ s in Ioc 0 aa, g s) :
    ∫⁻ s in Ioc 0 aa, ENNReal.ofReal (f s) ≤ ∫⁻ s in Ioc 0 aa, ENNReal.ofReal (g s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
  exact ENNReal.ofReal_le_ofReal h

/-- The inequality on an initial interval, without the monotone weight. -/
theorem hardy_interval (k rho : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (aa : ℝ) (haa : 0 < aa) (ff df : ℝ → ℝ)
    (hint : IntervalIntegrable df volume 0 aa) (hff : ∀ s ∈ Icc 0 aa, ff s = ∫ r in (0 : ℝ)..s, df r) :
    ∫⁻ s in Ioo 0 aa, ENNReal.ofReal (2 * k * prof k rho s * ff s ^ 2 * (1 + rho * s) ^ 2)
      ≤ ∫⁻ s in Ioo 0 aa, ENNReal.ofReal (df s ^ 2 * (1 + rho * s) ^ 2) := by
  have hE : (Ioo 0 aa : Set ℝ) =ᵐ[volume] Ioc 0 aa := Ioo_ae_eq_Ioc
  have hcongr : ∫⁻ s in Ioc 0 aa,
        ENNReal.ofReal (2 * k * prof k rho s * ff s ^ 2 * (1 + rho * s) ^ 2)
      = ∫⁻ s in Ioc 0 aa, ENNReal.ofReal
        (2 * k * prof k rho s * (∫ r in 0..s, df r) ^ 2 * (1 + rho * s) ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioc (fun s hs => by
      simp only [hff s (Ioc_subset_Icc_self hs)])
  rw [Measure.restrict_congr_set hE, hcongr]
  by_cases hB : IntervalIntegrable (fun s => df s ^ 2 * (1 + rho * s) ^ 2) volume 0 aa
  · obtain ⟨hA, hle⟩ := hardy_core k rho hk hrho aa haa df (fun x => ∫ r in 0..x, df r)
      (fun s => 2 * k * prof k rho s * (∫ r in 0..s, df r) ^ 2 * (1 + rho * s) ^ 2)
      (fun s => df s ^ 2 * (1 + rho * s) ^ 2)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hint hB
    rw [intervalIntegral.integral_of_le haa.le, intervalIntegral.integral_of_le haa.le] at hle
    exact lint_le aa _ _ hA.1 hB.1 (fun s => left_nonneg k rho s _ hk)
      (fun s => right_nonneg rho s (df s)) hle
  · have hq : Continuous (fun s : ℝ => (1 + rho * s) ^ 2) := by fun_prop
    have hm : AEStronglyMeasurable (fun s => df s ^ 2 * (1 + rho * s) ^ 2)
        (volume.restrict (Ioc 0 aa)) :=
      (hint.aestronglyMeasurable.pow 2).mul hq.aestronglyMeasurable
    have htop : ∫⁻ s in Ioc 0 aa, ENNReal.ofReal (df s ^ 2 * (1 + rho * s) ^ 2) = ⊤ := by
      by_contra hne
      exact hB ((intervalIntegrable_iff_integrableOn_Ioc_of_le haa.le).2
        ((lintegral_ofReal_ne_top_iff_integrable hm
          (ae_of_all _ (fun s => right_nonneg rho s (df s)))).1 hne))
    rw [htop]
    exact le_top

private lemma initial_ae (I : Set ℝ) (hpos : ∀ x ∈ I, 0 < x)
    (hini : ∀ x ∈ I, ∀ y, 0 < y → y ≤ x → y ∈ I) :
    I =ᵐ[volume] ⋃ q : {q : ℚ // (q : ℝ) ∈ I}, Ioo (0 : ℝ) ((q.1 : ℚ) : ℝ) := by
  rw [ae_eq_set]
  constructor
  · have key : ∀ x ∈ I, x ∉ (⋃ q : {q : ℚ // (q : ℝ) ∈ I}, Ioo (0 : ℝ) ((q.1 : ℚ) : ℝ)) →
        ∀ y ∈ I, ¬ x < y := by
      intro x hx hxU y hy hxy
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
      have hqI : (q : ℝ) ∈ I := hini y hy q ((hpos x hx).trans hq1) hq2.le
      exact hxU (mem_iUnion.2 ⟨⟨q, hqI⟩, ⟨hpos x hx, hq1⟩⟩)
    refine Set.Subsingleton.measure_zero ?_ _
    intro x hx y hy
    exact le_antisymm (not_lt.1 (key y hy.1 hy.2 x hx.1)) (not_lt.1 (key x hx.1 hx.2 y hy.1))
  · refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx.1
    exact (hx.2 (hini _ q.2 x hq.1 hq.2.le)).elim

private lemma initial_aemeas (I : Set ℝ) (hpos : ∀ x ∈ I, 0 < x)
    (hini : ∀ x ∈ I, ∀ y, 0 < y → y ≤ x → y ∈ I) (f : ℝ → ℝ)
    (hf : ∀ x ∈ I, AEMeasurable f (volume.restrict (Ioo 0 x))) :
    AEMeasurable f (volume.restrict I) := by
  rw [Measure.restrict_congr_set (initial_ae I hpos hini)]
  exact aemeasurable_iUnion_iff.2 (fun q => hf _ q.2)

private lemma initial_le (a b : ℝ → ℝ≥0∞) (I : Set ℝ) (hpos : ∀ x ∈ I, 0 < x)
    (hini : ∀ x ∈ I, ∀ y, 0 < y → y ≤ x → y ∈ I)
    (hab : ∀ x ∈ I, ∫⁻ s in Ioo 0 x, a s ≤ ∫⁻ s in Ioo 0 x, b s) :
    ∫⁻ s in I, a s ≤ ∫⁻ s in I, b s := by
  have hdir : Directed (· ⊆ ·)
      (fun q : {q : ℚ // (q : ℝ) ∈ I} => Ioo (0 : ℝ) ((q.1 : ℚ) : ℝ)) := by
    intro q r
    rcases le_total ((q.1 : ℚ) : ℝ) ((r.1 : ℚ) : ℝ) with h | h
    · exact ⟨r, Ioo_subset_Ioo_right h, Subset.rfl⟩
    · exact ⟨q, Subset.rfl, Ioo_subset_Ioo_right h⟩
  have h1 : ∫⁻ s in I, a s
      = ⨆ q : {q : ℚ // (q : ℝ) ∈ I}, ∫⁻ s in Ioo (0 : ℝ) ((q.1 : ℚ) : ℝ), a s := by
    rw [Measure.restrict_congr_set (initial_ae I hpos hini)]
    exact setLIntegral_iUnion_of_directed a hdir
  rw [h1]
  refine iSup_le (fun q => (hab _ q.2).trans ?_)
  exact lintegral_mono_set (fun x hx => hini _ q.2 x hx.1 hx.2.le)

private lemma cake (S : Set ℝ) (hS : MeasurableSet S) (J : ℝ → ℝ) (hJ0 : ∀ s ∈ S, 0 ≤ J s)
    (hJm : AEMeasurable J (volume.restrict S)) (c : ℝ → ℝ≥0∞)
    (hc : AEMeasurable c (volume.restrict S)) :
    ∫⁻ s in S, c s * ENNReal.ofReal (J s)
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in {s | t < J s} ∩ S, c s := by
  have hac := withDensity_absolutelyContinuous (volume.restrict S) c
  have h1 : ∫⁻ s, ENNReal.ofReal (J s) ∂((volume.restrict S).withDensity c)
      = ∫⁻ s in S, c s * ENNReal.ofReal (J s) :=
    lintegral_withDensity_eq_lintegral_mul₀ hc hJm.ennreal_ofReal
  have h00 : ∀ᵐ s ∂(volume.restrict S), 0 ≤ J s := ae_restrict_of_forall_mem hS hJ0
  have h0 : ∀ᵐ s ∂((volume.restrict S).withDensity c), 0 ≤ J s := hac.ae_le h00
  rw [← h1, lintegral_eq_lintegral_meas_lt _ h0 (hJm.mono_ac hac)]
  refine lintegral_congr (fun t => ?_)
  rw [withDensity_apply', Measure.restrict_restrict' hS]

private lemma weighted_gen (S : Set ℝ) (hS : MeasurableSet S) (hpos : ∀ x ∈ S, 0 < x)
    (hini : ∀ x ∈ S, ∀ y, 0 < y → y ≤ x → y ∈ S) (J : ℝ → ℝ) (hJ0 : ∀ s ∈ S, 0 ≤ J s)
    (hanti : AntitoneOn J S) (a b : ℝ → ℝ≥0∞)
    (ha : AEMeasurable a (volume.restrict S)) (hb : AEMeasurable b (volume.restrict S))
    (hab : ∀ x ∈ S, ∫⁻ s in Ioo 0 x, a s ≤ ∫⁻ s in Ioo 0 x, b s) :
    ∫⁻ s in S, a s * ENNReal.ofReal (J s) ≤ ∫⁻ s in S, b s * ENNReal.ofReal (J s) := by
  have hJm : AEMeasurable J (volume.restrict S) := aemeasurable_restrict_of_antitoneOn hS hanti
  rw [cake S hS J hJ0 hJm a ha, cake S hS J hJ0 hJm b hb]
  refine lintegral_mono (fun t => ?_)
  refine initial_le a b ({s | t < J s} ∩ S) (fun x hx => hpos x hx.2) ?_
    (fun x hx => hab x hx.2)
  intro x hx y hy hyx
  have hyS : y ∈ S := hini x hx.2 y hy hyx
  have h1 : t < J x := hx.1
  have h2 : t < J y := h1.trans_le (hanti hyS hx.2 hyx)
  exact ⟨h2, hyS⟩

private lemma seg_meas (h : EReal) : MeasurableSet (seg h) := by
  have e : seg h = Ioi (0 : ℝ) ∩ (fun x : ℝ => (x : EReal)) ⁻¹' Iio h := by
    ext s
    exact Iff.rfl
  rw [e]
  exact measurableSet_Ioi.inter (measurable_coe_real_ereal measurableSet_Iio)

private lemma seg_pos (h : EReal) : ∀ x ∈ seg h, 0 < x := fun _ hx => hx.1

private lemma seg_ini (h : EReal) : ∀ x ∈ seg h, ∀ y, 0 < y → y ≤ x → y ∈ seg h :=
  fun _ hx _ hy hyx => ⟨hy, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hyx) hx.2⟩

private lemma ofReal_split (x p J : ℝ) (h : 0 ≤ x * p) :
    ENNReal.ofReal (x * (p * J)) = ENNReal.ofReal (x * p) * ENNReal.ofReal J := by
  rw [← ENNReal.ofReal_mul h, mul_assoc]

/-- The inequality with a weight `(1 + rho s) ^ 2 * J0 s`, where `J0 ≥ 0` does not increase. -/
theorem hardy_weighted (k rho : ℝ) (hk : 0 < k) (hrho : 0 ≤ rho) (h : EReal) (J0 : ℝ → ℝ)
    (hJ0 : ∀ s ∈ seg h, 0 ≤ J0 s) (hanti : AntitoneOn J0 (seg h)) (ff df : ℝ → ℝ)
    (hint : ∀ s ∈ seg h, IntervalIntegrable df volume 0 s)
    (hff : ∀ s ∈ seg h, ff s = ∫ r in (0 : ℝ)..s, df r) :
    ∫⁻ s in seg h, ENNReal.ofReal (2 * k * prof k rho s * ff s ^ 2 * ((1 + rho * s) ^ 2 * J0 s))
      ≤ ∫⁻ s in seg h, ENNReal.ofReal (df s ^ 2 * ((1 + rho * s) ^ 2 * J0 s)) := by
  have hS := seg_meas h
  have hffm : AEMeasurable ff (volume.restrict (seg h)) := by
    refine initial_aemeas (seg h) (seg_pos h) (seg_ini h) ff (fun x hx => ?_)
    have h2 : ContinuousOn (fun y => ∫ r in 0..y, df r) (uIcc 0 x) :=
      intervalIntegral.continuousOn_primitive_interval' (hint x hx) left_mem_uIcc
    have hs : Ioo 0 x ⊆ uIcc 0 x := by
      rw [uIcc_of_le (seg_pos h x hx).le]
      exact Ioo_subset_Icc_self
    have h1 : ContinuousOn ff (Ioo 0 x) :=
      (h2.mono hs).congr (fun y hy => hff y (seg_ini h x hx y hy.1 hy.2.le))
    exact h1.aemeasurable measurableSet_Ioo
  have hdfm : AEMeasurable df (volume.restrict (seg h)) :=
    initial_aemeas (seg h) (seg_pos h) (seg_ini h) df (fun x hx =>
      (hint x hx).aestronglyMeasurable.aemeasurable.mono_measure
        (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
  have hprofm : AEMeasurable (fun s => prof k rho s) (volume.restrict (seg h)) :=
    ((prof_contOn k rho hrho).mono
      (fun s hs => mem_Ici.2 (seg_pos h s hs).le)).aemeasurable hS
  have hq : Continuous (fun s : ℝ => (1 + rho * s) ^ 2) := by fun_prop
  have ha : AEMeasurable (fun s => 2 * k * prof k rho s * ff s ^ 2 * (1 + rho * s) ^ 2)
      (volume.restrict (seg h)) :=
    ((hprofm.const_mul (2 * k)).mul (hffm.pow_const 2)).mul hq.aemeasurable
  have hb : AEMeasurable (fun s => df s ^ 2 * (1 + rho * s) ^ 2)
      (volume.restrict (seg h)) := (hdfm.pow_const 2).mul hq.aemeasurable
  have key := weighted_gen (seg h) hS (seg_pos h) (seg_ini h) J0 hJ0 hanti
    (fun s => ENNReal.ofReal (2 * k * prof k rho s * ff s ^ 2 * (1 + rho * s) ^ 2))
    (fun s => ENNReal.ofReal (df s ^ 2 * (1 + rho * s) ^ 2))
    ha.ennreal_ofReal hb.ennreal_ofReal (by
      intro x hx
      refine le_trans (le_of_eq ?_) (hardy_interval k rho hk hrho x (seg_pos h x hx)
        (fun s => ∫ r in 0..s, df r) df (hint x hx) (fun _ _ => rfl))
      refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
      simp only [hff s (seg_ini h x hx s hs.1 hs.2.le)])
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · exact lintegral_congr (fun s => ofReal_split _ _ _ (left_nonneg k rho s (ff s) hk))
  · exact lintegral_congr (fun s => (ofReal_split _ _ _ (right_nonneg rho s (df s))).symm)

private lemma prof_zero (k s : ℝ) : prof k 0 s = k / cosh (k * s) ^ 2 := by
  simp [prof, xi]

/-- Lemma 3.1, the inequality. `ff` is absolutely continuous on `[0, h)`, that is, on every `[0, b]` with `b < h`. -/
theorem lemma_line (k : ℝ) (hk : 0 < k) (h : EReal) (J : ℝ → ℝ)
    (hJ : ∀ s ∈ seg h, 0 ≤ J s) (hanti : AntitoneOn J (seg h)) (ff : ℝ → ℝ) (hff0 : ff 0 = 0)
    (hff : ∀ b ∈ seg h, AbsolutelyContinuousOnInterval ff 0 b) :
    2 * ENNReal.ofReal k * ∫⁻ s in seg h, ENNReal.ofReal (k / cosh (k * s) ^ 2 * ff s ^ 2 * J s)
      ≤ ∫⁻ s in seg h, ENNReal.ofReal (deriv ff s ^ 2 * J s) := by
  have hw := hardy_weighted k 0 hk le_rfl h J hJ hanti ff (deriv ff)
    (fun s hs => (hff s hs).intervalIntegrable_deriv)
    (fun s hs => by rw [(hff s hs).integral_deriv_eq_sub, hff0, sub_zero])
  have h2k : (0 : ℝ) ≤ 2 * k := by positivity
  have h2 : 2 * ENNReal.ofReal k = ENNReal.ofReal (2 * k) := by
    rw [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq ?_) (hw.trans (le_of_eq ?_))
  · refine lintegral_congr (fun s => ?_)
    rw [← ENNReal.ofReal_mul h2k, prof_zero]
    congr 1
    ring
  · refine lintegral_congr (fun s => ?_)
    congr 1
    ring

private lemma tanh_deriv (k s : ℝ) :
    HasDerivAt (fun r : ℝ => tanh (k * r)) (k / cosh (k * s) ^ 2) s := by
  have h1 : HasDerivAt (fun r : ℝ => k * r) k s :=
    ((hasDerivAt_id' s).const_mul k).congr_deriv (mul_one k)
  have h2 := h1.sinh.fun_div h1.cosh (Real.cosh_pos (k * s)).ne'
  have hf : (fun r : ℝ => tanh (k * r)) = fun r : ℝ => sinh (k * r) / cosh (k * r) :=
    funext (fun r => Real.tanh_eq_sinh_div_cosh _)
  rw [hf]
  refine h2.congr_deriv ?_
  have h3 := Real.cosh_sq (k * s)
  congr 1
  linear_combination k * h3

private lemma tanh_sq' (x : ℝ) : tanh x ^ 2 = 1 - 1 / cosh x ^ 2 := by
  have hc : cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_sub_iff_add_eq, ← add_div, ← Real.cosh_sq,
    div_self hc]

private lemma tanh_lim (k : ℝ) (hk : 0 < k) :
    Tendsto (fun r : ℝ => tanh (k * r)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have hlow : ∀ x : ℝ, 1 - Real.exp (-x) ≤ tanh x := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x)]
    have hE := Real.cosh_sub_sinh x
    have hm := mul_nonneg (Real.exp_pos (-x)).le (sub_nonneg.2 (Real.one_le_cosh x))
    nlinarith
  have h1 : Tendsto Real.tanh atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hlow
      (fun x => (Real.tanh_lt_one x).le)
  have h2 : Tendsto (fun r : ℝ => k * r) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hk tendsto_id
  exact h1.comp h2

private lemma tanh_cube_deriv (k s : ℝ) :
    HasDerivAt (fun r : ℝ => tanh (k * r) ^ 3 / 3)
      (k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2) s := by
  have h := ((tanh_deriv k s).fun_pow 3).div_const 3
  refine h.congr_deriv ?_
  show ((3 : ℕ) : ℝ) * tanh (k * s) ^ 2 * (k / cosh (k * s) ^ 2) / 3 = _
  push_cast
  ring

/-- Lemma 3.1, the case of equality: `J = 1`, `h = ∞`, `f = tanh (k s)`. Both sides are finite. -/
theorem lemma_line_eq (k : ℝ) (hk : 0 < k) :
    IntegrableOn (fun s ↦ k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun s ↦ deriv (fun r ↦ tanh (k * r)) s ^ 2) (Ioi 0) ∧
    2 * k * ∫ s in Ioi (0 : ℝ), k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2
      = ∫ s in Ioi (0 : ℝ), deriv (fun r ↦ tanh (k * r)) s ^ 2 := by
  have hd : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ tanh (k * r)) s ^ 2)
      = fun s : ℝ ↦ (k / cosh (k * s) ^ 2) ^ 2 :=
    funext (fun s => by rw [(tanh_deriv k s).deriv])
  rw [hd]
  have hl := tanh_lim k hk
  have hl3 : Tendsto (fun r : ℝ => tanh (k * r) ^ 3 / 3) atTop (𝓝 (1 ^ 3 / 3)) :=
    (hl.pow 3).div_const 3
  have hl2 : Tendsto (fun r : ℝ => k * (tanh (k * r) - tanh (k * r) ^ 3 / 3)) atTop
      (𝓝 (k * (1 - 1 ^ 3 / 3))) := (hl.sub hl3).const_mul k
  have hG2 : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => k * (tanh (k * r) - tanh (k * r) ^ 3 / 3))
        ((k / cosh (k * x) ^ 2) ^ 2) x := by
    intro x _
    have h := ((tanh_deriv k x).fun_sub (tanh_cube_deriv k x)).const_mul k
    refine h.congr_deriv ?_
    rw [tanh_sq']
    ring
  have hn2 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (k / cosh (k * x) ^ 2) ^ 2 := fun x _ => sq_nonneg _
  have hn1 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ k / cosh (k * x) ^ 2 * tanh (k * x) ^ 2 := fun x _ =>
    mul_nonneg (div_nonneg hk.le (sq_nonneg _)) (sq_nonneg _)
  have v2 : ∫ s in Ioi (0 : ℝ), (k / cosh (k * s) ^ 2) ^ 2
      = k * (1 - 1 ^ 3 / 3) - k * (tanh (k * 0) - tanh (k * 0) ^ 3 / 3) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hG2 hn2 hl2
  have v1 : ∫ s in Ioi (0 : ℝ), k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2
      = 1 ^ 3 / 3 - tanh (k * 0) ^ 3 / 3 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => tanh_cube_deriv k x) hn1 hl3
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => tanh_cube_deriv k x) hn1 hl3,
    integrableOn_Ioi_deriv_of_nonneg' hG2 hn2 hl2, ?_⟩
  rw [v1, v2, mul_zero, Real.tanh_zero]
  ring

end HeatLimit
