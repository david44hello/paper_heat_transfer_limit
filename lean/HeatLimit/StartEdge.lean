-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Theorems
import all HeatLimit.EdgeEstimate
import all HeatLimit.Trial

/-! # "The start does not matter": the flow term beyond the edges -/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {rho h hp k alpha : ℝ} {u : ℝ → E3 → E3} {In : ℝ → Set D.Bd} {T : ℝ → E3 → ℝ}

/-! ### Roots of densities in the coordinates of an edge -/

/-- The root of the density of `MM ^ 2` in the coordinates of an edge, on the set `sset`. -/
noncomputable def Edge.dens (e : Edge D rho h) (sset : Set (ℝ × ℝ × ℝ)) (MM : E3 → ℝ) : ℝ × ℝ × ℝ → ℝ≥0∞ :=
  sset.indicator fun c ↦ ENNReal.ofReal (MM (e.point c) * √(e.vol c))

theorem Edge.measurable_dens (e : Edge D rho h) {sset : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet sset)
    (hsub : sset ⊆ e.chart) {MM : E3 → ℝ} (hMM : Measurable MM) : Measurable (e.dens sset MM) := by
  classical
  have hcont : ContinuousOn e.point sset := fun c hc ↦
    (e.hasFDerivAt_point (hsub hc).1).continuousAt.continuousWithinAt
  have hpt : Measurable (sset.piecewise e.point fun _ ↦ 0) :=
    hcont.measurable_piecewise continuousOn_const hs
  have hvol : Measurable e.vol := by
    have m1 := e.measurable_curvX
    have m2 := e.measurable_curvS
    unfold Edge.vol
    fun_prop
  have heq : e.dens sset MM = sset.indicator fun c ↦
      ENNReal.ofReal (MM (sset.piecewise e.point (fun _ ↦ 0) c) * √(e.vol c)) := by
    refine indicator_congr fun c hc ↦ ?_
    rw [piecewise_eq_of_mem _ _ _ hc]
  rw [heq]
  refine Measurable.indicator ?_ hs
  have m3 := hMM.comp hpt
  simp only [Function.comp_def] at m3
  fun_prop

theorem Edge.measurable_dens_of_continuousOn (e : Edge D rho h) {sset : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet sset)
    (hsub : sset ⊆ e.chart) (hfluid : e.point '' e.chart ⊆ D.Om) {MM : E3 → ℝ} (hMM : ContinuousOn MM D.Om) :
    Measurable (e.dens sset MM) := by
  classical
  have hm : Measurable (D.Om.piecewise MM fun _ ↦ 0) :=
    hMM.measurable_piecewise continuousOn_const D.isOpen_Om.measurableSet
  have heq : e.dens sset MM = e.dens sset (D.Om.piecewise MM fun _ ↦ 0) := by
    refine indicator_congr fun c hc ↦ ?_
    rw [piecewise_eq_of_mem _ _ _ (hfluid ⟨c, hsub hc, rfl⟩)]
  rw [heq]
  exact e.measurable_dens hs hsub hm

theorem Edge.lintegral_dens (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    (hinj : InjOn e.point e.chart) {sset : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet sset) (hsub : sset ⊆ e.chart)
    {MM : E3 → ℝ} (hMM : ∀ x, 0 ≤ MM x) :
    ∫⁻ c, e.dens sset MM c ^ 2 = ∫⁻ x in e.point '' sset, ENNReal.ofReal (MM x ^ 2) := by
  rw [(e.lintegral_image hrho hh hsmall hinj sset hs hsub _).2, ← lintegral_indicator hs]
  refine lintegral_congr fun c ↦ ?_
  by_cases hc : c ∈ sset
  · have hv := e.vol_pos hrho hh hsmall (hsub hc)
    rw [Edge.dens, indicator_of_mem hc, indicator_of_mem hc,
      ← ENNReal.ofReal_pow (mul_nonneg (hMM _) (Real.sqrt_nonneg _)), mul_pow, sq_sqrt hv.le,
      ENNReal.ofReal_mul (sq_nonneg _)]
  · rw [Edge.dens, indicator_of_notMem hc, indicator_of_notMem hc]
    simp

/-- The norm of a density is at most the root of the integral over the whole region. -/
theorem Edge.dens_norm_le (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho < 1)
    (hinj : InjOn e.point e.chart) (hfluid : e.point '' e.chart ⊆ D.Om) {MM : E3 → ℝ} (hMM : ∀ x, 0 ≤ MM x)
    (hint : IntegrableOn (fun x ↦ MM x ^ 2) D.Om) :
    (∫⁻ c, e.dens e.chart MM c ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √(∫ x in D.Om, MM x ^ 2) := by
  rw [e.lintegral_dens hrho hh hsmall hinj e.measurableSet_chart subset_rfl hMM]
  exact rpow_half_setLIntegral_le hint (fun x ↦ sq_nonneg _) hfluid

/-! ### The volume elements at two points -/

/-- The volume elements at two points of the plane across an edge. -/
theorem Edge.sqrt_vol_le (e : Edge D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2)
    {r : ℝ} {p p' : ℝ × ℝ} (hc : (r, p) ∈ e.chart) (hc' : (r, p') ∈ e.chart)
    (hle : e.kind = EdgeKind.rim → p'.2 ≤ p.2) : √(e.vol (r, p)) ≤ 2 * √(e.vol (r, p')) := by
  have key : e.vol (r, p) ≤ 2 ^ 2 * e.vol (r, p') := by
    have hv' := e.vol_pos hrho hh (by linarith) hc'
    rcases e.shape with ⟨hcurv, -⟩ | ⟨hkind, hX, hS, hvol⟩
    · have hsq : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < (2 * h) ^ 2 → |e.curvX r * q.1 + e.curvS r * q.2| ≤ 1 / 2 := by
        intro q hq
        refine le_trans (abs_le_of_sq_le_sq (b := 2 * h * rho) ?_ (by positivity)) hsmall
        calc (e.curvX r * q.1 + e.curvS r * q.2) ^ 2
            ≤ (e.curvX r ^ 2 + e.curvS r ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
              nlinarith [sq_nonneg (e.curvX r * q.2 - e.curvS r * q.1)]
          _ ≤ rho ^ 2 * (2 * h) ^ 2 := mul_le_mul (hcurv r) hq.le (by positivity) (by positivity)
          _ = _ := by ring
      have h1 := (abs_le.mp (hsq p hc.2.2.1)).2
      have h2 := (abs_le.mp (hsq p' hc'.2.2.1)).1
      unfold Edge.vol
      simp only
      linarith
    · have h2 : e.vol (r, p) ≤ e.vol (r, p') := by
        unfold Edge.vol
        simp only [hX]
        nlinarith [mul_nonneg (neg_nonneg.mpr (hS r)) (sub_nonneg.mpr (hle hkind))]
      linarith
  calc √(e.vol (r, p)) ≤ √(2 ^ 2 * e.vol (r, p')) := Real.sqrt_le_sqrt key
    _ = 2 * √(e.vol (r, p')) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### From a point beyond an edge along a line to a wall -/

theorem Edge.norm_dir_sq (e : Edge D rho h) {r : ℝ} (hr : r ∈ e.places) (w1 w2 : ℝ) :
    ‖w1 • e.dirX r + w2 • e.dirS r‖ ^ 2 = w1 ^ 2 + w2 ^ 2 := by
  have hon := e.frame r hr
  have n1 : ‖e.dirX r‖ = 1 := by simpa using hon.1 1
  have n2 : ‖e.dirS r‖ = 1 := by simpa using hon.1 2
  have n3 : ⟪e.dirX r, e.dirS r⟫ = 0 := by simpa using hon.2 (show (1 : Fin 3) ≠ 2 by decide)
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, n1, n2, n3]
  simp

/-- A function that vanishes on the set `ZZ` of the boundary, at a point beyond an edge: its change along a line from
the point to `ZZ`. -/
theorem EdgedWalls.path_le (W : EdgedWalls D rho h) (i : Fin W.num) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 2 * h * rho ≤ 1 / 2) {gg : E3 → ℝ} {ZZ : Set E3} (hcont : ContinuousOn gg (D.Om ∪ ZZ))
    (hzero : ∀ x ∈ ZZ, gg x = 0) {r : ℝ} {p : ℝ × ℝ} (hc : (r, p) ∈ (W.edge i).chart) (w1 w2 x0 s0 TT : ℝ)
    (hT : 0 < TT) (pp : ℝ → ℝ × ℝ) (hpp : ∀ q, pp q = (x0 + q * w1, s0 + q * w2))
    (hin : ∀ q ∈ Ioo 0 TT, (r, pp q) ∈ (W.edge i).chart)
    (hrim : (W.edge i).kind = EdgeKind.rim → ∀ q ∈ Ioo 0 TT, (pp q).2 ≤ p.2)
    (hend : (pp 0 = p ∧ (W.edge i).point (r, pp TT) ∈ ZZ) ∨ (pp TT = p ∧ (W.edge i).point (r, pp 0) ∈ ZZ))
    {MM : E3 → ℝ} {KK : ℝ} (hKK : 0 ≤ KK)
    (hder : ∀ x ∈ D.Om, DifferentiableAt ℝ gg x ∧
      |fderiv ℝ gg x (w1 • (W.edge i).dirX r + w2 • (W.edge i).dirS r)| ≤ KK * MM x) :
    ENNReal.ofReal (|gg ((W.edge i).point (r, p))| * √((W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal (2 * KK) * ∫⁻ q in Ioo 0 TT, (W.edge i).dens (W.edge i).chart MM (r, pp q) := by
  set e := W.edge i with he
  set vv := w1 • e.dirX r + w2 • e.dirS r with hvv
  have hOm : ∀ {c}, c ∈ e.chart → e.point c ∈ D.Om := fun hc ↦ W.fluid i ⟨_, hc, rfl⟩
  have hXin : e.point (r, p) ∈ D.Om := hOm hc
  have hends : e.point (r, pp 0) ∈ D.Om ∪ ZZ ∧ e.point (r, pp TT) ∈ D.Om ∪ ZZ := by
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl (h1 ▸ hXin), Or.inr h2⟩
    · exact ⟨Or.inr h2, Or.inl (h1 ▸ hXin)⟩
  have hpath : ∀ q, e.point (r, pp q) = e.point (r, (x0, s0)) + q • vv := by
    intro q
    simp only [hpp, Edge.point, hvv]
    module
  set gam : ℝ → E3 := fun q ↦ e.point (r, pp q) with hgam
  have hgamder : ∀ q, HasDerivAt gam vv q := by
    intro q
    have h1 : gam = fun q ↦ e.point (r, (x0, s0)) + q • vv := funext hpath
    rw [h1]
    simpa using ((hasDerivAt_id q).smul_const vv).const_add (e.point (r, (x0, s0)))
  have hgamcont : Continuous gam := continuous_iff_continuousAt.mpr fun q ↦ (hgamder q).continuousAt
  have hmaps : MapsTo gam (Icc 0 TT) (D.Om ∪ ZZ) := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with h0 | h0
    · rw [← h0]; exact hends.1
    rcases eq_or_lt_of_le hq.2 with h1 | h1
    · rw [h1]; exact hends.2
    · exact Or.inl (hOm (hin q ⟨h0, h1⟩))
  have hcont' : ContinuousOn (fun q ↦ gg (gam q)) (Icc 0 TT) := hcont.comp hgamcont.continuousOn hmaps
  have hder' : ∀ q ∈ Ioo 0 TT, HasDerivAt (fun q ↦ gg (gam q)) (fderiv ℝ gg (gam q) vv) q := fun q hq ↦
    (hder _ (hOm (hin q hq))).1.hasFDerivAt.comp_hasDerivAt q (hgamder q)
  have hftc := enorm_sub_le_lintegral hT.le hcont' hder'
  have hval : ‖gg (gam TT) - gg (gam 0)‖ₑ = ENNReal.ofReal |gg (e.point (r, p))| := by
    rw [Real.enorm_eq_ofReal_abs]
    congr 1
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h4 : gg (gam TT) = 0 := hzero _ h2
      have h5 : gam 0 = e.point (r, p) := by rw [hgam]; simp only [h1]
      rw [h4, h5, zero_sub, abs_neg]
    · have h4 : gg (gam 0) = 0 := hzero _ h2
      have h5 : gam TT = e.point (r, p) := by rw [hgam]; simp only [h1]
      rw [h4, h5, sub_zero]
  rw [hval] at hftc
  rw [mul_comm, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc _ ≤ ENNReal.ofReal √(e.vol (r, p)) * ∫⁻ q in Ioo 0 TT, ‖fderiv ℝ gg (gam q) vv‖ₑ := by gcongr
    _ = ∫⁻ q in Ioo 0 TT, ENNReal.ofReal √(e.vol (r, p)) * ‖fderiv ℝ gg (gam q) vv‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ q in Ioo 0 TT, ENNReal.ofReal (2 * KK) * e.dens e.chart MM (r, pp q) := by
        refine setLIntegral_mono' measurableSet_Ioo fun q hq ↦ ?_
        have hq' := hin q hq
        rw [Real.enorm_eq_ofReal_abs, Edge.dens, indicator_of_mem hq', ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (hder _ (hOm hq')).2
        have h2 := e.sqrt_vol_le hrho hh hsmall hc hq' fun hk ↦ hrim hk q hq
        calc _ ≤ (2 * √(e.vol (r, pp q))) * (KK * MM (gam q)) := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### The segments to the heated face -/

theorem EdgeKind.fst_pos (kap : EdgeKind) {p : ℝ × ℝ} (hp : p ∈ kap.beyond) : 0 < p.1 := by
  cases kap
  · exact hp.1
  · exact hp.1
  · exact hp

theorem inv_gammaPlate_sq : 1 < 1 / gammaPlate ^ 2 ∧ 1 / gammaPlate ^ 2 < 5 := by
  unfold gammaPlate
  constructor <;> norm_num

theorem segPoint_sq_le {p : ℝ × ℝ} {tau : ℝ} (h0 : 0 ≤ tau) (h1 : tau ≤ 1) :
    (segPoint gammaPlate tau p).1 ^ 2 + (segPoint gammaPlate tau p).2 ^ 2 ≤ 16 * (p.1 ^ 2 + p.2 ^ 2) := by
  obtain ⟨g1, g2⟩ := inv_gammaPlate_sq
  have e1 : (segPoint gammaPlate tau p).1 = p.1 * (1 - (1 - tau) * (1 / gammaPlate ^ 2)) := by
    unfold segPoint
    ring
  have e2 : (segPoint gammaPlate tau p).2 = tau * p.2 := rfl
  set gg := 1 / gammaPlate ^ 2
  have h2 : (1 - (1 - tau) * gg) ^ 2 ≤ 4 ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> nlinarith
  have h3 : tau ^ 2 ≤ 4 ^ 2 := by nlinarith
  rw [e1, e2, mul_pow, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg p.1), mul_le_mul_of_nonneg_left h3 (sq_nonneg p.2)]

/-- The points of the segment lie in the fluid, up to the distance `2 h` from the edge. -/
theorem Edge.segPoint_mem (e : Edge D rho h) (hle : hp ≤ h / 2) {r : ℝ} {p : ℝ × ℝ}
    (hc : (r, p) ∈ e.beyond) (hd : e.kind.dist p < hp) (hp2 : p.2 ≠ 0) {tau : ℝ} (htau : tau ∈ Ioo (0 : ℝ) 1) :
    (r, segPoint gammaPlate tau p) ∈ e.chart := by
  have hbey : p ∈ e.kind.beyond := hc.2.1
  obtain ⟨hpos, hsq⟩ := e.kind.dist_beyond hbey
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · change segPoint gammaPlate tau p ∈ e.kind.fluid
    generalize e.kind = kap at hbey
    cases kap
    · exact mul_pos htau.1 hbey.2
    · exact Or.inr (mul_pos htau.1 hbey.2)
    · exact Or.inr (mul_ne_zero htau.1.ne' hp2)
  · have h1 := segPoint_sq_le (p := p) htau.1.le htau.2.le
    change (segPoint gammaPlate tau p).1 ^ 2 + (segPoint gammaPlate tau p).2 ^ 2 < (2 * h) ^ 2
    nlinarith
  · change tau * p.2 < e.top r
    have h1 : p.2 < e.top r := hc.2.2.2
    have h2 : 0 < e.top r := e.top_pos r hc.1
    rcases le_total 0 p.2 with h3 | h3
    · nlinarith [htau.2]
    · nlinarith [htau.1]

/-- The temperature at a point beyond an edge, from the gradient on the segment to the heated face. -/
theorem EdgedWalls.temp_point (W : EdgedWalls D rho h) (i : Fin W.num)
    (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2)
    (hp0 : 0 < hp) (hle : hp ≤ h / 2) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ} (hc : (r, p) ∈ (W.edge i).beyond)
    (hd : (W.edge i).kind.dist p < hp) (hp2 : p.2 ≠ 0) :
    ENNReal.ofReal (|T t ((W.edge i).point (r, p))| * √((W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal (2 * (5 * hp)) * ∫⁻ tau in Ioo (0 : ℝ) 1,
          (W.edge i).dens (W.edge i).chart (fun x ↦ ‖gradient (T t) x‖) (r, segPoint gammaPlate tau p) := by
  obtain ⟨g1, g2⟩ := inv_gammaPlate_sq
  obtain ⟨hpos, hsq⟩ := (W.edge i).kind.dist_beyond hc.2.1
  simp only at hpos hsq
  have hp1 : 0 < p.1 := (W.edge i).kind.fst_pos hc.2.1
  have hend : (W.edge i).point (r, segPoint gammaPlate 0 p) ∈ D.heatedPlace := by
    have h1 := segPoint_sq_le (p := p) (tau := 0) le_rfl zero_le_one
    have h2 : segPoint gammaPlate 0 p = (p.1 * (1 - 1 / gammaPlate ^ 2), 0) := by simp [segPoint]
    rw [h2] at h1 ⊢
    simp only at h1
    have h3 : (p.1 * (1 - 1 / gammaPlate ^ 2)) ^ 2 < (2 * h) ^ 2 := by nlinarith
    refine W.heatedFace i r hc.1 _ ⟨(abs_lt.mp (abs_lt_of_sq_lt_sq h3 (by positivity))).1, ?_⟩
    exact mul_neg_of_pos_of_neg hp1 (by linarith)
  refine W.path_le i hrho hh hsmall (hW.temp_cont t ht) (ZZ := D.heatedPlace) ?_
    ((W.edge i).beyond_subset_chart hh hc) (p.1 / gammaPlate ^ 2) p.2 (p.1 * (1 - 1 / gammaPlate ^ 2)) 0 1 one_pos
    (fun tau ↦ segPoint gammaPlate tau p) (fun tau ↦ by unfold segPoint; ext <;> simp only <;> ring)
    (fun tau htau ↦ (W.edge i).segPoint_mem hle hc hd hp2 htau) ?_ (Or.inr ⟨by simp [segPoint], hend⟩)
    (by positivity) ?_
  · rintro x ⟨z, hz, rfl⟩
    exact hW.heated t ht z hz
  · intro hkind tau htau
    have h1 := hc.2.1
    rw [hkind] at h1
    have h2 : 0 < p.2 := h1.2
    change tau * p.2 ≤ p.2
    nlinarith [htau.2]
  · intro x hx
    refine ⟨((hW.temp_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt (by norm_num), ?_⟩
    rw [← inner_gradient_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [(W.edge i).norm_dir_sq hc.1]
    have h1 : (p.1 / gammaPlate ^ 2) ^ 2 = p.1 ^ 2 * (1 / gammaPlate ^ 2) ^ 2 := by ring
    have h2 : (1 / gammaPlate ^ 2) ^ 2 ≤ 25 := by nlinarith
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg p.1), sq_nonneg p.2]

/-! ### From the planes across an edge to space -/

theorem ae_snd_ne_zero : ∀ᵐ c : ℝ × ℝ × ℝ, c.2.2 ≠ 0 := by
  have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ))
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- The inequality of Cauchy and Schwarz along the edge. -/
theorem lintegral_slices_le (KK : ℝ≥0∞) {Hw eps LL : ℝ × ℝ × ℝ → ℝ≥0∞} (hHw : Measurable Hw) (heps : Measurable eps)
    (hle : ∀ r, ∫⁻ p, LL (r, p) ≤ KK * (∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ)) :
    ∫⁻ c, LL c ≤ KK * (∫⁻ c, Hw c ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ c, eps c ^ 2) ^ (1 / 2 : ℝ) := by
  have m1 : Measurable fun r ↦ ∫⁻ p, Hw (r, p) ^ 2 := (hHw.pow_const 2).lintegral_prod_right'
  have m2 : Measurable fun r ↦ ∫⁻ p, eps (r, p) ^ 2 := (heps.pow_const 2).lintegral_prod_right'
  have e1 : ∫⁻ c, Hw c ^ 2 = ∫⁻ r, ∫⁻ p, Hw (r, p) ^ 2 := lintegral_prod _ (hHw.pow_const 2).aemeasurable
  have e2 : ∫⁻ c, eps c ^ 2 = ∫⁻ r, ∫⁻ p, eps (r, p) ^ 2 := lintegral_prod _ (heps.pow_const 2).aemeasurable
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) hconj
    (f := fun r ↦ (∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ)) (g := fun r ↦ (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ))
    (m1.pow_const _).aemeasurable (m2.pow_const _).aemeasurable
  have hsq : ∀ zz : ℝ≥0∞, (zz ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = zz := by
    intro zz
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, hsq] at key
  calc ∫⁻ c, LL c ≤ ∫⁻ r, ∫⁻ p, LL (r, p) := lintegral_prod_le _
    _ ≤ ∫⁻ r, KK * ((∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ)) := by
        refine lintegral_mono fun r ↦ ?_
        rw [← mul_assoc]
        exact hle r
    _ = KK * ∫⁻ r, (∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ) :=
        lintegral_const_mul _ ((m1.pow_const _).mul (m2.pow_const _))
    _ ≤ KK * ((∫⁻ c, Hw c ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ c, eps c ^ 2) ^ (1 / 2 : ℝ)) := by
        rw [e1, e2]
        gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- The constant of the segments. -/
noncomputable def segConst : ℝ := gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate)))

theorem segConst_nonneg : 0 ≤ segConst := by
  have hg := gammaPlate_pos
  have hg1 := gammaPlate_lt_one
  have hlog : 0 ≤ log ((1 + gammaPlate) / (1 - gammaPlate)) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have hpi := pi_pos
  unfold segConst
  positivity

/-- The segments, in space. -/
theorem lintegral_segments_le {Hw eps : ℝ × ℝ × ℝ → ℝ≥0∞} (hHw : Measurable Hw) (heps : Measurable eps)
    (hzero : ∀ c, ¬ 0 < c.2.1 → Hw c = 0) :
    ∫⁻ c, Hw c * ∫⁻ tau in Ioo (0 : ℝ) 1, eps (c.1, segPoint gammaPlate tau c.2)
      ≤ ENNReal.ofReal segConst * (∫⁻ c, Hw c ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ c, eps c ^ 2) ^ (1 / 2 : ℝ) := by
  refine lintegral_slices_le _ hHw heps fun r ↦ ?_
  have hHr : Measurable fun p : ℝ × ℝ ↦ Hw (r, p) := hHw.comp measurable_prodMk_left
  have her : Measurable fun p : ℝ × ℝ ↦ eps (r, p) := heps.comp measurable_prodMk_left
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have key := plate_segments gammaPlate gammaPlate_pos gammaPlate_lt_one _ hHr _ her
  rw [lintegral_segments_eq] at key
  calc _ = ∫⁻ p in {p : ℝ × ℝ | 0 < p.1}, Hw (r, p) *
          ∫⁻ tau in Ioo (0 : ℝ) 1, eps (r, segPoint gammaPlate tau p) := by
        rw [← lintegral_indicator hset]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp1 : 0 < p.1
        · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < p.1} from hp1)]
        · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 0 < p.1} from hp1)]
          simp only [hzero (r, p) hp1, zero_mul]
    _ ≤ _ := key.trans (by
        unfold segConst
        gcongr
        exact Measure.restrict_le_self)

/-- The lines in the direction `(1, 1)`, in space. -/
theorem lintegral_lines_le (TT : ℝ) {Hw eps : ℝ × ℝ × ℝ → ℝ≥0∞} (hHw : Measurable Hw) (heps : Measurable eps) :
    ∫⁻ c, Hw c * ∫⁻ q in Ioo 0 TT, eps (c.1, c.2.1 - q, c.2.2 - q)
      ≤ ENNReal.ofReal TT * (∫⁻ c, Hw c ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ c, eps c ^ 2) ^ (1 / 2 : ℝ) := by
  refine lintegral_slices_le _ hHw heps fun r ↦ ?_
  have hHr : Measurable fun p : ℝ × ℝ ↦ Hw (r, p) := hHw.comp measurable_prodMk_left
  have her : Measurable fun p : ℝ × ℝ ↦ eps (r, p) := heps.comp measurable_prodMk_left
  have hq : Measurable fun z : (ℝ × ℝ) × ℝ ↦ eps (r, z.1.1 - z.2, z.1.2 - z.2) :=
    her.comp (g := fun p : ℝ × ℝ ↦ eps (r, p)) (f := fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1 - z.2, z.1.2 - z.2)) (by fun_prop)
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hfix : ∀ q : ℝ, ∫⁻ p : ℝ × ℝ, Hw (r, p) * eps (r, p.1 - q, p.2 - q)
      ≤ (∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ) := by
    intro q
    have hshift : ∫⁻ p : ℝ × ℝ, eps (r, p.1 - q, p.2 - q) ^ 2 = ∫⁻ p, eps (r, p) ^ 2 :=
      lintegral_sub_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun p : ℝ × ℝ ↦ eps (r, p) ^ 2) (q, q)
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (ℝ × ℝ)) hconj
      (f := fun p ↦ Hw (r, p)) (g := fun p : ℝ × ℝ ↦ eps (r, p.1 - q, p.2 - q)) hHr.aemeasurable
      (her.comp (g := fun p : ℝ × ℝ ↦ eps (r, p)) (f := fun p : ℝ × ℝ ↦ (p.1 - q, p.2 - q))
        (by fun_prop)).aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h1
    rwa [hshift] at h1
  calc _ = ∫⁻ p, ∫⁻ q in Ioo 0 TT, Hw (r, p) * eps (r, p.1 - q, p.2 - q) := by
        refine lintegral_congr fun p ↦ ?_
        exact (lintegral_const_mul _ (hq.comp measurable_prodMk_left)).symm
    _ = ∫⁻ q in Ioo 0 TT, ∫⁻ p, Hw (r, p) * eps (r, p.1 - q, p.2 - q) :=
        lintegral_lintegral_swap (f := fun (p : ℝ × ℝ) (q : ℝ) ↦ Hw (r, p) * eps (r, p.1 - q, p.2 - q))
          ((hHr.comp measurable_fst).mul hq).aemeasurable
    _ ≤ ∫⁻ _ in Ioo 0 TT, (∫⁻ p, Hw (r, p) ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ p, eps (r, p) ^ 2) ^ (1 / 2 : ℝ) :=
        lintegral_mono fun q ↦ hfix q
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, mul_assoc]

/-! ### The temperature beyond an edge -/

/-- From `A ≤ K √A G` to `√A ≤ K G`. -/
theorem rpow_half_le_of_le {AA KK GG : ℝ≥0∞} (htop : AA ≠ ⊤) (hle : AA ≤ KK * AA ^ (1 / 2 : ℝ) * GG) :
    AA ^ (1 / 2 : ℝ) ≤ KK * GG := by
  rcases eq_or_ne AA 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  have h1 : AA ^ (1 / 2 : ℝ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h2, -⟩ | ⟨h2, -⟩)
    · exact h0 h2
    · exact htop h2
  have h2 : AA ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop
  have h3 : AA ^ (1 / 2 : ℝ) * AA ^ (1 / 2 : ℝ) = AA := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h4 : AA ^ (1 / 2 : ℝ) * AA ^ (1 / 2 : ℝ) ≤ AA ^ (1 / 2 : ℝ) * (KK * GG) := by
    rw [h3]
    refine hle.trans (le_of_eq ?_)
    ring
  have h5 := mul_le_mul_right h4 (AA ^ (1 / 2 : ℝ))⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel h1 h2, one_mul, one_mul] at h5

/-- The part beyond an edge with `d < hp`. -/
def Edge.part (e : Edge D rho h) (hp : ℝ) : Set (ℝ × ℝ × ℝ) := {c | c ∈ e.beyond ∧ e.kind.dist c.2 < hp}

theorem Edge.measurableSet_part (e : Edge D rho h) (hp : ℝ) : MeasurableSet (e.part hp) :=
  e.measurableSet_beyond.inter (isOpen_lt (e.kind.continuous_dist.comp continuous_snd) continuous_const).measurableSet

theorem Edge.part_subset_chart (e : Edge D rho h) (hh : 0 < h) (hp : ℝ) : e.part hp ⊆ e.chart := fun _ hc ↦
  e.beyond_subset_chart hh hc.1

/-- Step 3 (i): the temperature beyond an edge is bounded by its gradient. -/
theorem EdgedWalls.temp_edge (W : EdgedWalls D rho h) (i : Fin W.num)
    (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) (hrho : 0 ≤ rho) (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2)
    (hp0 : 0 < hp) (hle : hp ≤ h / 2) {t : ℝ} (ht : 0 < t) :
    (∫⁻ c, (W.edge i).dens ((W.edge i).part hp) (fun x ↦ |T t x|) c ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (2 * (5 * hp) * segConst) * ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) := by
  set e := W.edge i with he
  have hsm : 2 * h * rho < 1 := by linarith
  have hsub := e.part_subset_chart hh hp
  have hcont : ContinuousOn (fun x ↦ |T t x|) D.Om := ((hW.temp_cont t ht).mono subset_union_left).abs
  have hHw := e.measurable_dens_of_continuousOn (e.measurableSet_part hp) hsub (W.fluid i) hcont
  have hgm : Measurable fun x ↦ ‖gradient (T t) x‖ :=
    ((LinearIsometryEquiv.continuous _).measurable.comp (measurable_fderiv ℝ (T t))).norm
  have hGm := e.measurable_dens e.measurableSet_chart subset_rfl hgm
  have htop : ∫⁻ c, e.dens (e.part hp) (fun x ↦ |T t x|) c ^ 2 ≠ ⊤ := by
    rw [e.lintegral_dens hrho hh hsm (W.injective hrho hh (fun _ ↦ hsm) i) (e.measurableSet_part hp) hsub fun x ↦ abs_nonneg _]
    have h1 : Integrable (fun x ↦ |T t x| ^ 2) (volume.restrict D.Om) := by
      simpa only [sq_abs] using (hW.regular.temp_sq t ht.le).integrable_sq
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_set ((image_mono hsub).trans (W.fluid i)))
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (fun x ↦ ‖gradient (T t) x‖ ^ 2) D.Om := by
    have hg := hW.regular.grad_sq t ht
    exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hnorm := e.dens_norm_le hrho hh hsm (W.injective hrho hh (fun _ ↦ hsm) i) (W.fluid i) (fun x ↦ norm_nonneg (gradient (T t) x)) hint
  have hstep : ∫⁻ c, e.dens (e.part hp) (fun x ↦ |T t x|) c ^ 2
      ≤ ENNReal.ofReal (2 * (5 * hp) * segConst) *
        (∫⁻ c, e.dens (e.part hp) (fun x ↦ |T t x|) c ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ c, e.dens e.chart (fun x ↦ ‖gradient (T t) x‖) c ^ 2) ^ (1 / 2 : ℝ) := by
    have hzero : ∀ c, ¬ 0 < c.2.1 → e.dens (e.part hp) (fun x ↦ |T t x|) c = 0 := fun c hc ↦
      indicator_of_notMem (fun h1 ↦ hc (e.kind.fst_pos h1.1.2.1)) _
    calc _ ≤ ∫⁻ c, ENNReal.ofReal (2 * (5 * hp)) * (e.dens (e.part hp) (fun x ↦ |T t x|) c *
            ∫⁻ tau in Ioo (0 : ℝ) 1,
              e.dens e.chart (fun x ↦ ‖gradient (T t) x‖) (c.1, segPoint gammaPlate tau c.2)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_snd_ne_zero] with c hc2
          by_cases hc : c ∈ e.part hp
          · have h1 := W.temp_point i hW hrho hh hsmall hp0 hle ht (r := c.1) (p := c.2) hc.1 hc.2 hc2
            rw [sq, mul_left_comm]
            refine mul_le_mul_right ?_ _
            refine le_trans (le_of_eq ?_) h1
            exact indicator_of_mem hc _
          · have h1 : e.dens (e.part hp) (fun x ↦ |T t x|) c = 0 := indicator_of_notMem hc _
            simp [h1]
      _ = ENNReal.ofReal (2 * (5 * hp)) * ∫⁻ c, e.dens (e.part hp) (fun x ↦ |T t x|) c *
            ∫⁻ tau in Ioo (0 : ℝ) 1,
              e.dens e.chart (fun x ↦ ‖gradient (T t) x‖) (c.1, segPoint gammaPlate tau c.2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine (mul_le_mul_right (lintegral_segments_le hHw hGm hzero) _).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (show 0 ≤ 2 * (5 * hp) by positivity)]
          simp only [mul_assoc]
  exact (rpow_half_le_of_le htop hstep).trans (mul_le_mul_right hnorm _)

/-! ### The flow beyond an edge -/

/-- The flow at a point beyond an edge, from its change along a line that ends at a wall. -/
theorem EdgedWalls.flow_path (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ}
    (hc : (r, p) ∈ (W.edge i).chart) (w1 w2 x0 s0 TT : ℝ) (hT : 0 < TT) (pp : ℝ → ℝ × ℝ)
    (hpp : ∀ q, pp q = (x0 + q * w1, s0 + q * w2)) (hin : ∀ q ∈ Ioo 0 TT, (r, pp q) ∈ (W.edge i).chart)
    (hrim : (W.edge i).kind = EdgeKind.rim → ∀ q ∈ Ioo 0 TT, (pp q).2 ≤ p.2)
    (hend : (pp 0 = p ∧ pp TT ∈ (W.edge i).kind.wall ∧ (pp TT).1 ^ 2 + (pp TT).2 ^ 2 < (2 * h) ^ 2) ∨
      (pp TT = p ∧ pp 0 ∈ (W.edge i).kind.wall ∧ (pp 0).1 ^ 2 + (pp 0).2 ^ 2 < (2 * h) ^ 2))
    {KK : ℝ} (hKK : w1 ^ 2 + w2 ^ 2 ≤ KK) :
    ENNReal.ofReal (|⟪u t ((W.edge i).point (r, p)), w1 • (W.edge i).dirX r + w2 • (W.edge i).dirS r⟫| *
        √((W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal (2 * KK) * ∫⁻ q in Ioo 0 TT,
          (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x)) (r, pp q) := by
  have hK0 : 0 ≤ KK := le_trans (by positivity) hKK
  refine W.path_le i hrho hh hsmall
    (gg := fun x ↦ ⟪u t x, w1 • (W.edge i).dirX r + w2 • (W.edge i).dirS r⟫) (ZZ := D.pos '' D.walls)
    ((hu.flow_cont t ht).inner continuousOn_const) ?_ hc w1 w2 x0 s0 TT hT pp hpp hin hrim ?_ hK0 ?_
  · rintro x ⟨z, hz, rfl⟩
    simp only [hu.flow_wall t ht z hz, inner_zero_left]
  · rcases hend with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, W.wall i (r, _) hc.1 h2 h3⟩
    · exact Or.inr ⟨h1, W.wall i (r, _) hc.1 h2 h3⟩
  · intro x hx
    have hdiff : DifferentiableAt ℝ (u t) x :=
      ((hu.flow_smooth t ht).contDiffAt (D.isOpen_Om.mem_nhds hx)).differentiableAt one_ne_zero
    refine ⟨hdiff.inner ℝ (differentiableAt_const _), ?_⟩
    rw [fderiv_inner_apply ℝ hdiff (differentiableAt_const _)]
    simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
    refine (abs_inner_deriv_le (u t) x _ (hu.flow_div t ht x hx)).trans ?_
    rw [(W.edge i).norm_dir_sq hc.1, Real.sqrt_mul zero_le_two]
    have h3 : 0 < √(3 : ℝ) := by positivity
    have h23 : √(2 : ℝ) ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : 0 ≤ (w1 ^ 2 + w2 ^ 2) * √(strainSq (u t) x) := by positivity
    calc (w1 ^ 2 + w2 ^ 2) / √3 * (√2 * √(strainSq (u t) x))
        = (w1 ^ 2 + w2 ^ 2) * √(strainSq (u t) x) * (√2 / √3) := by ring
      _ ≤ (w1 ^ 2 + w2 ^ 2) * √(strainSq (u t) x) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one h3).mpr h23) h4
      _ ≤ KK * √(strainSq (u t) x) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hKK (Real.sqrt_nonneg _)

/-- Rims and square edges: the line in the direction `-(1, 1)`. -/
theorem EdgedWalls.flow_lines (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2) (hle : hp ≤ h / 2) {t : ℝ} (ht : 0 < t) {r : ℝ} {p : ℝ × ℝ}
    (hkind : (W.edge i).kind = EdgeKind.rim ∨ (W.edge i).kind = EdgeKind.square)
    (hc : (r, p) ∈ (W.edge i).beyond) (hd : (W.edge i).kind.dist p < hp) :
    ENNReal.ofReal (|⟪u t ((W.edge i).point (r, p)), (1 : ℝ) • (W.edge i).dirX r + (1 : ℝ) • (W.edge i).dirS r⟫| *
        √((W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal 4 * ∫⁻ q in Ioo 0 h,
          (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x)) (r, p.1 - q, p.2 - q) := by
  obtain ⟨hpos, hsq⟩ := (W.edge i).kind.dist_beyond hc.2.1
  simp only at hpos hsq
  have h12 : 0 < p.1 ∧ 0 < p.2 := by
    have := hc.2.1
    rcases hkind with hk | hk <;> rw [hk] at this <;> exact this
  have a1 : p.1 < h / 2 := by nlinarith [h12.1]
  have a2 : p.2 < h / 2 := by nlinarith [h12.2]
  obtain ⟨TT, hT0, hT1, hT2, hT3⟩ : ∃ TT : ℝ, 0 < TT ∧ TT < h / 2 ∧
      (∀ q ∈ Ioo 0 TT, (p.1 - q, p.2 - q) ∈ (W.edge i).kind.fluid) ∧
      (p.1 - TT, p.2 - TT) ∈ (W.edge i).kind.wall := by
    rcases hkind with hk | hk
    · refine ⟨p.2, h12.2, a2, fun q hq ↦ ?_, ?_⟩
      · rw [hk]; exact sub_pos.mpr hq.2
      · rw [hk]; exact sub_self _
    · refine ⟨max p.1 p.2, lt_max_of_lt_left h12.1, max_lt a1 a2, fun q hq ↦ ?_, ?_⟩
      · rw [hk]
        rcases lt_max_iff.mp hq.2 with h3 | h3
        · exact Or.inl (sub_pos.mpr h3)
        · exact Or.inr (sub_pos.mpr h3)
      · rw [hk]
        rcases le_total p.1 p.2 with h3 | h3
        · rw [max_eq_right h3]
          exact Or.inl ⟨sub_self _, sub_nonpos.mpr h3⟩
        · rw [max_eq_left h3]
          exact Or.inr ⟨sub_self _, sub_nonpos.mpr h3⟩
  have hnorm : ∀ q, 0 ≤ q → q ≤ TT → (p.1 - q) ^ 2 + (p.2 - q) ^ 2 < (2 * h) ^ 2 := by
    intro q hq0 hq1
    have b1 : (p.1 - q) ^ 2 < h ^ 2 := sq_lt_sq' (by linarith [h12.1]) (by linarith)
    have b2 : (p.2 - q) ^ 2 < h ^ 2 := sq_lt_sq' (by linarith [h12.2]) (by linarith)
    nlinarith
  have key := W.flow_path i hu hrho hh hsmall ht ((W.edge i).beyond_subset_chart hh hc) (-1) (-1) p.1 p.2 TT hT0
    (fun q ↦ (p.1 - q, p.2 - q)) (fun q ↦ by simp [sub_eq_add_neg])
    (fun q hq ↦ ⟨hc.1, hT2 q hq, hnorm q hq.1.le hq.2.le, by
      have h1 : p.2 < (W.edge i).top r := hc.2.2.2
      have h2 := hq.1
      simp only
      linarith⟩)
    (fun _ q hq ↦ by have := hq.1; simp only; linarith)
    (Or.inl ⟨by simp, hT3, hnorm TT hT0.le le_rfl⟩) (KK := 2) (by norm_num)
  have hin : ⟪u t ((W.edge i).point (r, p)), (-1 : ℝ) • (W.edge i).dirX r + (-1 : ℝ) • (W.edge i).dirS r⟫
      = -⟪u t ((W.edge i).point (r, p)), (1 : ℝ) • (W.edge i).dirX r + (1 : ℝ) • (W.edge i).dirS r⟫ := by
    rw [← inner_neg_right]
    congr 1
    module
  rw [hin, abs_neg, show (2 : ℝ) * 2 = 4 by norm_num] at key
  refine key.trans (mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))) _)

/-- Thin plates: the segments. -/
private theorem EdgedWalls.flow_segments (W : EdgedWalls D rho h) (i : Fin W.num) (hu : IsFlow D u) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho ≤ 1 / 2) (hle : hp ≤ h / 2) {t : ℝ} (ht : 0 < t) {r : ℝ}
    {p : ℝ × ℝ} (hkind : (W.edge i).kind = EdgeKind.plate) (hc : (r, p) ∈ (W.edge i).beyond)
    (hd : (W.edge i).kind.dist p < hp) (hp2 : p.2 ≠ 0) :
    ENNReal.ofReal (|⟪u t ((W.edge i).point (r, p)), (W.edge i).kind.dX p • (W.edge i).dirX r +
        (W.edge i).kind.dS p • (W.edge i).dirS r⟫| * √((W.edge i).vol (r, p)))
      ≤ ENNReal.ofReal (10 * hp) * ∫⁻ tau in Ioo (0 : ℝ) 1,
          (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x)) (r, segPoint gammaPlate tau p) := by
  obtain ⟨g1, g2⟩ := inv_gammaPlate_sq
  have hg := gammaPlate_pos
  obtain ⟨hpos, hsq⟩ := (W.edge i).kind.dist_beyond hc.2.1
  simp only at hpos hsq
  have hp1 : 0 < p.1 := (W.edge i).kind.fst_pos hc.2.1
  have hdX : (W.edge i).kind.dX p = p.1 / gammaPlate ^ 2 / (W.edge i).kind.dist p := by rw [hkind]; rfl
  have hdS : (W.edge i).kind.dS p = p.2 / (W.edge i).kind.dist p := by rw [hkind]; rfl
  have hdsq : (W.edge i).kind.dist p ^ 2 = p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2 := by
    rw [hkind]
    exact sq_sqrt (by positivity)
  set dd := (W.edge i).kind.dist p with hdd
  have hKK : (p.1 / gammaPlate ^ 2) ^ 2 + p.2 ^ 2 ≤ 5 * dd ^ 2 := by
    have h1 : (p.1 / gammaPlate ^ 2) ^ 2 = p.1 ^ 2 / gammaPlate ^ 2 * (1 / gammaPlate ^ 2) := by ring
    have h2 : 0 ≤ p.1 ^ 2 / gammaPlate ^ 2 := by positivity
    rw [h1, hdsq]
    nlinarith [sq_nonneg p.2]
  have hsq0 := segPoint_sq_le (p := p) (tau := 0) le_rfl zero_le_one
  have key := W.flow_path i hu hrho hh hsmall ht ((W.edge i).beyond_subset_chart hh hc) (p.1 / gammaPlate ^ 2) p.2
    (p.1 * (1 - 1 / gammaPlate ^ 2)) 0 1 one_pos (fun tau ↦ segPoint gammaPlate tau p)
    (fun tau ↦ by unfold segPoint; ext <;> simp only <;> ring)
    (fun tau htau ↦ (W.edge i).segPoint_mem hle hc hd hp2 htau)
    (fun hrim ↦ by rw [hkind] at hrim; cases hrim)
    (Or.inr ⟨by simp [segPoint], by
      rw [hkind]
      refine ⟨by simp [segPoint], ?_⟩
      change p.1 * (1 - (1 - 0) / gammaPlate ^ 2) ≤ 0
      rw [sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hp1.le (by linarith), by nlinarith⟩) hKK
  have hv : (p.1 / gammaPlate ^ 2 / dd) • (W.edge i).dirX r + (p.2 / dd) • (W.edge i).dirS r
      = dd⁻¹ • ((p.1 / gammaPlate ^ 2) • (W.edge i).dirX r + p.2 • (W.edge i).dirS r) := by module
  rw [hdX, hdS, hv, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_assoc,
    ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  refine (mul_le_mul_right key _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h5 : dd⁻¹ * (2 * (5 * dd ^ 2)) = 10 * dd := by
    field_simp
    ring
  rw [h5]
  linarith

/-- The integral over the part beyond an edge, in the coordinates of the edge. -/
theorem EdgedWalls.lintegral_part_le (W : EdgedWalls D rho h) (i : Fin W.num) (hrho : 0 ≤ rho)
    (hh : 0 < h) (hsmall : 2 * h * rho < 1) (F : E3 → ℝ≥0∞) (Bnd : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hBnd : ∀ c ∈ (W.edge i).part hp, c.2.2 ≠ 0 →
      DifferentiableAt ℝ (W.delta hrho hh (fun _ ↦ hsmall)) ((W.edge i).point c) →
      F ((W.edge i).point c) * ENNReal.ofReal ((W.edge i).vol c) ≤ Bnd c) :
    ∫⁻ x in (W.edge i).point '' (W.edge i).part hp, F x ≤ ∫⁻ c, Bnd c := by
  set e := W.edge i
  set del := W.delta hrho hh (fun _ ↦ hsmall)
  obtain ⟨Cl, hCl⟩ := W.delta_lipschitz hrho hh (fun _ ↦ hsmall)
  have hdiff : ∀ᵐ x : E3, DifferentiableAt ℝ del x := hCl.ae_differentiableAt
  have hae : ∫⁻ x in e.point '' e.part hp, F x
      = ∫⁻ x in e.point '' e.part hp, {x | DifferentiableAt ℝ del x}.indicator F x := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hdiff] with x hx
    rw [indicator_of_mem (show x ∈ {x | DifferentiableAt ℝ del x} from hx)]
  rw [hae, (e.lintegral_image hrho hh hsmall (W.injective hrho hh (fun _ ↦ hsmall) i) (e.part hp) (e.measurableSet_part hp)
    (e.part_subset_chart hh hp) _).2]
  calc _ ≤ ∫⁻ c in e.part hp, Bnd c := by
        refine setLIntegral_mono_ae' (e.measurableSet_part hp) ?_
        filter_upwards [ae_snd_ne_zero] with c hc2 hc
        by_cases hx : DifferentiableAt ℝ del (e.point c)
        · rw [indicator_of_mem (show e.point c ∈ {x | DifferentiableAt ℝ del x} from hx)]
          exact hBnd c hc hc2 hx
        · rw [indicator_of_notMem (show e.point c ∉ {x | DifferentiableAt ℝ del x} from hx)]
          simp
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Steps 3 (ii) and (iii) at once: `PI` is the integral along the lines or the segments. -/
private theorem EdgedWalls.flow_edge_aux (W : EdgedWalls D rho h) (i : Fin W.num)
    (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 2 * h * rho ≤ 1 / 2) (hp0 : 0 < hp) (hle : hp ≤ h / 2) {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    {t : ℝ} (ht : 0 < t) (PI : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hpoint : ∀ c ∈ (W.edge i).part hp, c.2.2 ≠ 0 →
      ENNReal.ofReal (|⟪u t ((W.edge i).point c), (W.edge i).kind.dX c.2 • (W.edge i).dirX c.1 +
        (W.edge i).kind.dS c.2 • (W.edge i).dirS c.1⟫| * √((W.edge i).vol c)) ≤ ENNReal.ofReal C1 * PI c)
    (hplane : ∀ Hw : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable Hw → (∀ c, ¬ 0 < c.2.1 → Hw c = 0) →
      ∫⁻ c, Hw c * PI c ≤ ENNReal.ofReal C2 * (∫⁻ c, Hw c ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ c, (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x)) c ^ 2) ^ (1 / 2 : ℝ)) :
    ∫⁻ x in (W.edge i).point '' (W.edge i).part hp,
        ENNReal.ofReal |T t x * ⟪u t x, gradient (trial k rho hp (W.delta hrho hh (fun _ ↦ by linarith))) x⟫|
      ≤ ENNReal.ofReal (k / Gam k rho hp * C1 * C2 * (2 * (5 * hp) * segConst)) *
        ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) *
        ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x) := by
  have hS := Gam_pos k rho hp hk hrho hp0
  have hseg := segConst_nonneg
  have hsm : 2 * h * rho < 1 := by linarith
  have hsm2 : 2 * hp * rho < 1 := by nlinarith
  have hle' : hp ≤ h := by linarith
  set e := W.edge i with he
  set del := W.delta hrho hh (fun _ ↦ hsm) with hdel
  have hcont : ContinuousOn (fun x ↦ |T t x|) D.Om := ((hW.temp_cont t ht).mono subset_union_left).abs
  have hHw := e.measurable_dens_of_continuousOn (e.measurableSet_part hp) (e.part_subset_chart hh hp) (W.fluid i) hcont
  have hzero : ∀ c, ¬ 0 < c.2.1 → e.dens (e.part hp) (fun x ↦ |T t x|) c = 0 := fun c hc ↦
    indicator_of_notMem (fun h1 ↦ hc (e.kind.fst_pos h1.1.2.1)) _
  have hsq : ∀ x, √(strainSq (u t) x) ^ 2 = strainSq (u t) x := fun x ↦ sq_sqrt (strainSq_nonneg _ x)
  have hnorm := e.dens_norm_le hrho hh hsm (W.injective hrho hh (fun _ ↦ hsm) i) (W.fluid i) (MM := fun x ↦ √(strainSq (u t) x))
    (fun x ↦ Real.sqrt_nonneg _) (by simpa only [hsq] using hW.regular.strain_sq t ht)
  simp only [hsq] at hnorm
  have htemp := W.temp_edge i hW hrho hh hsmall hp0 hle ht
  rw [← he] at htemp
  refine (W.lintegral_part_le i hrho hh hsm _ (fun c ↦ ENNReal.ofReal (k / Gam k rho hp * C1) *
    (e.dens (e.part hp) (fun x ↦ |T t x|) c * PI c)) ?_).trans ?_
  · intro c hc hc2 hd
    have hv := e.vol_pos hrho hh hsm (e.part_subset_chart hh hp hc)
    have hcp : c ∈ ((W.shrink hle' hp0).edge i).beyond := (e.shrink_beyond hle' c).2 hc
    have hbey_sh : ∀ c' ∈ ((W.shrink hle' hp0).edge i).beyond,
        del (((W.shrink hle' hp0).edge i).point c') = ((W.shrink hle' hp0).edge i).kind.dist c'.2 := fun c' hc' ↦
      W.delta_beyond hrho hh (fun _ ↦ hsm) i c' ((e.shrink_beyond hle' c').1 hc').1
    have hgrad : gradient (trial k rho hp del) (e.point c) = -(prof k rho (e.kind.dist c.2) / Gam k rho hp) •
        (e.kind.dX c.2 • e.dirX c.1 + e.kind.dS c.2 • e.dirS c.1) :=
      (W.shrink hle' hp0).gradient_trial_of i hk hrho hp0 hsm2 hbey_sh hcp hd
    have hdpos := (e.kind.dist_beyond hc.1.2.1).1
    have hpr := prof_pos k rho _ hk hrho hdpos.le
    have hpr1 : prof k rho (e.kind.dist c.2) ≤ k := prof_le hk hrho hdpos.le
    have h1 := hpoint c hc hc2
    set zz := ⟪u t (e.point c), e.kind.dX c.2 • e.dirX c.1 + e.kind.dS c.2 • e.dirS c.1⟫ with hzz
    have h2 : |T t (e.point c) * ⟪u t (e.point c), gradient (trial k rho hp del) (e.point c)⟫| * e.vol c
        ≤ (|T t (e.point c)| * √(e.vol c)) * (k / Gam k rho hp * (|zz| * √(e.vol c))) := by
      rw [hgrad, real_inner_smul_right, ← hzz, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hpr hS)]
      calc _ = |T t (e.point c)| * (prof k rho (e.kind.dist c.2) / Gam k rho hp * |zz|) *
            (√(e.vol c) * √(e.vol c)) := by rw [Real.mul_self_sqrt hv.le]
        _ ≤ |T t (e.point c)| * (k / Gam k rho hp * |zz|) * (√(e.vol c) * √(e.vol c)) := by gcongr
        _ = _ := by ring
    calc _ = ENNReal.ofReal (|T t (e.point c) *
            ⟪u t (e.point c), gradient (trial k rho hp del) (e.point c)⟫| * e.vol c) :=
          (ENNReal.ofReal_mul (abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal (|T t (e.point c)| * √(e.vol c)) *
            (ENNReal.ofReal (k / Gam k rho hp) * ENNReal.ofReal (|zz| * √(e.vol c))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h2
      _ ≤ ENNReal.ofReal (|T t (e.point c)| * √(e.vol c)) *
            (ENNReal.ofReal (k / Gam k rho hp) * (ENNReal.ofReal C1 * PI c)) := by gcongr
      _ = _ := by
          have h3 : e.dens (e.part hp) (fun x ↦ |T t x|) c = ENNReal.ofReal (|T t (e.point c)| * √(e.vol c)) :=
            indicator_of_mem hc _
          rw [h3, ENNReal.ofReal_mul (show 0 ≤ k / Gam k rho hp by positivity)]
          ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (k / Gam k rho hp * C1) * (ENNReal.ofReal C2 *
            (ENNReal.ofReal (2 * (5 * hp) * segConst) * ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2)) *
            ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x)) := by
          refine mul_le_mul_right ((hplane _ hHw hzero).trans ?_) _
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (show 0 ≤ k / Gam k rho hp * C1 * C2 by positivity),
            ENNReal.ofReal_mul (show 0 ≤ k / Gam k rho hp * C1 by positivity)]
          simp only [mul_assoc]

/-- Step 3 beyond one edge. -/
theorem EdgedWalls.flow_edge_zero (W : EdgedWalls D rho h) (i : Fin W.num)
    (hW : IsHeatFlowWith D alpha u In (fun _ _ ↦ 0) T) (hk : 0 < k) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 2 * h * rho ≤ 1 / 2) (hp0 : 0 < hp) (hle : hp ≤ h / 2) :
    ∃ CC : ℝ, 0 ≤ CC ∧ ∀ t > 0, ∫⁻ x in (W.edge i).point '' (W.edge i).part hp,
        ENNReal.ofReal |T t x * ⟪u t x, gradient (trial k rho hp (W.delta hrho hh (fun _ ↦ by linarith))) x⟫|
      ≤ ENNReal.ofReal CC * ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) *
        ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x) := by
  have hS := Gam_pos k rho hp hk hrho hp0
  have hseg := segConst_nonneg
  have hmeas : ∀ t, Measurable ((W.edge i).dens (W.edge i).chart fun x ↦ √(strainSq (u t) x)) := fun t ↦
    (W.edge i).measurable_dens (W.edge i).measurableSet_chart subset_rfl (strainSq_measurable (u t)).sqrt
  have hlines : (W.edge i).kind = EdgeKind.rim ∨ (W.edge i).kind = EdgeKind.square →
      ∀ t > 0, ∫⁻ x in (W.edge i).point '' (W.edge i).part hp,
        ENNReal.ofReal |T t x * ⟪u t x, gradient (trial k rho hp (W.delta hrho hh (fun _ ↦ by linarith))) x⟫|
      ≤ ENNReal.ofReal (k / Gam k rho hp * 4 * h * (2 * (5 * hp) * segConst)) *
        ENNReal.ofReal √(∫ x in D.Om, ‖gradient (T t) x‖ ^ 2) *
        ENNReal.ofReal √(∫ x in D.Om, strainSq (u t) x) := by
    intro hkind t ht
    refine W.flow_edge_aux i hW hk hrho hh hsmall hp0 hle (by norm_num) hh.le ht (fun c ↦ ∫⁻ q in Ioo 0 h,
      (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x)) (c.1, c.2.1 - q, c.2.2 - q)) ?_
      fun Hw hHw _ ↦ lintegral_lines_le h hHw (hmeas t)
    intro c hc _
    have hdX : (W.edge i).kind.dX c.2 = 1 := by rcases hkind with h1 | h1 <;> rw [h1] <;> rfl
    have hdS : (W.edge i).kind.dS c.2 = 1 := by rcases hkind with h1 | h1 <;> rw [h1] <;> rfl
    rw [hdX, hdS]
    exact W.flow_lines i hW.toIsFlow hrho hh hsmall hle ht (r := c.1) (p := c.2) hkind hc.1 hc.2
  rcases hkind : (W.edge i).kind with _ | _ | _
  · exact ⟨_, by positivity, hlines (Or.inl hkind)⟩
  · exact ⟨_, by positivity, hlines (Or.inr hkind)⟩
  · refine ⟨k / Gam k rho hp * (10 * hp) * segConst * (2 * (5 * hp) * segConst), by positivity, fun t ht ↦ ?_⟩
    exact W.flow_edge_aux i hW hk hrho hh hsmall hp0 hle (by positivity) hseg ht
      (fun c ↦ ∫⁻ tau in Ioo (0 : ℝ) 1, (W.edge i).dens (W.edge i).chart (fun x ↦ √(strainSq (u t) x))
        (c.1, segPoint gammaPlate tau c.2))
      (fun c hc hc2 ↦ W.flow_segments i hW.toIsFlow hrho hh hsmall hle ht (r := c.1) (p := c.2) hkind hc.1 hc.2 hc2)
      fun Hw hHw hzero ↦ lintegral_segments_le hHw (hmeas t) hzero

end HeatLimit
