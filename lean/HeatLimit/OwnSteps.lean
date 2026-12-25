-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.OwnStepsArc
public import HeatLimit.OwnStepsInj
public import HeatLimit.OwnStepsLip

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- The supremum of a family of functions with a common Lipschitz constant that is bounded above at each point. -/
private theorem exists_sup_aux {X : Type*} {ι : Type*} [PseudoMetricSpace X] [_root_.Nonempty ι]
    (F : ι → X → ℝ) (K : ℝ≥0) (B : X → ℝ) (hB : ∀ o x, F o x ≤ B x)
    (hF : ∀ o x y, F o x ≤ F o y + (K : ℝ) * dist x y) :
    ∃ delta : X → ℝ, LipschitzWith K delta ∧ (∀ o x, F o x ≤ delta x) ∧
      ∀ x c, (∀ o, F o x ≤ c) → delta x ≤ c := by
  have hbdd : ∀ x, BddAbove (Set.range fun o => F o x) := by
    intro x
    refine ⟨B x, ?_⟩
    rintro _ ⟨o, rfl⟩
    exact hB o x
  refine ⟨fun x => ⨆ o, F o x, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_le_add_mul K ?_
    intro x y
    show (⨆ o, F o x) ≤ (⨆ o, F o y) + (K : ℝ) * dist x y
    refine ciSup_le fun o => ?_
    have h1 : F o y ≤ ⨆ o, F o y := le_ciSup (hbdd y) o
    have h2 := hF o x y
    linarith
  · intro o x
    exact le_ciSup (hbdd x) o
  · intro x c hc
    exact ciSup_le hc

/-- The same for the supremum of one function `d` and a family `G`, which may be empty. -/
private theorem exists_sup_base {X : Type*} {κ : Type*} [PseudoMetricSpace X]
    (d : X → ℝ) (G : κ → X → ℝ) (K : ℝ≥0) (b : ℝ)
    (hd : ∀ x y, d x ≤ d y + (K : ℝ) * dist x y)
    (hG : ∀ p x y, G p x ≤ G p y + (K : ℝ) * dist x y)
    (hGb : ∀ p x, G p x ≤ b) :
    ∃ delta : X → ℝ, LipschitzWith K delta ∧ (∀ x, d x ≤ delta x) ∧ (∀ p x, G p x ≤ delta x) ∧
      ∀ x c, d x ≤ c → (∀ p, G p x ≤ c) → delta x ≤ c := by
  let F : Option κ → X → ℝ := fun o x =>
    match o with
    | none => d x
    | some p => G p x
  have hB : ∀ o x, F o x ≤ max (d x) b := by
    intro o x
    cases o with
    | none => exact le_max_left (d x) b
    | some p => exact (hGb p x).trans (le_max_right (d x) b)
  have hF : ∀ o x y, F o x ≤ F o y + (K : ℝ) * dist x y := by
    intro o x y
    cases o with
    | none => exact hd x y
    | some p => exact hG p x y
  obtain ⟨delta, hL, hge, hub⟩ := exists_sup_aux F K (fun x => max (d x) b) hB hF
  refine ⟨delta, hL, fun x => hge none x, fun p x => hge (some p) x, ?_⟩
  intro x c h1 h2
  refine hub x c ?_
  intro o
  cases o with
  | none => exact h1
  | some p => exact h2 p

/-- Gluing in any metric space: `dd` is the distance from the heated wall, `Fl` the fluid, `EE i`
the region beyond the edge `i`, and `ff i` the function `d` there. If `ff i` is not smaller than `dd`, has a Lipschitz
constant on `EE i`, and fits to `dd` at the border inside the fluid, then there is one Lipschitz function in space that
is `ff i` on `EE i` and `dd` in the rest of the fluid. -/
theorem exists_glued {X : Type*} [PseudoMetricSpace X] {num : ℕ} (dd : X → ℝ) (Fl : Set X) (EE : Fin num → Set X)
    (ff : Fin num → X → ℝ) {C h eta : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (heta : 0 < eta) (hdd : LipschitzWith 1 dd)
    (hdd0 : ∀ x, 0 ≤ dd x) (hlip : ∀ i, ∀ q ∈ EE i, ∀ q' ∈ EE i, |ff i q - ff i q'| ≤ C * dist q q')
    (hle : ∀ i, ∀ q ∈ EE i, dd q ≤ ff i q) (hbound : ∀ i, ∀ q ∈ EE i, ff i q ≤ h)
    (hfit : ∀ i, ∀ q ∈ EE i, ∀ x ∈ Fl, x ∉ EE i → dist x q < eta → ff i q ≤ dd x + C * dist x q)
    (hsep : ∀ i j, i ≠ j → ∀ q ∈ EE i, ∀ q' ∈ EE j, eta ≤ dist q q') :
    ∃ delta : X → ℝ, (∃ K, LipschitzWith K delta) ∧ (∀ x, dd x ≤ delta x) ∧
      (∀ i, ∀ q ∈ EE i, delta q = ff i q) ∧ ∀ x ∈ Fl, (∀ i, x ∉ EE i) → delta x = dd x := by
  obtain ⟨M, hM1, hMC, hMh⟩ : ∃ M : ℝ, 1 ≤ M ∧ C ≤ M ∧ h ≤ M * eta := by
    refine ⟨max 1 (max C (h / eta)), le_max_left _ _,
      (le_max_left C (h / eta)).trans (le_max_right _ _), ?_⟩
    have h3 : h / eta ≤ max 1 (max C (h / eta)) :=
      (le_max_right C (h / eta)).trans (le_max_right _ _)
    exact (div_le_iff₀ heta).mp h3
  obtain ⟨K, hK1, hKC, hKh⟩ : ∃ K : ℝ≥0, 1 ≤ (K : ℝ) ∧ C ≤ (K : ℝ) ∧ h ≤ (K : ℝ) * eta := by
    have hM0 : 0 ≤ M := by linarith
    refine ⟨Real.toNNReal M, ?_⟩
    rw [Real.coe_toNNReal M hM0]
    exact ⟨hM1, hMC, hMh⟩
  have hK0 : 0 ≤ (K : ℝ) := by linarith
  -- far from `q` the cone below `ff i q` is not positive
  have hfar : ∀ i, ∀ q ∈ EE i, ∀ x, eta ≤ dist x q → ff i q - (K : ℝ) * dist x q ≤ 0 := by
    intro i q hq x hx
    have h1 := hbound i q hq
    have h2 : (K : ℝ) * eta ≤ (K : ℝ) * dist x q := mul_le_mul_of_nonneg_left hx hK0
    linarith
  have hd' : ∀ x y, dd x ≤ dd y + (K : ℝ) * dist x y := by
    intro x y
    have h1 := hdd.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : 1 * dist x y ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right hK1 dist_nonneg
    rw [one_mul] at h3
    linarith
  have hGl : ∀ (p : Sigma fun i : Fin num => {q : X // q ∈ EE i}) (x y : X),
      ff p.1 p.2.1 - (K : ℝ) * dist x p.2.1
        ≤ ff p.1 p.2.1 - (K : ℝ) * dist y p.2.1 + (K : ℝ) * dist x y := by
    intro p x y
    have h1 : dist y p.2.1 ≤ dist x y + dist x p.2.1 := dist_triangle_left y p.2.1 x
    have h2 := mul_le_mul_of_nonneg_left h1 hK0
    rw [mul_add] at h2
    linarith
  have hGb : ∀ (p : Sigma fun i : Fin num => {q : X // q ∈ EE i}) (x : X),
      ff p.1 p.2.1 - (K : ℝ) * dist x p.2.1 ≤ h := by
    intro p x
    have h1 := hbound p.1 p.2.1 p.2.2
    have h2 : 0 ≤ (K : ℝ) * dist x p.2.1 := mul_nonneg hK0 dist_nonneg
    linarith
  obtain ⟨delta, hL, hge, hG, hub⟩ := exists_sup_base dd
    (fun (p : Sigma fun i : Fin num => {q : X // q ∈ EE i}) (x : X) =>
      ff p.1 p.2.1 - (K : ℝ) * dist x p.2.1) K h hd' hGl hGb
  refine ⟨delta, ⟨K, hL⟩, hge, ?_, ?_⟩
  · intro i q hq
    refine le_antisymm (hub q _ (hle i q hq) ?_) ?_
    · rintro ⟨j, q', hq'⟩
      show ff j q' - (K : ℝ) * dist q q' ≤ ff i q
      by_cases hij : i = j
      · subst hij
        have h1 := (abs_le.mp (hlip _ q' hq' q hq)).2
        rw [dist_comm q' q] at h1
        have h2 : C * dist q q' ≤ (K : ℝ) * dist q q' :=
          mul_le_mul_of_nonneg_right hKC dist_nonneg
        linarith
      · have h1 := hfar j q' hq' q (hsep i j hij q hq q' hq')
        have h2 := hdd0 q
        have h3 := hle i q hq
        linarith
    · have h1 : ff i q - (K : ℝ) * dist q q ≤ delta q := hG ⟨i, ⟨q, hq⟩⟩ q
      rw [dist_self, mul_zero, sub_zero] at h1
      exact h1
  · intro x hx hnot
    refine le_antisymm (hub x _ le_rfl ?_) (hge x)
    rintro ⟨j, q, hq⟩
    show ff j q - (K : ℝ) * dist x q ≤ dd x
    by_cases hlt : dist x q < eta
    · have h1 := hfit j q hq x hx (hnot j) hlt
      have h2 : C * dist x q ≤ (K : ℝ) * dist x q :=
        mul_le_mul_of_nonneg_right hKC dist_nonneg
      linarith
    · have h1 := hfar j q hq x (not_lt.mp hlt)
      have h2 := hdd0 x
      linarith

/-! ### Edge injectivity and glued `delta` for `EdgedWalls` -/

private theorem gammaPlate_pos' : 0 < gammaPlate := by unfold gammaPlate; norm_num
private theorem gammaPlate_lt_one' : gammaPlate < 1 := by unfold gammaPlate; norm_num

private theorem EdgeKind.dist_beyond' (kap : EdgeKind) {p : ℝ × ℝ} (hp : p ∈ kap.beyond) :
    0 < kap.dist p ∧ p.1 ^ 2 + p.2 ^ 2 ≤ kap.dist p ^ 2 := by
  cases kap
  · obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp
    exact ⟨by change 0 < p.2 + p.1; positivity, by change p.1 ^ 2 + p.2 ^ 2 ≤ (p.2 + p.1) ^ 2; nlinarith⟩
  · obtain ⟨h1, h2⟩ : 0 < p.1 ∧ 0 < p.2 := hp
    exact ⟨by change 0 < p.2 + p.1; positivity, by change p.1 ^ 2 + p.2 ^ 2 ≤ (p.2 + p.1) ^ 2; nlinarith⟩
  · have h1 : 0 < p.1 := hp
    have hg := gammaPlate_pos'
    have hg2 : gammaPlate ^ 2 ≤ 1 := by nlinarith [gammaPlate_lt_one']
    change 0 < √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ∧ p.1 ^ 2 + p.2 ^ 2 ≤ √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    have hle : p.1 ^ 2 ≤ p.1 ^ 2 / gammaPlate ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg p.1]
    linarith

private theorem Edge.point_dist_base {D : Device} {rho h : ℝ} (e : Edge D rho h) {c : ℝ × ℝ × ℝ}
    (hr : c.1 ∈ e.places) : dist (e.point c) (e.base c.1) = √(c.2.1 ^ 2 + c.2.2 ^ 2) := by
  have hf := e.frame c.1 hr
  have hx : ‖e.dirX c.1‖ = 1 := hf.1 1
  have hs : ‖e.dirS c.1‖ = 1 := hf.1 2
  have ho : ⟪e.dirX c.1, e.dirS c.1⟫ = 0 := hf.2 (show (1 : Fin 3) ≠ 2 by decide)
  have hsub : e.point c - e.base c.1 = c.2.1 • e.dirX c.1 + c.2.2 • e.dirS c.1 := by
    change e.base c.1 + c.2.1 • e.dirX c.1 + c.2.2 • e.dirS c.1 - e.base c.1 = _
    abel
  rw [dist_eq_norm, hsub]
  have hsq : ‖c.2.1 • e.dirX c.1 + c.2.2 • e.dirS c.1‖ ^ 2 = c.2.1 ^ 2 + c.2.2 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hx, hs, ho, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem Edge.cut_lipschitz {D : Device} {rho h : ℝ} (e : Edge D rho h) (r r' : ℝ) :
    |e.cut r - e.cut r'| ≤ |r - r'| := by
  have hmin : ∀ a b c d : ℝ, |min a b - min c d| ≤ max |a - c| |b - d| := fun a b c d ↦ by
    have h1 := le_max_left |a - c| |b - d|
    have h2 := le_max_right |a - c| |b - d|
    have h3 := abs_le.1 (le_refl |a - c|)
    have h4 := abs_le.1 (le_refl |b - d|)
    rw [abs_le]
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [min_eq_left hab, min_eq_left hcd]; constructor <;> linarith
    · rw [min_eq_left hab, min_eq_right hcd]; constructor <;> linarith
    · rw [min_eq_right hab, min_eq_left hcd]; constructor <;> linarith
    · rw [min_eq_right hab, min_eq_right hcd]; constructor <;> linarith
  unfold Edge.cut
  have h1 := hmin h (min (if e.startHeated then r else h) (if e.endHeated then e.length - r else h))
    h (min (if e.startHeated then r' else h) (if e.endHeated then e.length - r' else h))
  have h2 := hmin (if e.startHeated then r else h) (if e.endHeated then e.length - r else h)
    (if e.startHeated then r' else h) (if e.endHeated then e.length - r' else h)
  refine h1.trans (max_le (by simp [abs_nonneg]) (h2.trans (max_le ?_ ?_)))
  · cases e.startHeated <;> simp [abs_nonneg]
  · cases e.endHeated
    · simp [abs_nonneg]
    · simp only [↓reduceIte]; rw [show e.length - r - (e.length - r') = -(r - r') by ring, abs_neg]

/-- Step (a): the coordinates of every edge in `EdgedWalls` are one-to-one up to the distance `2 h`,
proved from `Edge.Alone`, `Edge.ClosedAlone` or `Edge.Duct`. -/
theorem EdgedWalls.injective {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) (i : Fin W.num) : InjOn (W.edge i).point (W.edge i).chart := by
  have hnum : 0 < W.num := Nat.pos_of_ne_zero fun h0 ↦ by have := i.2; omega
  have hR := hsmall hnum
  rcases W.geom i with hA | ⟨hC, -, -⟩ | ⟨hD, -, -⟩
  · exact (W.edge i).injOn_of_alone hA hrho hh hR
  · exact (W.edge i).injOn_of_closedAlone hC hrho hh hR
  · exact (W.edge i).injOn_of_duct hD

/-- From the `4 h` separation of different edges, their `2 h` coordinate charts are disjoint. -/
theorem EdgedWalls.separate_charts {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hh : 0 < h)
    {i j : Fin W.num} (hij : i ≠ j) :
    Disjoint ((W.edge i).point '' (W.edge i).chart) ((W.edge j).point '' (W.edge j).chart) := by
  rw [Set.disjoint_left]
  rintro x ⟨c, hc, rfl⟩ ⟨c', hc', hpt⟩
  have h1 : dist ((W.edge i).point c) ((W.edge i).base c.1) < 2 * h := by
    rw [(W.edge i).point_dist_base hc.1]
    exact (Real.sqrt_lt' (by linarith)).2 hc.2.2.1
  have h2 : dist ((W.edge j).point c') ((W.edge j).base c'.1) < 2 * h := by
    rw [(W.edge j).point_dist_base hc'.1]
    exact (Real.sqrt_lt' (by linarith)).2 hc'.2.2.1
  have h3 := W.separate i j hij c.1 hc.1 c'.1 hc'.1
  have h4 := dist_triangle_left ((W.edge i).base c.1) ((W.edge j).base c'.1) ((W.edge i).point c)
  rw [hpt] at h2
  linarith [dist_comm ((W.edge i).base c.1) ((W.edge i).point c),
    dist_comm ((W.edge j).base c'.1) ((W.edge i).point c)]

/-- Step (b): existence of the glued Lipschitz function `delta` in space that agrees with the height on normals,
with `d` beyond each edge, is at least `h` on cold walls and openings, and covers the fluid where `delta < h`. -/
theorem EdgedWalls.exists_delta {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∃ delta : E3 → ℝ,
      (∃ C, LipschitzWith C delta) ∧
      (∀ x, Metric.infDist x D.heatedPlace ≤ delta x) ∧
      (∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), delta (D.pos y - s • D.normal y) = s) ∧
      (∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), delta x ≤ dist x (D.pos y)) ∧
      (∀ i, ∀ c ∈ (W.edge i).beyond, delta ((W.edge i).point c) = (W.edge i).kind.dist c.2) ∧
      (∀ z ∈ D.Cold ∪ D.Op, h ≤ delta (D.pos z)) ∧
      (∀ᵐ x ∂volume.restrict D.Om, delta x < h → x ∈ W.near ∨ ∃ i, x ∈ (W.edge i).point '' (W.edge i).beyond) := by
  let dd : E3 → ℝ := fun x ↦ Metric.infDist x D.heatedPlace
  by_cases hnum : W.num = 0
  · refine ⟨dd, ⟨1, Metric.lipschitz_infDist_pt _⟩, fun _ ↦ le_rfl, W.dist_eq,
      fun y hy _ _ ↦ Eventually.of_forall fun _ ↦ Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy),
      fun i ↦ absurd i.isLt (by omega), W.apart, ?_⟩
    filter_upwards [W.covered] with x hx hlt
    rcases hx hlt with h1 | ⟨i, _⟩
    · exact Or.inl h1
    · exact absurd i.isLt (by omega)
  have hnum_pos : 0 < W.num := Nat.pos_of_ne_zero hnum
  have hR : 2 * h * rho < 1 := hsmall hnum_pos
  have hinj : ∀ i, InjOn (W.edge i).point (W.edge i).chart := W.injective hrho hh hsmall
  let B : Fin W.num → Set (ℝ × ℝ × ℝ) := fun i ↦
    {c | c.1 ∈ (W.edge i).places ∧ c.2 ∈ (W.edge i).kind.beyond ∧
      c.2.1 ^ 2 + c.2.2 ^ 2 ≤ h ^ 2 ∧ c.2.2 < (W.edge i).top c.1}
  have hB_chart : ∀ i, B i ⊆ (W.edge i).chart := by
    intro i c hc
    refine ⟨hc.1, ?_, by nlinarith [hc.2.2.1], hc.2.2.2⟩
    cases hk : (W.edge i).kind
    · have h2 := hc.2.1; rw [hk] at h2; exact h2.2
    · have h2 := hc.2.1; rw [hk] at h2; exact Or.inl h2.1
    · have h2 := hc.2.1; rw [hk] at h2; exact Or.inl h2
  have hB_inner : ∀ i, B i ⊆ (W.edge i).inner := by
    intro i c hc
    refine ⟨hc.1, (hB_chart i hc).2.1, by nlinarith [hc.2.2.1], hc.2.2.2⟩
  have hbey_B : ∀ i, (W.edge i).beyond ⊆ B i := by
    intro i c hc
    obtain ⟨hpos, hsq⟩ := (W.edge i).kind.dist_beyond' hc.2.1
    have hlt : (W.edge i).kind.dist c.2 < h := hc.2.2.1.trans_le (min_le_left _ _)
    exact ⟨hc.1, hc.2.1, hsq.trans (by nlinarith), hc.2.2.2⟩
  let EE : Fin W.num → Set E3 := fun i ↦ (W.edge i).point '' B i
  classical
  let ff : Fin W.num → E3 → ℝ := fun i q ↦
    if hq : q ∈ EE i then min ((W.edge i).kind.dist hq.choose.2) ((W.edge i).cut hq.choose.1) else 0
  have hff_eq : ∀ i, ∀ c ∈ B i, ff i ((W.edge i).point c) = min ((W.edge i).kind.dist c.2) ((W.edge i).cut c.1) := by
    intro i c hc
    have hmem : (W.edge i).point c ∈ EE i := ⟨c, hc, rfl⟩
    have hff1 : ff i ((W.edge i).point c) =
        min ((W.edge i).kind.dist hmem.choose.2) ((W.edge i).cut hmem.choose.1) := by
      simp only [ff, hmem, ↓reduceDIte]
    rw [hff1, hinj i (hB_chart i hmem.choose_spec.1) (hB_chart i hc) hmem.choose_spec.2]
  -- Lipschitz constants for `min (planar c.2) (cut c.1)` on `(W.edge i).inner`
  have hlip_i : ∀ i : Fin W.num, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ c ∈ (W.edge i).inner, ∀ c' ∈ (W.edge i).inner,
      |min ((W.edge i).kind.planar c.2) ((W.edge i).cut c.1) -
        min ((W.edge i).kind.planar c'.2) ((W.edge i).cut c'.1)| ≤
        Ci * dist ((W.edge i).point c) ((W.edge i).point c') := by
    intro i
    have hmin_le : ∀ a b c d M : ℝ, |a - c| ≤ M → |b - d| ≤ M → |min a b - min c d| ≤ M := fun a b c d M h1 h2 ↦ by
      rw [abs_le] at h1 h2 ⊢
      rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
      · rw [min_eq_left hab, min_eq_left hcd]; constructor <;> linarith
      · rw [min_eq_left hab, min_eq_right hcd]; constructor <;> linarith
      · rw [min_eq_right hab, min_eq_left hcd]; constructor <;> linarith
      · rw [min_eq_right hab, min_eq_right hcd]; constructor <;> linarith
    rcases W.geom i with hA | ⟨hC, hs0, he0⟩ | ⟨hD, hs0, he0⟩
    · obtain ⟨Ci, hCi0, hCi⟩ := (W.edge i).lipschitz_of_alone hA hrho hh hR
      refine ⟨Ci, hCi0, fun c hc c' hc' ↦ ?_⟩
      obtain ⟨k1, k2⟩ := hCi c hc c' hc'
      exact hmin_le _ _ _ _ _ k1 (((W.edge i).cut_lipschitz c.1 c'.1).trans k2)
    · obtain ⟨Ci, hCi0, hCi⟩ := (W.edge i).lipschitz_of_closedAlone hC hrho hh hR
      refine ⟨Ci, hCi0, fun c hc c' hc' ↦ ?_⟩
      have hcut : ∀ r, (W.edge i).cut r = h := fun r ↦ by simp [Edge.cut, hs0, he0]
      rw [hcut, hcut]
      exact hmin_le _ _ _ _ _ (hCi c hc c' hc') (by rw [sub_self, abs_zero]; exact mul_nonneg hCi0 dist_nonneg)
    · obtain ⟨Ci, hCi0, hCi⟩ := (W.edge i).lipschitz_of_duct hD
      refine ⟨Ci, hCi0, fun c hc c' hc' ↦ ?_⟩
      have hcut : ∀ r, (W.edge i).cut r = h := fun r ↦ by simp [Edge.cut, hs0, he0]
      rw [hcut, hcut]
      exact hmin_le _ _ _ _ _ (hCi c hc c' hc') (by rw [sub_self, abs_zero]; exact mul_nonneg hCi0 dist_nonneg)
  choose Ci hCi0 hCi using hlip_i
  let C : ℝ := ∑ i : Fin W.num, Ci i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hCi0 i
  have hCi_le : ∀ i, Ci i ≤ C := fun i ↦ Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ i)
  -- `dd (point c) ≤ √(x² + s²)` from `heatedFace`
  have hdd_le_norm : ∀ i, ∀ c ∈ B i, dd ((W.edge i).point c) ≤ √(c.2.1 ^ 2 + c.2.2 ^ 2) := by
    intro i c hc
    have hlim : Tendsto (fun eps : ℝ ↦ √((c.2.1 + eps) ^ 2 + c.2.2 ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 √(c.2.1 ^ 2 + c.2.2 ^ 2)) := by
      have hc0 : Continuous fun eps : ℝ ↦ √((c.2.1 + eps) ^ 2 + c.2.2 ^ 2) := by fun_prop
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 2 * h by linarith)] with eps heps
    have hmem : (W.edge i).point (c.1, -eps, 0) ∈ D.heatedPlace :=
      W.heatedFace i c.1 hc.1 (-eps) ⟨by linarith [heps.2], by linarith [heps.1]⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    have hf := (W.edge i).frame c.1 hc.1
    have hx : ‖(W.edge i).dirX c.1‖ = 1 := hf.1 1
    have hs : ‖(W.edge i).dirS c.1‖ = 1 := hf.1 2
    have ho : ⟪(W.edge i).dirX c.1, (W.edge i).dirS c.1⟫ = 0 := hf.2 (show (1 : Fin 3) ≠ 2 by decide)
    have hsub : (W.edge i).point c - (W.edge i).point (c.1, -eps, 0) =
        (c.2.1 + eps) • (W.edge i).dirX c.1 + c.2.2 • (W.edge i).dirS c.1 := by
      change ((W.edge i).base c.1 + c.2.1 • (W.edge i).dirX c.1 + c.2.2 • (W.edge i).dirS c.1) -
        ((W.edge i).base c.1 + (-eps) • (W.edge i).dirX c.1 + (0 : ℝ) • (W.edge i).dirS c.1) = _
      simp only [zero_smul, add_zero, neg_smul, add_smul]
      abel
    rw [dist_eq_norm, hsub]
    have hsq : ‖(c.2.1 + eps) • (W.edge i).dirX c.1 + c.2.2 • (W.edge i).dirS c.1‖ ^ 2 =
        (c.2.1 + eps) ^ 2 + c.2.2 ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hx, hs, ho, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- verify all hypotheses of `exists_glued`
  have hlip : ∀ i, ∀ q ∈ EE i, ∀ q' ∈ EE i, |ff i q - ff i q'| ≤ C * dist q q' := by
    rintro i _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rw [hff_eq i c hc, hff_eq i c' hc',
      ← (W.edge i).kind.planar_beyond hc.2.1, ← (W.edge i).kind.planar_beyond hc'.2.1]
    exact (hCi i c (hB_inner i hc) c' (hB_inner i hc')).trans
      (mul_le_mul_of_nonneg_right (hCi_le i) dist_nonneg)
  have hle : ∀ i, ∀ q ∈ EE i, dd q ≤ ff i q := by
    rintro i _ ⟨c, hc, rfl⟩
    rw [hff_eq i c hc]
    have h1 := hdd_le_norm i c hc
    obtain ⟨hpos, hsq⟩ := (W.edge i).kind.dist_beyond' hc.2.1
    have h2 : √(c.2.1 ^ 2 + c.2.2 ^ 2) ≤ (W.edge i).kind.dist c.2 := (Real.sqrt_le_iff.2 ⟨hpos.le, hsq⟩)
    have h3 : √(c.2.1 ^ 2 + c.2.2 ^ 2) ≤ h := Real.sqrt_le_iff.2 ⟨hh.le, hc.2.2.1⟩
    refine le_min (h1.trans h2) ?_
    unfold Edge.cut
    refine le_min (h1.trans h3) (le_min ?_ ?_)
    · cases hst : (W.edge i).startHeated
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h1.trans h3
      · simp only [↓reduceIte]; exact W.start_heated i hst c (hB_chart i hc)
    · cases hen : (W.edge i).endHeated
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h1.trans h3
      · simp only [↓reduceIte]; exact W.end_heated i hen c (hB_chart i hc)
  have hbound : ∀ i, ∀ q ∈ EE i, ff i q ≤ h := by
    rintro i _ ⟨c, hc, rfl⟩
    rw [hff_eq i c hc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hfit : ∀ i, ∀ q ∈ EE i, ∀ x ∈ W.near, x ∉ EE i → dist x q < h / 2 → ff i q ≤ dd x + C * dist x q := by
    rintro i _ ⟨c, hc, rfl⟩ x hx _ hdist
    have hqb : dist ((W.edge i).point c) ((W.edge i).base c.1) ≤ h := by
      rw [(W.edge i).point_dist_base hc.1]
      exact Real.sqrt_le_iff.2 ⟨hh.le, hc.2.2.1⟩
    have hxb : dist x ((W.edge i).base c.1) < 3 / 2 * h := by
      have ht := dist_triangle x ((W.edge i).point c) ((W.edge i).base c.1)
      linarith
    obtain ⟨c', hc'_chart, hc'_pt, hc'_sq, hc'_dd⟩ := W.near_edge i c.1 hc.1 x hx (by linarith)
    have hc'_inner : c' ∈ (W.edge i).inner :=
      ⟨hc'_chart.1, hc'_chart.2.1, hc'_sq.trans (by nlinarith [dist_nonneg (x := x) (y := (W.edge i).base c.1)]),
        hc'_chart.2.2.2⟩
    have hstep := hCi i c (hB_inner i hc) c' hc'_inner
    rw [hc'_pt, (W.edge i).kind.planar_beyond hc.2.1, dist_comm] at hstep
    rw [hff_eq i c hc]
    have hstep' := (abs_le.1 hstep).2
    have hCmul : Ci i * dist x ((W.edge i).point c) ≤ C * dist x ((W.edge i).point c) :=
      mul_le_mul_of_nonneg_right (hCi_le i) dist_nonneg
    linarith
  have hsep : ∀ i j, i ≠ j → ∀ q ∈ EE i, ∀ q' ∈ EE j, h / 2 ≤ dist q q' := by
    rintro i j hij _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    have h1 : dist ((W.edge i).point c) ((W.edge i).base c.1) ≤ h := by
      rw [(W.edge i).point_dist_base hc.1]; exact Real.sqrt_le_iff.2 ⟨hh.le, hc.2.2.1⟩
    have h2 : dist ((W.edge j).point c') ((W.edge j).base c'.1) ≤ h := by
      rw [(W.edge j).point_dist_base hc'.1]; exact Real.sqrt_le_iff.2 ⟨hh.le, hc'.2.2.1⟩
    have h3 := W.separate i j hij c.1 hc.1 c'.1 hc'.1
    have h4 := dist_triangle ((W.edge i).base c.1) ((W.edge i).point c) ((W.edge j).base c'.1)
    have h5 := dist_triangle ((W.edge i).point c) ((W.edge j).point c') ((W.edge j).base c'.1)
    rw [dist_comm ((W.edge i).base c.1) ((W.edge i).point c)] at h4
    linarith
  obtain ⟨delta, hlip_d, hge_d, heq_EE, heq_Fl⟩ := exists_glued dd W.near EE ff hC0 hh.le (by positivity)
    (Metric.lipschitz_infDist_pt _) (fun _ ↦ Metric.infDist_nonneg) hlip hle hbound hfit hsep
  -- `delta = dd` everywhere on `W.near` (even if `x ∈ EE i` near a perpendicular heated wall)
  have hdelta_near_all : ∀ x ∈ W.near, delta x = dd x := by
    intro x hx
    by_cases hmem : ∃ i, x ∈ EE i
    · obtain ⟨i, c, hc, rfl⟩ := hmem
      have hxb : dist ((W.edge i).point c) ((W.edge i).base c.1) < 2 * h := by
        rw [(W.edge i).point_dist_base hc.1]
        exact (Real.sqrt_lt' (by linarith)).2 (by nlinarith [hc.2.2.1])
      obtain ⟨c', hc'_chart, hc'_pt, -, hc'_dd⟩ := W.near_edge i c.1 hc.1 ((W.edge i).point c) hx hxb
      have heqc : c' = c := hinj i hc'_chart (hB_chart i hc) hc'_pt
      rw [heqc, (W.edge i).kind.planar_beyond hc.2.1] at hc'_dd
      have h1 : delta ((W.edge i).point c) = ff i ((W.edge i).point c) := heq_EE i _ ⟨c, hc, rfl⟩
      rw [hff_eq i c hc] at h1
      exact le_antisymm (h1.le.trans hc'_dd) (hge_d _)
    · exact heq_Fl x hx (fun i hi ↦ hmem ⟨i, hi⟩)
  refine ⟨delta, hlip_d, hge_d, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy s hs
    rw [hdelta_near_all _ (W.mem_near y hy s hs)]
    exact W.dist_eq y hy s hs
  · intro y hy s hs
    have hopen : IsOpen W.near := W.near_open hnum_pos
    filter_upwards [hopen.mem_nhds (W.mem_near y hy s hs)] with x hx
    rw [hdelta_near_all x hx]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)
  · intro i c hc
    have h1 := heq_EE i _ ⟨c, hbey_B i hc, rfl⟩
    rw [hff_eq i c (hbey_B i hc), min_eq_left hc.2.2.1.le] at h1
    exact h1
  · intro z hz
    exact (W.apart z hz).trans (hge_d _)
  · filter_upwards [W.covered] with x hx hlt
    have hdd_lt : dd x < h := lt_of_le_of_lt (hge_d x) hlt
    rcases hx hdd_lt with h1 | ⟨i, c, hc_chart, hpt, hbey, hsq, hcut⟩
    · exact Or.inl h1
    · have hcB : c ∈ B i := ⟨hc_chart.1, hbey, hsq.trans (by nlinarith [Metric.infDist_nonneg (x := x) (s := D.heatedPlace)]),
        hc_chart.2.2.2⟩
      have h1 : delta x = min ((W.edge i).kind.dist c.2) ((W.edge i).cut c.1) := by
        rw [← hpt, heq_EE i _ ⟨c, hcB, rfl⟩, hff_eq i c hcB]
      rw [h1] at hlt
      have hd_lt : (W.edge i).kind.dist c.2 < (W.edge i).cut c.1 := by
        rcases hcut with hcut | hcut
        · exact hcut
        · rw [hcut, min_lt_iff] at hlt
          rcases hlt with h2 | h2
          · rwa [hcut]
          · exact absurd h2 (lt_irrefl h)
      exact Or.inr ⟨i, c, ⟨hc_chart.1, hbey, hd_lt, hc_chart.2.2.2⟩, hpt⟩

/-- The glued Lipschitz function `delta` constructed from the geometric conditions of `EdgedWalls`. -/
noncomputable def EdgedWalls.delta {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) : E3 → ℝ :=
  (W.exists_delta hrho hh hsmall).choose

theorem EdgedWalls.delta_lipschitz {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) : ∃ C, LipschitzWith C (W.delta hrho hh hsmall) :=
  (W.exists_delta hrho hh hsmall).choose_spec.1

theorem EdgedWalls.delta_ge_infDist {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) (x : E3) :
    Metric.infDist x D.heatedPlace ≤ W.delta hrho hh hsmall x :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.1 x

theorem EdgedWalls.delta_near {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y), W.delta hrho hh hsmall (D.pos y - s • D.normal y) = s :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.2.1

theorem EdgedWalls.delta_le {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (W.len y),
      ∀ᶠ x in 𝓝 (D.pos y - s • D.normal y), W.delta hrho hh hsmall x ≤ dist x (D.pos y) :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.2.2.1

theorem EdgedWalls.delta_beyond {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∀ i, ∀ c ∈ (W.edge i).beyond, W.delta hrho hh hsmall ((W.edge i).point c) = (W.edge i).kind.dist c.2 :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.2.2.2.1

theorem EdgedWalls.delta_apart {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∀ z ∈ D.Cold ∪ D.Op, h ≤ W.delta hrho hh hsmall (D.pos z) :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.2.2.2.2.1

theorem EdgedWalls.delta_covered {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h)
    (hsmall : 0 < W.num → 2 * h * rho < 1) :
    ∀ᵐ x ∂volume.restrict D.Om, W.delta hrho hh hsmall x < h →
      x ∈ W.near ∨ ∃ i, x ∈ (W.edge i).point '' (W.edge i).beyond :=
  (W.exists_delta hrho hh hsmall).choose_spec.2.2.2.2.2.2

end HeatLimit
