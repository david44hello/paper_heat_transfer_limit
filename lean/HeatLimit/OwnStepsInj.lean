-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.OwnStepsArc

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

private theorem combo_sq {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (p q : ℝ) :
    ‖p • y + q • z‖ ^ 2 = p ^ 2 + q ^ 2 := by
 have hy:‖y‖=1:=(hf.1 1 :)
 have hz:‖z‖=1:=(hf.1 2 :)
 have hyz:⟪y,z⟫=0:=(hf.2 (show (1:Fin 3) ≠ 2 by decide) :)
 have hp:‖p•y‖^2=p^2:=by rw [norm_smul,hy,mul_one,Real.norm_eq_abs,sq_abs]
 have hq:‖q•z‖^2=q^2:=by rw [norm_smul,hz,mul_one,Real.norm_eq_abs,sq_abs]
 have hpq:⟪p•y,q•z⟫=0:=by
  rw [real_inner_smul_left,real_inner_smul_right,hyz,mul_zero,mul_zero]
 rw [norm_add_sq_real,hp,hq,hpq]
 ring

private theorem combo_perp {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (p q : ℝ) :
    ⟪p • y + q • z, x⟫ = 0 := by
 have hy:⟪y,x⟫=0:=(hf.2 (show (1:Fin 3) ≠ 0 by decide) :)
 have hz:⟪z,x⟫=0:=(hf.2 (show (2:Fin 3) ≠ 0 by decide) :)
 rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hy,hz,mul_zero,mul_zero,add_zero]

private theorem combo_inj {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) {p q p' q' : ℝ}
    (h : p • y + q • z = p' • y + q' • z) : p = p' ∧ q = q' := by
 have h0:(p-p')•y+(q-q')•z=0:=by
  rw [← sub_eq_zero.2 h,sub_smul,sub_smul]
  abel
 have hk:=combo_sq hf (p-p') (q-q')
 have hz:(0:ℝ)^2=0:=by norm_num
 rw [h0,norm_zero,hz] at hk
 have n1:=sq_nonneg (p-p')
 have n2:=sq_nonneg (q-q')
 have k1:(p-p')^2=0:=le_antisymm (by linarith) n1
 have k2:(q-q')^2=0:=le_antisymm (by linarith) n2
 exact ⟨sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 k1),
  sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 k2)⟩



private theorem duct_dist_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
    dist x y = ‖x - y‖ := by
  first
    | exact dist_eq_norm x y
    | exact dist_eq_norm_sub x y

/-- The component along `X0`. -/
private theorem duct_coord_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B X0 S : V} {c0 : ℝ} (x s : ℝ) (hB : inner ℝ B X0 = c0) (hX : ‖X0‖ = 1)
    (hS : inner ℝ S X0 = 0) : inner ℝ (B + x • X0 + s • S) X0 = c0 + x := by
  have hXX : inner ℝ X0 X0 = 1 := by
    rw [real_inner_self_eq_norm_sq, hX, one_pow]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hB, hS, hXX]
  ring

/-- Two normals that meet, each with its foot as a nearest point a little beyond, are the same. -/
private theorem duct_foot_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B B' S S' : V} {s s' a a' : ℝ} (hS : ‖S‖ = 1) (hS' : ‖S'‖ = 1)
    (hs : 0 < s) (hsa : s < a) (hs' : 0 < s') (hsa' : s' < a')
    (h1 : ∀ t ∈ Ioo 0 a, t ≤ dist (B + t • S) B')
    (h2 : ∀ t ∈ Ioo 0 a', t ≤ dist (B' + t • S') B)
    (hq : B + s • S = B' + s' • S') : S = S' ∧ s = s' := by
  have d1 : s ≤ s' := by
    have h := h1 s ⟨hs, hsa⟩
    rw [hq, duct_dist_aux, add_sub_cancel_left, norm_smul, hS', Real.norm_eq_abs,
      abs_of_pos hs', mul_one] at h
    exact h
  have d2 : s' ≤ s := by
    have h := h2 s' ⟨hs', hsa'⟩
    rw [← hq, duct_dist_aux, add_sub_cancel_left, norm_smul, hS, Real.norm_eq_abs,
      abs_of_pos hs, mul_one] at h
    exact h
  have hss : s' = s := le_antisymm d2 d1
  rw [hss] at hq
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ s + ε < a :=
    ⟨(a - s) / 2, by linarith, by linarith⟩
  have h := h1 (s + ε) ⟨by linarith, hεa⟩
  have h3 : B + s • S - B' = s • S' := by
    rw [hq, add_sub_cancel_left]
  have h4 : B + (s + ε) • S - B' = s • S' + ε • S := by
    rw [add_smul, ← h3]
    abel
  rw [duct_dist_aux, h4] at h
  have hsq : (s + ε) ^ 2 ≤ ‖s • S' + ε • S‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) h 2
  have hexp : ‖s • S' + ε • S‖ ^ 2 = s ^ 2 + 2 * (s * ε * inner ℝ S' S) + ε ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hS, hS', real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hε]
    ring
  rw [hexp] at hsq
  have hin : 1 ≤ inner ℝ S' S := by
    by_contra hcon
    have hlt : inner ℝ S' S < 1 := not_le.1 hcon
    have hp : 0 < s * ε := mul_pos hs hε
    nlinarith [mul_pos hp (sub_pos.2 hlt)]
  have hle : ‖S' - S‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hS, hS']
    linarith
  have h0 : ‖S' - S‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have h5 : ‖S' - S‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 h0
  exact ⟨(sub_eq_zero.1 (norm_eq_zero.1 h5)).symm, hss.symm⟩



namespace Edge

open IsArc

variable {D : Device} {rho h : ℝ} (e : Edge D rho h)

private theorem isArc (H : e.Alone) :
    IsArc rho e.base e.dirE e.dirX e.dirS e.curvX e.curvS (Ioo 0 e.length) := by
 have hI:∀ r ∈ Ioo 0 e.length,r ∈ Ioo 0 e.length \ (e.corners:Set ℝ):=by
  intro r hr
  refine ⟨hr,?_⟩
  rw [H.corners]
  simp
 exact ⟨fun r hr=>e.frame r (hI r hr),fun r hr=>e.hasDerivAt_base r (hI r hr),
  fun r hr=>e.hasDerivAt_dirX r (hI r hr),fun r hr=>e.hasDerivAt_dirS r (hI r hr),
  fun r _=>H.curv_le r⟩

private theorem spl (H : e.Alone) (hh : 0 < h) {c : ℝ × ℝ × ℝ} (hc : c ∈ e.chart) :
    c.1 ∈ Ioo 0 e.length ∧ ∃ v : E3, e.point c = e.base c.1 + v ∧ ‖v‖ < 2 * h ∧ ⟪v, e.dirE c.1⟫ = 0 := by
 obtain ⟨⟨hr,-⟩,-,hs,-⟩:=hc
 have hf:=(e.isArc H).frame c.1 hr
 refine ⟨hr,c.2.1•e.dirX c.1+c.2.2•e.dirS c.1,add_assoc _ _ _,?_,combo_perp hf _ _⟩
 refine lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq ?_ (by linarith))
 rw [combo_sq hf]
 exact hs

private theorem nlt (H : e.Alone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1)
    {c1 c2 : ℝ × ℝ × ℝ} (h1 : c1 ∈ e.chart) (h2 : c2 ∈ e.chart) (heq : e.point c1 = e.point c2) :
    ¬ c1.1 < c2.1 := by
 intro hlt
 have HA:=e.isArc H
 obtain ⟨hr1,v1,hv1,hn1,hq1⟩:=e.spl H hh h1
 obtain ⟨hr2,v2,hv2,hn2,hq2⟩:=e.spl H hh h2
 rw [hv1,hv2] at heq
 rcases le_total (rho*(c2.1-c1.1)) π with hs | hl
 ·have hl3:max ‖v1‖ ‖v2‖<2*h:=max_lt hn1 hn2
  have hrl:rho*max ‖v1‖ ‖v2‖<1:=by
   have k1:=mul_le_mul_of_nonneg_left hl3.le hrho
   linarith
  have hk:=HA.planes_apart hrho ((norm_nonneg v1).trans (le_max_left _ _)) hrl hr1 hr2 hlt.le hs
   hq1 hq2 (le_max_left _ _) (le_max_right _ _)
  rw [sub_eq_zero.2 heq.symm,norm_zero] at hk
  have hpos:=mul_pos (mul_pos (div_pos two_pos Real.pi_pos) (sub_pos.2 hrl)) (sub_pos.2 hlt)
  linarith
 ·have hd:=HA.long_apart hh hR.le hr1 hr2 hlt.le hl
   (fun t ht hd hi=>(H.plane t ⟨lt_of_lt_of_le hr1.1 ht.1,lt_of_le_of_lt ht.2 hr2.2⟩
    c1.1 hr1 hd hi).symm)
   (fun hd t ht=>H.piece c1.1 hr1 c2.1 hr2 hd t (Set.Icc_subset_uIcc ht))
  have hb:e.base c1.1-e.base c2.1=v2-v1 :=
   sub_eq_sub_iff_add_eq_add.2 (heq.trans (add_comm _ _))
  rw [dist_eq_norm_sub,hb] at hd
  linarith [norm_sub_le v2 v1]

/-- One-to-one coordinates up to `2 h` for an open edge (`Alone`). -/
theorem injOn_of_alone (H : e.Alone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) :
    InjOn e.point e.chart := by
 intro c1 h1 c2 h2 heq
 have hr:c1.1=c2.1 :=
  le_antisymm (not_lt.1 (e.nlt H hrho hh hR h2 h1 heq.symm))
   (not_lt.1 (e.nlt H hrho hh hR h1 h2 heq))
 have hf:=(e.isArc H).frame c1.1 (e.spl H hh h1).1
 have h3:e.base c1.1+c1.2.1•e.dirX c1.1+c1.2.2•e.dirS c1.1
   = e.base c2.1+c2.2.1•e.dirX c2.1+c2.2.2•e.dirS c2.1:=heq
 rw [← hr,add_assoc,add_assoc] at h3
 obtain ⟨hx,hs⟩:=combo_inj hf (add_left_cancel h3)
 exact Prod.ext hr (Prod.ext hx hs)



private theorem periodic_int (H : e.ClosedAlone) (r : ℝ) (n : ℤ) :
    e.base (r + n * e.length) = e.base r ∧ e.dirE (r + n * e.length) = e.dirE r := by
  have h1 : Function.Periodic e.base e.length := fun r => (H.periodic r).1
  have h2 : Function.Periodic e.dirE e.length := fun r => (H.periodic r).2.1
  exact ⟨h1.int_mul n r, h2.int_mul n r⟩

private theorem same_place (H : e.ClosedAlone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) {r1 r2 : ℝ}
    {v w : E3} (hv : ⟪v, e.dirE r1⟫ = 0) (hw : ⟪w, e.dirE r2⟫ = 0) (hnv : ‖v‖ < 2 * h) (hnw : ‖w‖ < 2 * h)
    (hp : e.base r1 + v = e.base r2 + w) : ∃ n : ℤ, r1 = r2 + n * e.length := by
  have hd : dist (e.base r2) (e.base r1) < 4 * h := by
    have h1 : e.base r2 - e.base r1 = v - w := by rw [sub_eq_sub_iff_add_eq_add, ← hp, add_comm]
    rw [dist_eq_norm, h1]
    linarith [norm_sub_le v w]
  obtain ⟨n, hn⟩ := H.piece r1 r2 hd
  refine ⟨n, ?_⟩
  rw [← (periodic_int e H r2 n).2] at hw
  rw [← (periodic_int e H r2 n).1] at hp
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = r2 + n * e.length := ⟨_, rfl⟩
  rw [← hq] at hn hw hp ⊢
  rcases lt_trichotomy r1 q with hlt | he | hlt
  · refine (IsArc.no_meet H.arc hrho hh hR hlt hv hw hnv hnw hp fun d h0 h1 => ⟨r1, ?_⟩).elim
    rw [← dist_eq_norm]
    exact hn (r1 + d) (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
  · exact he
  · refine (IsArc.no_meet H.arc hrho hh hR hlt hw hv hnw hnv hp.symm fun d h0 h1 => ⟨r1 - d, ?_⟩).elim
    rw [sub_add_cancel, ← dist_eq_norm, dist_comm]
    exact hn (r1 - d) (mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))

private theorem plane_vec {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (a b : ℝ) :
    ⟪a • y + b • z, x⟫ = 0 ∧ ‖a • y + b • z‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hy : ‖y‖ = 1 := hf.1 1
  have hz : ‖z‖ = 1 := hf.1 2
  have h := hf.2 (show (1 : Fin 3) ≠ 2 by decide)
  have hyz : ⟪y, z⟫ = 0 := h
  have h1 : ⟪y, x⟫ = 0 := (real_inner_comm x y).trans (frame_inner_one hf)
  have h2 : ⟪z, x⟫ = 0 := (real_inner_comm x z).trans (frame_inner_two hf)
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, mul_zero, mul_zero, add_zero]
  · rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hy, hz, hyz,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring

/-- One-to-one coordinates up to `2 h` for a closed edge (`ClosedAlone`). -/
theorem injOn_of_closedAlone (H : e.ClosedAlone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) :
    InjOn e.point e.chart := by
  rintro ⟨r1, x1, s1⟩ ⟨⟨hr1, -⟩, -, hc1, -⟩ ⟨r2, x2, s2⟩ ⟨⟨hr2, -⟩, -, hc2, -⟩ hp
  have g1 : 0 < r1 ∧ r1 < e.length := hr1
  have g2 : 0 < r2 ∧ r2 < e.length := hr2
  have F := fun r => (H.arc (r - 1) (r + 1)).frame r ⟨by linarith, by linarith⟩
  have P1 := plane_vec (F r1) x1 s1
  have P2 := plane_vec (F r2) x2 s2
  have hn : ∀ v : E3, ‖v‖ ^ 2 < (2 * h) ^ 2 → ‖v‖ < 2 * h := fun v =>
    lt_of_pow_lt_pow_left₀ 2 (by linarith)
  have p0 : e.base r1 + (x1 • e.dirX r1 + s1 • e.dirS r1)
      = e.base r2 + (x2 • e.dirX r2 + s2 • e.dirS r2) :=
    (add_assoc _ _ _).symm.trans (Eq.trans hp (add_assoc _ _ _))
  obtain ⟨n, hq⟩ := same_place e H hrho hh hR P1.1 P2.1 (hn _ (P1.2.trans_lt hc1)) (hn _ (P2.2.trans_lt hc2)) p0
  have a1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (a := e.length) (by linarith) e.length_pos.le
  have a2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (a := e.length) (by linarith) e.length_pos.le
  have i1 : n < 1 := by exact_mod_cast a1
  have i2 : -1 < n := by exact_mod_cast a2
  have i0 : n = 0 := by omega
  have hr : r1 = r2 := by rw [hq, i0, Int.cast_zero, zero_mul, add_zero]
  rw [← hr] at p0
  have z : (x1 - x2) • e.dirX r1 + (s1 - s2) • e.dirS r1 = 0 := by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 (add_left_cancel p0)]
    abel
  have k := (plane_vec (F r1) (x1 - x2) (s1 - s2)).2
  rw [z, norm_zero, zero_pow two_ne_zero] at k
  have kx : (x1 - x2) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (s1 - s2)]) (sq_nonneg _)
  have ks : (s1 - s2) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (x1 - x2)]) (sq_nonneg _)
  rw [hr, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 kx),
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ks)]



/-- One-to-one coordinates up to `2 h` for a rim around a duct (`Duct`). -/
theorem injOn_of_duct (H : e.Duct) : InjOn e.point e.chart := by
  obtain ⟨X0, c0, hX0⟩ := H.dirX
  have hfr : ∀ r ∈ e.places,
      ‖e.dirX r‖ = 1 ∧ ‖e.dirS r‖ = 1 ∧ Inner.inner ℝ (e.dirS r) (e.dirX r) = 0 := by
    intro r hr
    have hf : Orthonormal ℝ ![e.dirE r, e.dirX r, e.dirS r] := e.frame r hr
    have hne : (2 : Fin 3) ≠ 1 := by decide
    have f1 := hf.1 1
    have f2 := hf.1 2
    have f3 := hf.2 hne
    refine ⟨?_, ?_, ?_⟩
    · first
        | exact f1
        | simpa using f1
    · first
        | exact f2
        | simpa using f2
    · first
        | exact f3
        | simpa using f3
  rintro ⟨r, x, s⟩ hc ⟨r', x', s'⟩ hc' hpt
  change r ∈ e.places ∧ (x, s) ∈ e.kind.fluid ∧ x ^ 2 + s ^ 2 < (2 * h) ^ 2 ∧ s < e.top r at hc
  change r' ∈ e.places ∧ (x', s') ∈ e.kind.fluid ∧ x' ^ 2 + s' ^ 2 < (2 * h) ^ 2 ∧
    s' < e.top r' at hc'
  change e.base r + x • e.dirX r + s • e.dirS r
    = e.base r' + x' • e.dirX r' + s' • e.dirS r' at hpt
  obtain ⟨hr, hfl, -, hst⟩ := hc
  obtain ⟨hr', hfl', -, hst'⟩ := hc'
  rw [H.kind] at hfl hfl'
  have hs : 0 < s := hfl
  have hs' : 0 < s' := hfl'
  obtain ⟨hX, hb⟩ := hX0 r hr
  obtain ⟨hX', hb'⟩ := hX0 r' hr'
  obtain ⟨n1, n2, n3⟩ := hfr r hr
  obtain ⟨n1', n2', n3'⟩ := hfr r' hr'
  rw [hX] at n1 n3
  rw [hX'] at n1' n3'
  rw [hX, hX'] at hpt
  have hxx : x = x' := by
    have k1 := duct_coord_aux x s hb n1 n3
    have k2 := duct_coord_aux x' s' hb' n1' n3'
    rw [hpt] at k1
    linarith
  rw [hxx] at hpt
  have hq : e.base r + s • e.dirS r = e.base r' + s' • e.dirS r' := by
    calc e.base r + s • e.dirS r
        = (e.base r + x' • X0 + s • e.dirS r) - x' • X0 := by abel
      _ = (e.base r' + x' • X0 + s' • e.dirS r') - x' • X0 := by rw [hpt]
      _ = e.base r' + s' • e.dirS r' := by abel
  obtain ⟨hSS, hss⟩ := duct_foot_aux n2 n2' hs hst hs' hst'
    (fun t ht ↦ H.foot r hr t ht r' hr') (fun t ht ↦ H.foot r' hr' t ht r hr) hq
  have hbase : e.base r = e.base r' := by
    rw [hSS, hss] at hq
    exact add_right_cancel hq
  have hrr : r = r' := H.inj hr hr' hbase
  rw [hrr, hxx, hss]



end Edge

end HeatLimit
