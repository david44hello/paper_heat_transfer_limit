-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.OwnStepsArc

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

open IsArc in
section
private theorem pair_eq {x y z : E3} (hf : Orthonormal ℝ ![x, y, z]) (p q : ℝ) :
    ⟪p • y + q • z, x⟫ = 0 ∧ ‖p • y + q • z‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have cy : ‖y‖ = 1 := hf.1 1; have cz : ‖z‖ = 1 := hf.1 2; have c : ⟪y, z⟫ = 0 := by have h := hf.2 (show (1 : Fin 3) ≠ 2 by decide); exact h
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x y, real_inner_comm x z, frame_inner_one hf, frame_inner_two hf]; ring
  · rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, cy, cz, c,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring

private theorem arc_mvt {f f' : ℝ → E3} {b C r t : ℝ} (hd : ∀ u ∈ Ioo 0 b, HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Ioo 0 b, ‖f' u‖ ≤ C) (h1 : r ∈ Ioo 0 b) (h2 : t ∈ Ioo 0 b) (h12 : r ≤ t) :
    ‖f t - f r‖ ≤ C * (t - r) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (fun u hu => (hd u hu).hasDerivWithinAt) hb (convex_Ioo 0 b) h1 h2
  rwa [Real.norm_eq_abs (t - r), abs_of_nonneg (sub_nonneg.2 h12)] at h

private theorem arc_near {rho b h q : ℝ} {B E X S : ℝ → E3} {cx cs : ℝ → ℝ}
    (H : IsArc rho B E X S cx cs (Ioo 0 b)) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) (hq0 : 0 ≤ q)
    (hq : b = q * h) {r t x s y z d : ℝ} (h1 : r ∈ Ioo 0 b) (h2 : t ∈ Ioo 0 b) (h12 : r ≤ t)
    (hl : π ≤ rho * (t - r) → 4 * h ≤ dist (B r) (B t))
    (c1 : x ^ 2 + s ^ 2 ≤ (3 / 2 * h) ^ 2) (c2 : y ^ 2 + z ^ 2 ≤ (3 / 2 * h) ^ 2)
    {v w : E3} (hv : v = x • X r + s • S r) (hw : w = y • X t + z • S t) (hd : d = ‖(B t + w) - (B r + v)‖) :
    t - r ≤ (2 * π + q) * d ∧ |y - x| ≤ (3 + 5 * π) * d ∧ |z - s| ≤ (3 + 5 * π) * d := by
  have hp := Real.pi_pos; have hpn : π ≠ 0 := hp.ne'
  obtain ⟨F1, F2⟩ := pair_eq (H.frame r h1) x s; obtain ⟨G1, G2⟩ := pair_eq (H.frame t h2) y z
  rw [← hv] at F1 F2; rw [← hw] at G1 G2
  have hlpos : 0 < 3 / 2 * h := by linarith
  have A (i j : ℝ) (k : i ^ 2 + j ^ 2 ≤ (3 / 2 * h) ^ 2) : |i| ≤ 3 / 2 * h :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg j]) hlpos.le
  have n1 := (le_abs_self _).trans (A ‖v‖ 0 (by linarith))
  have n2 := (le_abs_self _).trans (A ‖w‖ 0 (by linarith))
  have ay := A y z c2; have az := A z y (by linarith)
  have d0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
  have p0 := mul_nonneg hp.le d0; have q0 := mul_nonneg hq0 d0; have t0 := sub_nonneg.2 h12
  rcases le_total (rho * (t - r)) π with g | g
  · have a0 := mul_nonneg hrho hh.le
    have hrl : rho * (3 / 2 * h) < 1 := by linarith
    have k := mul_le_mul_of_nonneg_left
      (H.planes_apart hrho hlpos.le hrl h1 h2 h12 g F1 G1 n1 n2) hp.le
    have k0 : π * (2 / π) = 2 := by field_simp
    have k1 : π * (2 / π * (1 - rho * (3 / 2 * h)) * (t - r)) = π * (2 / π) * ((1 - rho * (3 / 2 * h)) * (t - r)) := by ring
    have k2 : 1 / 2 * (t - r) ≤ 2 * (1 - rho * (3 / 2 * h)) * (t - r) := mul_le_mul_of_nonneg_right (by linarith) t0
    rw [← hd, k1, k0] at k
    have htr : t - r ≤ 2 * π * d := by linarith
    have hb (u : ℝ) (hu : u ∈ Ioo 0 b) (i : ℝ) (hi : i ^ 2 ≤ rho ^ 2) : ‖i • E u‖ ≤ rho := by
      rw [norm_smul, frame_norm (H.frame u hu), mul_one, Real.norm_eq_abs]; exact abs_le_of_sq_le_sq hi hrho
    have hB := arc_mvt (C := 1) H.hasDerivAt_base (fun u hu => (frame_norm (H.frame u hu)).le) h1 h2 h12
    have hX := arc_mvt (f' := fun u => cx u • E u) H.hasDerivAt_dirX (fun u hu => hb u hu _
      (by linarith [H.curv_le u hu, sq_nonneg (cs u)])) h1 h2 h12
    have hS := arc_mvt (f' := fun u => cs u • E u) H.hasDerivAt_dirS (fun u hu => hb u hu _
      (by linarith [H.curv_le u hu, sq_nonneg (cx u)])) h1 h2 h12
    have hX' := mul_le_mul ay hX (norm_nonneg _) hlpos.le
    have hS' := mul_le_mul az hS (norm_nonneg _) hlpos.le
    have hN : ‖(y - x) • X r + (z - s) • S r‖ ≤ d + ‖B t - B r‖ + ‖y • (X t - X r)‖ + ‖z • (S t - S r)‖ := by
      have hid : (y - x) • X r + (z - s) • S r =
          ((B t + w) - (B r + v)) - (B t - B r) - y • (X t - X r) - z • (S t - S r) := by
        simp only [hv, hw, sub_smul, smul_sub]; abel
      rw [hid, hd]; exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hN
    have k3 := mul_le_mul_of_nonneg_right hR.le t0
    have hX'' : 3 / 2 * h * (rho * (t - r)) ≤ 3 / 4 * (t - r) := by linarith
    have hN' : ‖(y - x) • X r + (z - s) • S r‖ ≤ (3 + 5 * π) * d := by
      have e2 : (3 + 5 * π) * d = 3 * d + 5 * (π * d) := by ring
      rw [e2]; linarith
    have hs := (pair_eq (H.frame r h1) (y - x) (z - s)).2
    have e1 : (2 * π + q) * d = 2 * (π * d) + q * d := by ring
    exact ⟨by rw [e1]; linarith, (abs_le_of_sq_le_sq (by linarith [sq_nonneg (z - s)]) (norm_nonneg _)).trans hN',
      (abs_le_of_sq_le_sq (by linarith [sq_nonneg (y - x)]) (norm_nonneg _)).trans hN'⟩
  · have hf := hl g; have hid : B r - B t = w - v - ((B t + w) - (B r + v)) := by abel
    have l1 := (norm_sub_le (w - v) ((B t + w) - (B r + v))).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← hid, ← hd] at l1; rw [dE3] at hf
    have hhd : h ≤ d := by linarith
    have hm := mul_le_mul_of_nonneg_left hhd hq0
    have ax := abs_le.1 (A x s c1); have bs := abs_le.1 (A s x (by linarith))
    have ay := abs_le.1 ay; have az := abs_le.1 az
    have e1 : (2 * π + q) * d = 2 * (π * d) + q * d := by ring
    have e2 : (3 + 5 * π) * d = 3 * d + 5 * (π * d) := by ring
    exact ⟨by rw [e1]; linarith [h1.1, h2.2], abs_le.2 ⟨by rw [e2]; linarith [ax.2, ay.1], by rw [e2]; linarith [ax.1, ay.2]⟩,
      abs_le.2 ⟨by rw [e2]; linarith [bs.2, az.1], by rw [e2]; linarith [bs.1, az.2]⟩⟩


end

namespace Edge

open IsArc

variable {D : Device} {rho h : ℝ} (e : Edge D rho h)

/-- The height over the faces and `d` beyond the edge, as a function of the point in space, have one Lipschitz
constant near an edge, and so has the length along the edge. -/
theorem lipschitz_of_alone (H : e.Alone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ e.inner, ∀ c' ∈ e.inner,
      |e.kind.planar c.2 - e.kind.planar c'.2| ≤ C * dist (e.point c) (e.point c') ∧
        |c.1 - c'.1| ≤ C * dist (e.point c) (e.point c') := by
  have hmem : ∀ r ∈ Ioo 0 e.length, r ∈ Ioo 0 e.length \ (e.corners : Set ℝ) := fun r hr => ⟨hr, by simp [H.corners]⟩
  have HA : IsArc rho e.base e.dirE e.dirX e.dirS e.curvX e.curvS (Ioo 0 e.length) := ⟨fun r hr => e.frame r (hmem r hr), fun r hr => e.hasDerivAt_base r (hmem r hr),
      fun r hr => e.hasDerivAt_dirX r (hmem r hr), fun r hr => e.hasDerivAt_dirS r (hmem r hr), fun r _ => H.curv_le r⟩
  obtain ⟨K, hK⟩ := e.kind.planar_lipschitz; have hK0 : 0 ≤ (K : ℝ) := K.2; have hp := Real.pi_pos
  obtain ⟨q, hq0, hq1⟩ : ∃ q : ℝ, 0 ≤ q ∧ e.length = q * h := ⟨e.length / h,
    (div_pos e.length_pos hh).le, (div_mul_cancel₀ _ hh.ne').symm⟩
  have hC1 : 0 ≤ (K : ℝ) * (3 + 5 * π) := mul_nonneg hK0 (by linarith)
  have hC2 : 0 ≤ 2 * π + q := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K * (3 + 5 * π) + (2 * π + q) := ⟨_, rfl⟩; have key : ∀ c ∈ e.inner, ∀ c' ∈ e.inner, c.1 ≤ c'.1 →
      |e.kind.planar c.2 - e.kind.planar c'.2| ≤ C * dist (e.point c) (e.point c') ∧
        |c.1 - c'.1| ≤ C * dist (e.point c) (e.point c') := by
    rintro c ⟨⟨hr, -⟩, -, hs, -⟩ c' ⟨⟨hr', -⟩, -, hs', -⟩ hcc
    have h1 : c.1 ∈ Ioo 0 e.length := hr; have h2 : c'.1 ∈ Ioo 0 e.length := hr'; obtain ⟨k1, k2, k3⟩ := arc_near (d := dist (e.point c) (e.point c')) HA hrho hh hR hq0 hq1 h1 h2 hcc
      (fun g => HA.long_apart hh hR.le h1 h2 hcc g
        (fun t ht a b => (H.plane t ⟨h1.1.trans_le ht.1, ht.2.trans_lt h2.2⟩ c.1 h1 a b).symm)
        (fun a t ht => H.piece c.1 h1 c'.1 h2 a t (by rwa [uIcc_of_le hcc]))) hs hs' rfl rfl
      (by rw [dist_comm, dE3, ← add_assoc, ← add_assoc]; rfl)
    have d0 : 0 ≤ dist (e.point c) (e.point c') := dist_nonneg; have hl := hK.dist_le_mul c.2 c'.2; have hm : dist c.2 c'.2 ≤ (3 + 5 * π) * dist (e.point c) (e.point c') := by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_ <;> rwa [Real.dist_eq, abs_sub_comm]
    rw [Real.dist_eq] at hl; have hk := mul_le_mul_of_nonneg_left hm hK0; rw [← mul_assoc] at hk; rw [hC, add_mul, abs_sub_comm c.1, abs_of_nonneg (sub_nonneg.2 hcc)]
    exact ⟨(hl.trans hk).trans (le_add_of_nonneg_right (mul_nonneg hC2 d0)), k1.trans (le_add_of_nonneg_left (mul_nonneg hC1 d0))⟩
  refine ⟨C, by linarith, fun c hc c' hc' => ?_⟩
  rcases le_total c.1 c'.1 with hcc | hcc
  · exact key c hc c' hc' hcc
  · rw [abs_sub_comm (e.kind.planar c.2), abs_sub_comm c.1, dist_comm]; exact key c' hc' c hc hcc



/-- The same Lipschitz estimate for a closed edge, without the length coordinate. -/
theorem lipschitz_of_closedAlone (H : e.ClosedAlone) (hrho : 0 ≤ rho) (hh : 0 < h) (hR : 2 * h * rho < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ e.inner, ∀ c' ∈ e.inner,
      |e.kind.planar c.2 - e.kind.planar c'.2| ≤ C * dist (e.point c) (e.point c') := by
 obtain ⟨K,hK⟩:=e.kind.planar_lipschitz
 have hpi:0 < π:=Real.pi_pos
 have hne:π ≠ 0:=hpi.ne'
 have hlpos:0 < 3/2*h:=by linarith
 have hrh:0≤rho*h:=mul_nonneg hrho hh.le
 have hI:∀ t:ℝ,t∈Ioo (t-1) (t+1):=fun t => ⟨by linarith,by linarith⟩
 have hA:=fun t:ℝ => H.arc (t-1) (t+1)
 have hF:=fun t => (hA t).frame t (hI t)
 refine ⟨K*(3+4*π),mul_nonneg (NNReal.coe_nonneg K) (by linarith),?_⟩
 rintro ⟨r,x,s⟩ ⟨_,_,hq,_⟩ ⟨r',x',s'⟩ ⟨_,_,hq',_⟩
 replace hq:x^2+s^2≤(3/2*h)^2:=hq
 replace hq':x'^2+s'^2≤(3/2*h)^2:=hq'
 obtain ⟨v,hv⟩:∃ v:E3,v = x•e.dirX r+s•e.dirS r:=⟨_,rfl⟩
 obtain ⟨v',hv'⟩:∃ v':E3,v' = x'•e.dirX r'+s'•e.dirS r':=⟨_,rfl⟩
 obtain ⟨p1,p2,p3,p4,p5,p6⟩:=frame_coord (hF r) x s
 obtain ⟨q1,q2,q3,q4,-,-⟩:=frame_coord (hF r') x' s'
 rw [← hv] at p1 p2 p3 p4
 rw [← hv'] at q1 q2 q3 q4
 have hn:‖v‖≤3/2*h:=(le_abs_self _).trans (abs_le_of_sq_le_sq (p4.trans_le hq) hlpos.le)
 have hn':‖v'‖≤3/2*h:=(le_abs_self _).trans (abs_le_of_sq_le_sq (q4.trans_le hq') hlpos.le)
 have hP:e.point (r,x,s) = e.base r+v:=by show e.base r+x•e.dirX r+s•e.dirS r = _; rw [hv,add_assoc]
 have hP':e.point (r',x',s') = e.base r'+v':=by show e.base r'+x'•e.dirX r'+s'•e.dirS r' = _; rw [hv',add_assoc]
 obtain ⟨w,hw⟩:∃ w:E3,w = (e.base r'+v')-(e.base r+v):=⟨_,rfl⟩
 obtain ⟨d,hd⟩:∃ d:ℝ,d = ‖w‖:=⟨_,rfl⟩
 have hd0:0≤d:=by rw [hd]; exact norm_nonneg _
 have hdist:dist (e.point (r,x,s)) (e.point (r',x',s')) = d:=by rw [dist_comm,dist_nrm,hP,hP',hd,hw]
 suffices hS:|x-x'|≤(3+4*π)*d ∧ |s-s'|≤(3+4*π)*d by
  have hl:=hK.dist_le_mul (x,s) (x',s')
  simp only [Real.dist_eq,Prod.dist_eq] at hl
  rw [hdist,mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (max_le hS.1 hS.2) (NNReal.coe_nonneg K))
 have hpd:0≤π*d:=mul_nonneg hpi.le hd0
 rcases le_or_gt h d with hfar | hnear
 ·have hb:∀ p q p' q':ℝ,p^2+q^2≤(3/2*h)^2 → p'^2+q'^2≤(3/2*h)^2 →
    |p-p'|≤(3+4*π)*d:=by
   intro p q p' q' k k'
   have a1:=abs_le.1 (abs_le_of_sq_le_sq (show p^2≤(3/2*h)^2 by linarith [sq_nonneg q]) hlpos.le)
   have a2:=abs_le.1 (abs_le_of_sq_le_sq (show p'^2≤(3/2*h)^2 by linarith [sq_nonneg q']) hlpos.le)
   exact abs_le.2 ⟨by linarith [a1.1,a2.2],by linarith [a1.2,a2.1]⟩
  exact ⟨hb x s x' s' hq hq',hb s x s' x' (by linarith) (by linarith)⟩
 have h4:dist (e.base r') (e.base r) < 4*h:=by
  have k:e.base r' - e.base r = w-v'+v:=by rw [hw]; abel
  rw [dist_nrm,k]
  linarith [norm_add_le (w-v') v,norm_sub_le w v']
 obtain ⟨n,hp⟩:=H.piece r r' h4
 have P:Function.Periodic (fun t => (e.base t,e.dirE t,e.dirX t,e.dirS t)) e.length :=
  fun t => by simp [H.periodic t]
 have e0:=P.int_mul n r'
 simp only [Prod.mk.injEq] at e0
 obtain ⟨e1,e2,e3,e4⟩:=e0
 obtain ⟨q,hqd⟩:∃ q:ℝ,q = r'+n*e.length:=⟨_,rfl⟩
 rw [← hqd] at hp e1 e2 e3 e4
 rw [← e2] at q1
 rw [← e3] at q2
 rw [← e4] at q3
 rw [← e1] at hw
 obtain ⟨a,b,hr,hqI⟩:∃ a b:ℝ,r∈Ioo a b ∧ q∈Ioo a b :=
  ⟨min r q-1,max r q+1,⟨by linarith [min_le_left r q],by linarith [le_max_left r q]⟩,
   by linarith [min_le_right r q],by linarith [le_max_right r q]⟩
 have hB:=H.arc a b
 have hs:rho*|q-r|≤π:=by by_contra hcon; exact IsArc.arc_short hB hR.le hr hqI (not_le.1 hcon).le hp
 have hl1:rho*(3/2*h) < 1:=by linarith
 have g:2/π*(1-rho*(3/2*h))*|q-r|≤d:=by
  rcases le_total r q with hl | hl
  ·rw [abs_of_nonneg (sub_nonneg.2 hl)] at hs ⊢
   have g:=hB.planes_apart hrho hlpos.le hl1 hr hqI hl hs p1 q1 hn hn'
   rw [← hw,← hd] at g
   exact g
  ·rw [abs_of_nonpos (sub_nonpos.2 hl),neg_sub] at hs ⊢
   have g:=hB.planes_apart hrho hlpos.le hl1 hqI hr hl hs q1 p1 hn' hn
   rw [norm_sub_rev,← hw,← hd] at g
   exact g
 have g0:π*(2/π) = 2:=by field_simp
 have g1:=mul_le_mul_of_nonneg_left g hpi.le
 have g2:π*(2/π*(1-rho*(3/2*h))*|q-r|) = π*(2/π)*((1-rho*(3/2*h))*|q-r|):=by ring
 rw [g2,g0] at g1
 have g3:0≤(3/2-3*(h*rho))*|q-r|:=mul_nonneg (by linarith) (abs_nonneg _)
 have hD:|q-r|≤2*π*d:=by linarith
 have hk:∀ c t:ℝ,c^2≤rho^2 → ‖c•e.dirE t‖≤rho:=by
  intro c t k
  rw [norm_smul,frame_norm (hF t),mul_one,Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq k hrho
 have hcv:=fun t => (hA t).curv_le t (hI t)
 have b1:=curve_lip (fun t => (hA t).hasDerivAt_base t (hI t))
  (fun t => (frame_norm (hF t)).le) r q
 have b2:=curve_lip (fun t => (hA t).hasDerivAt_dirX t (hI t))
  (fun t => hk _ t (by linarith [hcv t,sq_nonneg (e.curvS t)])) r q
 have b3:=curve_lip (fun t => (hA t).hasDerivAt_dirS t (hI t))
  (fun t => hk _ t (by linarith [hcv t,sq_nonneg (e.curvX t)])) r q
 have hvv:‖v' - v‖≤d+|q-r|:=by
  have k:v' - v = w-(e.base q-e.base r):=by rw [hw]; abel
  rw [k]
  linarith [norm_sub_le w (e.base q-e.base r)]
 have hlr:(3/2*h)*rho≤1:=by linarith
 have c1:=coord_step hlpos.le (abs_nonneg _) hlr p5 hn' hvv b2
 have c2:=coord_step hlpos.le (abs_nonneg _) hlr p6 hn' hvv b3
 rw [p2,q2] at c1
 rw [p3,q3] at c2
 exact ⟨c1.trans (by linarith),c2.trans (by linarith)⟩



/-- If `v` is at right angles to the unit vector `X`, then neither `v` nor `a • X` is longer than their sum. -/
private theorem duct_aux (v X : E3) (a : ℝ) (hX : ‖X‖ = 1) (hv : ⟪v, X⟫ = 0) :
    |a| ≤ ‖v + a • X‖ ∧ ‖v‖ ≤ ‖v + a • X‖ := by
  have h : ‖v + a • X‖ ^ 2 = ‖v‖ ^ 2 + a ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul, hX, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  constructor
  · exact abs_le_of_sq_le_sq (by rw [h]; linarith [sq_nonneg ‖v‖]) (norm_nonneg _)
  · exact (abs_le_of_sq_le_sq' (by rw [h]; linarith [sq_nonneg a]) (norm_nonneg _)).2

/-- The same Lipschitz estimate for a rim around a duct, without the length coordinate. -/
theorem lipschitz_of_duct (H : e.Duct) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ e.inner, ∀ c' ∈ e.inner,
      |e.kind.planar c.2 - e.kind.planar c'.2| ≤ C * dist (e.point c) (e.point c') := by
  obtain ⟨X0, c0, hX⟩ := H.dirX
  have hk := H.kind
  refine ⟨2, by norm_num, ?_⟩
  rintro ⟨r, x, s⟩ hc ⟨r', x', s'⟩ hc'
  have hr : r ∈ e.places := hc.1
  have hr' : r' ∈ e.places := hc'.1
  have hs : s < e.top r := hc.2.2.2
  have hs' : s' < e.top r' := hc'.2.2.2
  have hs0 : 0 < s := by
    have hf : (x, s) ∈ e.kind.fluid := hc.2.1
    rw [hk] at hf
    exact hf
  have hs0' : 0 < s' := by
    have hf : (x', s') ∈ e.kind.fluid := hc'.2.1
    rw [hk] at hf
    exact hf
  obtain ⟨hdx, hb⟩ := hX r hr
  obtain ⟨hdx', hb'⟩ := hX r' hr'
  have hn : ‖X0‖ = 1 := by
    rw [← hdx]
    exact (e.frame r hr).1 1
  have hnS : ‖e.dirS r‖ = 1 := (e.frame r hr).1 2
  have hnS' : ‖e.dirS r'‖ = 1 := (e.frame r' hr').1 2
  have ho : ⟪e.dirS r, X0⟫ = 0 := by
    rw [← hdx]
    exact (e.frame r hr).2 (show (2 : Fin 3) ≠ 1 by decide)
  have ho' : ⟪e.dirS r', X0⟫ = 0 := by
    rw [← hdx']
    exact (e.frame r' hr').2 (show (2 : Fin 3) ≠ 1 by decide)
  have hv : ⟪(e.base r + s • e.dirS r) - (e.base r' + s' • e.dirS r'), X0⟫ = 0 := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, ho, ho', hb, hb', mul_zero, sub_self]
  have hd : dist (e.point (r, x, s)) (e.point (r', x', s')) =
      ‖((e.base r + s • e.dirS r) - (e.base r' + s' • e.dirS r')) + (x - x') • X0‖ := by
    have hp : e.point (r, x, s) = e.base r + x • X0 + s • e.dirS r := by
      rw [← hdx]
      rfl
    have hp' : e.point (r', x', s') = e.base r' + x' • X0 + s' • e.dirS r' := by
      rw [← hdx']
      rfl
    rw [hp, hp', dist_eq_norm, sub_smul]
    congr 1
    abel
  obtain ⟨hax, hvn⟩ := duct_aux _ X0 (x - x') hn hv
  rw [← hd] at hax hvn
  rw [← dist_eq_norm (e.base r + s • e.dirS r) (e.base r' + s' • e.dirS r')] at hvn
  have e1 : dist (e.base r + s • e.dirS r) (e.base r) = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnS, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have e2 : dist (e.base r' + s' • e.dirS r') (e.base r') = s' := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnS', mul_one, Real.norm_eq_abs, abs_of_pos hs0']
  have f1 := H.foot r hr s ⟨hs0, hs⟩ r' hr'
  have f2 := H.foot r' hr' s' ⟨hs0', hs'⟩ r hr
  have t1 := dist_triangle (e.base r + s • e.dirS r) (e.base r' + s' • e.dirS r') (e.base r')
  have t2 := dist_triangle (e.base r' + s' • e.dirS r') (e.base r + s • e.dirS r) (e.base r)
  rw [dist_comm (e.base r' + s' • e.dirS r') (e.base r + s • e.dirS r)] at t2
  have hss : |s - s'| ≤ dist (e.point (r, x, s)) (e.point (r', x', s')) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hmm : |max x 0 - max x' 0| ≤ |x - x'| := abs_max_sub_max_le_abs x x' 0
  rw [hk]
  change |(s + max x 0) - (s' + max x' 0)| ≤ _
  have hsplit : (s + max x 0) - (s' + max x' 0) = (s - s') + (max x 0 - max x' 0) := by ring
  rw [hsplit]
  have h3 := abs_le.1 hss
  have h4 := abs_le.1 (hmm.trans hax)
  exact abs_le.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩



end Edge

end HeatLimit
