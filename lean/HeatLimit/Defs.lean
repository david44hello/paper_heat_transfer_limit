-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The setting of the paper (Section 2) and the edges of Section 4

* `seg`: the interval of Lemma 3.1.
* `Device`: the fluid region, its boundary with area and outer normal, and the parts of the boundary.
* `IsHeatFlow`: hypotheses (H1), (H2), (H3) and the regularity in (H6), for a velocity `u` and a temperature `T`.
* `IsHeatFlowWith`: the same with general temperatures at the boundary.
* `IsMean`: the average over a long time.
* `Faces`: normal coordinates at the heated wall, the first part of (H5).
* `Walls`: heated walls without edges, (H4) and (H5).
* `Edge`, `EdgedWalls`: heated walls with rims, square edges and edges of thin plates.
-/

@[expose] public section

namespace HeatLimit

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- The heights `s` with `0 < s < h`, where `h` may be infinite. -/
def seg (h : EReal) : Set ℝ := {s : ℝ | 0 < s ∧ (s : EReal) < h}

/-- Three-dimensional space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The divergence of a vector field. -/
noncomputable def divergence (F : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ F x (EuclideanSpace.single i 1) i

/-- The rate of strain `e = (∇u + ∇uᵀ) / 2`. -/
noncomputable def strain (u : E3 → E3) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
  (fderiv ℝ u x (EuclideanSpace.single j 1) i + fderiv ℝ u x (EuclideanSpace.single i 1) j) / 2

/-- `|e|² = ∑ e_ij²`. -/
noncomputable def strainSq (u : E3 → E3) (x : E3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, strain u x i j ^ 2

/-- A region of finite volume that is filled with fluid, and its boundary, which is given as data. A boundary point is a
point of space together with the side from which the fluid touches it, so a thin plate has two boundary points at each
place. `surf` stands for the area on the boundary and `normal` for the unit normal that points out of the fluid. The
boundary consists of the heated wall `G`, insulated walls, cold walls and openings. That area and normal belong to the
region is not said here: it enters through the divergence theorem in `IsRegular` and the coordinates in `Faces`. -/
structure Device where
  Om : Set E3 -- the region of the fluid
  isOpen_Om : IsOpen Om
  volume_Om : volume Om ≠ ⊤
  Bd : Type -- the points of the boundary, with their side
  measBd : MeasurableSpace Bd
  surf : @Measure Bd measBd -- the area
  pos : Bd → E3 -- the place of a boundary point
  measurable_pos : @Measurable Bd E3 measBd _ pos
  normal : Bd → E3 -- the outer unit normal
  measurable_normal : @Measurable Bd E3 measBd _ normal
  norm_normal : ∀ z, ‖normal z‖ = 1
  /-- the normal points out of the fluid: just inside of the boundary there is fluid -/
  inward : ∀ᵐ z ∂surf, ∀ᶠ s in 𝓝[>] (0 : ℝ), pos z - s • normal z ∈ Om
  on_boundary : ∀ᵐ z ∂surf, pos z ∈ frontier Om
  G : Set Bd -- the heated wall (its smooth inner points)
  inward_heated : ∀ z ∈ G, ∀ᶠ s in 𝓝[>] (0 : ℝ), pos z - s • normal z ∈ Om
  Ins : Set Bd -- the insulated walls
  Cold : Set Bd -- the cold walls
  Op : Set Bd -- the openings
  measurable_G : @MeasurableSet Bd measBd G
  measurable_Ins : @MeasurableSet Bd measBd Ins
  measurable_Cold : @MeasurableSet Bd measBd Cold
  measurable_Op : @MeasurableSet Bd measBd Op
  disjoint_G_Ins : Disjoint G Ins
  disjoint_G_Cold : Disjoint G Cold
  disjoint_G_Op : Disjoint G Op
  disjoint_Ins_Cold : Disjoint Ins Cold
  disjoint_Ins_Op : Disjoint Ins Op
  disjoint_Cold_Op : Disjoint Cold Op
  covers : ∀ᵐ z ∂surf, z ∈ G ∪ Ins ∪ Cold ∪ Op -- up to area zero no other boundary points
  area_ne_top : surf G ≠ ⊤
  area_ne_zero : surf G ≠ 0

namespace Device

attribute [instance] Device.measBd

variable (D : Device)

/-- All solid walls. -/
def walls : Set D.Bd := D.G ∪ D.Ins ∪ D.Cold

/-- The area `A` of the heated wall. -/
noncomputable def area : ℝ := (D.surf D.G).toReal

/-- The place of the heated wall in space. -/
def heatedPlace : Set E3 := D.pos '' D.G

/-- The normal derivative at a boundary point, the limit of `n · ∇f` along the normal from the fluid. -/
noncomputable def normalDeriv (f : E3 → ℝ) (z : D.Bd) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s ↦ ⟪gradient f (D.pos z - s • D.normal z), D.normal z⟫

/-- The divergence theorem holds on the region for the field `F`, whose component along the outer normal at the
boundary is `Fn`. -/
def DivThm (F : E3 → E3) (Fn : D.Bd → ℝ) : Prop :=
  IntegrableOn (divergence F) D.Om ∧ Integrable Fn D.surf ∧
    ∫ x in D.Om, divergence F x = ∫ z, Fn z ∂D.surf

end Device

/-- Weights in the integrations by parts: bounded functions with a Lipschitz constant. -/
def IsWeight (phi : E3 → ℝ) : Prop := (∃ C, LipschitzWith C phi) ∧ ∃ C : ℝ, ∀ x, |phi x| ≤ C

/-- The regularity in (H6): "`T` and `u` are regular enough for the integrations by parts, and `∫ T²` stays bounded".
The integrations by parts are the divergence theorem for the fields `w ∇T`, `T ∇T`, `w u`, `w T u`, `T² u` with
Lipschitz weights `w`, and the fundamental theorem of calculus in time for `∫ w T` and `∫ T²`. -/
structure IsRegular (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) : Prop where
  /-- the boundary values on `G`, on cold walls and at openings are the limits from the fluid -/
  trace : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.G ∪ D.Cold ∪ D.Op →
    Tendsto (fun s : ℝ ↦ T t (D.pos z - s • D.normal z)) (𝓝[>] 0) (𝓝 (T t (D.pos z)))
  trace_flow : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.Op →
    Tendsto (fun s : ℝ ↦ u t (D.pos z - s • D.normal z)) (𝓝[>] 0) (𝓝 (u t (D.pos z)))
  normal_limit : ∀ t > 0, ∀ᵐ z ∂D.surf, ∃ d : ℝ,
    Tendsto (fun s : ℝ ↦ ⟪gradient (T t) (D.pos z - s • D.normal z), D.normal z⟫) (𝓝[>] 0) (𝓝 d)
  div_grad : ∀ t > 0, ∀ w, IsWeight w →
    D.DivThm (fun x ↦ w x • gradient (T t) x) fun z ↦ w (D.pos z) * D.normalDeriv (T t) z
  div_grad_self : ∀ t > 0,
    D.DivThm (fun x ↦ T t x • gradient (T t) x) fun z ↦ T t (D.pos z) * D.normalDeriv (T t) z
  div_flow : ∀ t > 0, ∀ w, IsWeight w →
    D.DivThm (fun x ↦ w x • u t x) fun z ↦ w (D.pos z) * ⟪u t (D.pos z), D.normal z⟫
  div_carried : ∀ t > 0, ∀ w, IsWeight w →
    D.DivThm (fun x ↦ (w x * T t x) • u t x) fun z ↦ w (D.pos z) * T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫
  div_carried_self : ∀ t > 0,
    D.DivThm (fun x ↦ (T t x ^ 2) • u t x) fun z ↦ T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫
  temp_sq : ∀ t ≥ 0, MemLp (T t) 2 (volume.restrict D.Om)
  flow_sq : ∀ t > 0, MemLp (u t) 2 (volume.restrict D.Om)
  grad_sq : ∀ t > 0, MemLp (gradient (T t)) 2 (volume.restrict D.Om)
  strain_sq : ∀ t > 0, IntegrableOn (strainSq (u t)) D.Om
  time_weight : ∀ w, IsWeight w → ∀ tau ≥ 0,
    IntervalIntegrable (fun t ↦ ∫ x in D.Om, w x * deriv (fun r ↦ T r x) t) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, w x * deriv (fun r ↦ T r x) t
      = (∫ x in D.Om, w x * T tau x) - ∫ x in D.Om, w x * T 0 x
  time_self : ∀ tau ≥ 0,
    IntervalIntegrable (fun t ↦ ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, T t x * deriv (fun r ↦ T r x) t
      = ((∫ x in D.Om, T tau x ^ 2) - ∫ x in D.Om, T 0 x ^ 2) / 2
  bounded : ∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, T t x ^ 2 ≤ C

/-- Hypothesis (H1): the velocity is free of divergence and vanishes at all walls. For `t > 0` it is continuously
differentiable in the fluid and continuous up to the walls. -/
structure IsFlow (D : Device) (u : ℝ → E3 → E3) : Prop where
  flow_smooth : ∀ t > 0, ContDiffOn ℝ 1 (u t) D.Om
  flow_cont : ∀ t > 0, ContinuousOn (u t) (D.Om ∪ D.pos '' D.walls)
  flow_div : ∀ t > 0, ∀ x ∈ D.Om, divergence (u t) x = 0
  flow_wall : ∀ t > 0, ∀ z ∈ D.walls, u t (D.pos z) = 0

/-- Hypotheses (H1), (H2) and (H3) with the regularity in (H6), for general temperatures at the boundary. `In t` are
the inlets at the time `t`, and `Tb` is the temperature on `G`, at the inlets and on the walls outside `G` that are not
insulated. The conditions on the normal derivative hold up to area zero, because at the border between a heated and an
insulated wall the gradient of a temperature is in general infinite. -/
structure IsHeatFlowWith (D : Device) (alpha : ℝ) (u : ℝ → E3 → E3) (In : ℝ → Set D.Bd) (Tb : ℝ → D.Bd → ℝ)
    (T : ℝ → E3 → ℝ) : Prop extends IsFlow D u where
  /-- (H2): the heat equation, and the conditions at the walls -/
  temp_smooth : ∀ t > 0, ContDiffOn ℝ 2 (T t) D.Om
  temp_cont : ∀ t > 0, ContinuousOn (T t) (D.Om ∪ D.heatedPlace)
  temp_time : ∀ t > 0, ∀ x ∈ D.Om, DifferentiableAt ℝ (fun r ↦ T r x) t
  heat : ∀ t > 0, ∀ x ∈ D.Om,
    deriv (fun r ↦ T r x) t + ⟪u t x, gradient (T t) x⟫ = alpha * divergence (gradient (T t)) x
  heated : ∀ t > 0, ∀ z ∈ D.G, T t (D.pos z) = Tb t z
  insulated : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.Ins → D.normalDeriv (T t) z = 0
  cold : ∀ t > 0, ∀ z ∈ D.Cold, T t (D.pos z) = Tb t z
  /-- (H3): each point of an opening is an inlet or an outlet -/
  inlet : ∀ t > 0, ∀ z ∈ D.Op, z ∈ In t → ⟪u t (D.pos z), D.normal z⟫ ≤ 0 ∧ T t (D.pos z) = Tb t z
  outlet : ∀ t > 0, ∀ᵐ z ∂D.surf, z ∈ D.Op → z ∉ In t →
    0 ≤ ⟪u t (D.pos z), D.normal z⟫ ∧ D.normalDeriv (T t) z = 0
  regular : IsRegular D u T

/-- The temperature is 1 on `G` and 0 at the inlets and on the cold walls. -/
noncomputable def unitTemp (D : Device) : ℝ → D.Bd → ℝ := fun _ ↦ D.G.indicator fun _ ↦ 1

/-- Hypotheses (H1), (H2) and (H3) with the regularity in (H6). `T` is the temperature above that of the entering fluid,
divided by `D`: it is 1 on `G`, and 0 at the inlets and on the cold walls. -/
def IsHeatFlow (D : Device) (alpha : ℝ) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) : Prop :=
  ∃ In : ℝ → Set D.Bd, IsHeatFlowWith D alpha u In (unitTemp D) T

/-- `m` is the average of `F` over a long time, and this average exists. -/
def IsMean (F : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ tau ≥ 0, IntervalIntegrable F volume 0 tau) ∧
    Tendsto (fun tau : ℝ ↦ (∫ t in (0 : ℝ)..tau, F t) / tau) atTop (𝓝 m)

/-- The heat that passes from `G` into the fluid at the time `t`, divided by `ρ c D`. -/
noncomputable def heatRate (D : Device) (alpha : ℝ) (T : ℝ → E3 → ℝ) (t : ℝ) : ℝ :=
  alpha * ∫ z in D.G, D.normalDeriv (T t) z ∂D.surf

/-- The power that viscosity turns into heat at the time `t`. -/
noncomputable def powerRate (D : Device) (mu : ℝ) (u : ℝ → E3 → E3) (t : ℝ) : ℝ :=
  2 * mu * ∫ x in D.Om, strainSq (u t) x

/-- Normal coordinates at the heated wall up to the height `h`. The point at the height `s` above `y` is
`pos y - s • normal y`, the principal curvatures `kap1`, `kap2` are positive where the wall bends towards the fluid,
and `len y` is the height up to which the normal at `y` is used. All curvatures are at least `-rho`, with `rho = 0`
for walls that are flat or bend towards the fluid and `rho = 1 / R` for walls that bend away with radii of at least `R`.
The field `tube` is the volume element `(1 - kap1 s) (1 - kap2 s)`. -/
structure Faces (D : Device) (rho h : ℝ) where
  kap1 : D.Bd → ℝ -- first principal curvature
  kap2 : D.Bd → ℝ -- second principal curvature
  len : D.Bd → ℝ -- height up to which the normal is used
  near : Set E3 -- points that lie on these normals
  measurable_kap1 : Measurable kap1
  measurable_kap2 : Measurable kap2
  measurable_len : Measurable len
  measurable_near : MeasurableSet near
  kap1_ge : ∀ y ∈ D.G, -rho ≤ kap1 y
  kap2_ge : ∀ y ∈ D.G, -rho ≤ kap2 y
  len_pos : ∀ y ∈ D.G, 0 < len y
  len_le : ∀ y ∈ D.G, len y ≤ h
  volume_pos : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (len y), 0 < 1 - kap1 y * s ∧ 0 < 1 - kap2 y * s
  near_subset : near ⊆ D.Om
  mem_near : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (len y), D.pos y - s • D.normal y ∈ near
  tube : ∀ F : E3 → ℝ≥0∞, Measurable F →
    ∫⁻ x in near, F x = ∫⁻ y in D.G, (∫⁻ s in Ioo 0 (len y),
      F (D.pos y - s • D.normal y) * ENNReal.ofReal ((1 - kap1 y * s) * (1 - kap2 y * s))) ∂D.surf

/-- (H4) and (H5): heated walls without edges. -/
structure Walls (D : Device) (rho h : ℝ) extends Faces D rho h where
  dist_eq : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (len y), Metric.infDist (D.pos y - s • D.normal y) D.heatedPlace = s
  apart : ∀ z ∈ D.Cold ∪ D.Op, h ≤ Metric.infDist (D.pos z) D.heatedPlace
  covered : ∀ᵐ x ∂volume.restrict D.Om, Metric.infDist x D.heatedPlace < h → x ∈ near

/-- The three kinds of edges: rim (`s = 0`, heated `x < 0`, insulated `x > 0`), square (`x ≤ 0, s ≤ 0`, both heated),
thin plate (`s = 0, x ≤ 0`, both faces heated). -/
inductive EdgeKind
  | rim | square | plate

/-- `γ` in the trial function beyond the edge of a thin plate. -/
noncomputable def gammaPlate : ℝ := 0.473

namespace EdgeKind

/-- The fluid in the plane across the edge, with coordinates `(x, s)`. -/
def fluid : EdgeKind → Set (ℝ × ℝ)
  | rim => {p | 0 < p.2}
  | square => {p | 0 < p.1 ∨ 0 < p.2}
  | plate => {p | 0 < p.1 ∨ p.2 ≠ 0}
/-- The walls in this plane. -/
def wall : EdgeKind → Set (ℝ × ℝ)
  | rim => {p | p.2 = 0}
  | square => {p | (p.2 = 0 ∧ p.1 ≤ 0) ∨ (p.1 = 0 ∧ p.2 ≤ 0)}
  | plate => {p | p.2 = 0 ∧ p.1 ≤ 0}
/-- The region beyond the edge, whose points lie on no normal. -/
def beyond : EdgeKind → Set (ℝ × ℝ)
  | rim => {p | 0 < p.1 ∧ 0 < p.2}
  | square => {p | 0 < p.1 ∧ 0 < p.2}
  | plate => {p | 0 < p.1}
/-- The function `d` that takes the place of the distance from the wall beyond the edge. -/
noncomputable def dist : EdgeKind → ℝ × ℝ → ℝ
  | rim, p => p.2 + p.1
  | square, p => p.2 + p.1
  | plate, p => √(p.2 ^ 2 + p.1 ^ 2 / gammaPlate ^ 2)
/-- Height over the faces and `d` beyond the edge, in the plane across an edge. -/
noncomputable def planar : EdgeKind → ℝ × ℝ → ℝ
  | rim, p => p.2 + max p.1 0
  | square, p => max p.2 0 + max p.1 0
  | plate, p => √(p.2 ^ 2 + max p.1 0 ^ 2 / gammaPlate ^ 2)
/-- `c₁` of Theorem 4.1. -/
noncomputable def c1 : EdgeKind → ℝ
  | rim => 0.60 | square => 0.60 | plate => 1.21
/-- `c₂` of Theorem 4.1. -/
noncomputable def c2 : EdgeKind → ℝ
  | rim => 1.18 | square => 1.44 | plate => 7.6

end EdgeKind

/-- One edge of the heated wall, in coordinates `(r, x, s)`: `r` is the length along the edge, `x` and `s` are the
coordinates in the plane across it. The unit vectors `dirX`, `dirS` of this plane change only in the direction `dirE` of
the edge, as they do for an edge in a plane whose walls do not twist.
There are two cases. (a) The curvature of the edge is at most `rho`; for `rho = 0` it is straight. (b) It is a
rim around a duct whose cross-section is flat or bends towards the fluid; `top` is the height up to which the normals of
the duct are used. `corners` are finitely many places, such as the corners of a duct, that are left out.
`startHeated` and `endHeated` say whether the edge ends at a heated wall at right angles to it. Then the trial function
beyond the edge is cut off with the distance from this end (`Edge.cut`). How fluid and walls lie around the edge is said in
`EdgedWalls`. -/
structure Edge (D : Device) (rho h : ℝ) where
  kind : EdgeKind -- rim, square edge or thin plate
  length : ℝ -- the length of the edge
  length_pos : 0 < length
  base : ℝ → E3 -- the point of the edge
  dirE : ℝ → E3 -- the direction of the edge
  dirX : ℝ → E3 -- the direction of `x`
  dirS : ℝ → E3 -- the direction of `s`
  curvX : ℝ → ℝ -- `dirX' = curvX • dirE`
  curvS : ℝ → ℝ -- `dirS' = curvS • dirE`
  top : ℝ → ℝ -- height up to which the normals of a duct are used
  corners : Finset ℝ -- corners of a duct
  startHeated : Bool -- the edge begins at a heated wall
  endHeated : Bool -- the edge ends at a heated wall
  top_pos : ∀ r ∈ Ioo 0 length \ (corners : Set ℝ), 0 < top r
  measurable_curvX : Measurable curvX
  measurable_curvS : Measurable curvS
  measurable_top : Measurable top
  continuousOn_top : ContinuousOn top (Ioo 0 length \ (corners : Set ℝ))
  frame : ∀ r ∈ Ioo 0 length \ (corners : Set ℝ), Orthonormal ℝ ![dirE r, dirX r, dirS r]
  hasDerivAt_base : ∀ r ∈ Ioo 0 length \ (corners : Set ℝ), HasDerivAt base (dirE r) r
  hasDerivAt_dirX : ∀ r ∈ Ioo 0 length \ (corners : Set ℝ), HasDerivAt dirX (curvX r • dirE r) r
  hasDerivAt_dirS : ∀ r ∈ Ioo 0 length \ (corners : Set ℝ), HasDerivAt dirS (curvS r • dirE r) r
  shape : ((∀ r, curvX r ^ 2 + curvS r ^ 2 ≤ rho ^ 2) ∧ ∀ r, 2 * h ≤ top r) ∨
    (kind = EdgeKind.rim ∧ (∀ r, curvX r = 0) ∧ (∀ r, curvS r ≤ 0) ∧ ∀ r, ∀ s ∈ Ioo 0 (top r), 0 < 1 + curvS r * s)

/-- A curve with unit speed and a frame that does not twist, on the set `I`, with curvature at most `rho`. -/
structure IsArc (rho : ℝ) (base dirE dirX dirS : ℝ → E3) (curvX curvS : ℝ → ℝ) (I : Set ℝ) : Prop where
  frame : ∀ r ∈ I, Orthonormal ℝ ![dirE r, dirX r, dirS r]
  hasDerivAt_base : ∀ r ∈ I, HasDerivAt base (dirE r) r
  hasDerivAt_dirX : ∀ r ∈ I, HasDerivAt dirX (curvX r • dirE r) r
  hasDerivAt_dirS : ∀ r ∈ I, HasDerivAt dirS (curvS r • dirE r) r
  curv_le : ∀ r ∈ I, curvX r ^ 2 + curvS r ^ 2 ≤ rho ^ 2

namespace Edge

variable {D : Device} {rho h : ℝ} (e : Edge D rho h)

/-- The point with the coordinates `(r, x, s)`. -/
noncomputable def point (c : ℝ × ℝ × ℝ) : E3 := e.base c.1 + c.2.1 • e.dirX c.1 + c.2.2 • e.dirS c.1
/-- The places along the edge, without the corners of a duct. -/
def places : Set ℝ := Ioo 0 e.length \ (e.corners : Set ℝ)
/-- The coordinates of the fluid up to the distance `2 h` from the edge. -/
def chart : Set (ℝ × ℝ × ℝ) :=
  {c | c.1 ∈ e.places ∧ c.2 ∈ e.kind.fluid ∧ c.2.1 ^ 2 + c.2.2 ^ 2 < (2 * h) ^ 2 ∧ c.2.2 < e.top c.1}
/-- The limit for `d` at the place `r`: `h`, or the distance from a heated wall at which the edge ends. -/
noncomputable def cut (r : ℝ) : ℝ :=
  min h (min (if e.startHeated then r else h) (if e.endHeated then e.length - r else h))
/-- The coordinates of the region `E` beyond the edge in which the trial function is not zero. -/
def beyond : Set (ℝ × ℝ × ℝ) :=
  {c | c.1 ∈ e.places ∧ c.2 ∈ e.kind.beyond ∧ e.kind.dist c.2 < e.cut c.1 ∧ c.2.2 < e.top c.1}

/-- Open edge in a ball of radius `4 h`: no corners, no other part of the same edge in the ball, only one point in each plane across it. -/
structure Alone : Prop where
  corners : e.corners = ∅
  curv_le : ∀ r, e.curvX r ^ 2 + e.curvS r ^ 2 ≤ rho ^ 2
  plane : ∀ r ∈ Ioo 0 e.length, ∀ r' ∈ Ioo 0 e.length, dist (e.base r') (e.base r) < 4 * h →
    ⟪e.base r' - e.base r, e.dirE r⟫ = 0 → r' = r
  piece : ∀ r ∈ Ioo 0 e.length, ∀ r' ∈ Ioo 0 e.length, dist (e.base r') (e.base r) < 4 * h →
    ∀ t ∈ uIcc r r', dist (e.base t) (e.base r) < 4 * h

/-- Closed edge (such as the rim of a warm disk): periodic with period `length`, same ball condition. -/
structure ClosedAlone : Prop where
  arc : ∀ a b, IsArc rho e.base e.dirE e.dirX e.dirS e.curvX e.curvS (Ioo a b)
  corners : e.corners = ∅
  periodic : ∀ r, e.base (r + e.length) = e.base r ∧ e.dirE (r + e.length) = e.dirE r ∧
    e.dirX (r + e.length) = e.dirX r ∧ e.dirS (r + e.length) = e.dirS r
  plane : ∀ r r', dist (e.base r') (e.base r) < 4 * h → ⟪e.base r' - e.base r, e.dirE r⟫ = 0 →
    ∃ n : ℤ, r' = r + n * e.length
  piece : ∀ r r', dist (e.base r') (e.base r) < 4 * h →
    ∃ n : ℤ, ∀ t ∈ uIcc r (r' + n * e.length), dist (e.base t) (e.base r) < 4 * h

/-- Rim around a duct: constant axial direction `X0`, rim continuous and lying in a plane across `X0`, foot of each normal is nearest. -/
structure Duct : Prop where
  kind : e.kind = EdgeKind.rim
  cont : ContinuousOn e.base (Icc 0 e.length)
  dirX : ∃ X0 : E3, ∃ c0 : ℝ, ∀ r ∈ e.places, e.dirX r = X0 ∧ ⟪e.base r, X0⟫ = c0
  inj : InjOn e.base e.places
  foot : ∀ r ∈ e.places, ∀ s ∈ Ioo 0 (e.top r), ∀ r' ∈ e.places, s ≤ dist (e.base r + s • e.dirS r) (e.base r')

end Edge

/-- Heated walls with edges: each edge is `Alone`, `ClosedAlone` or a `Duct`, openings and cold walls are at ordinary
distance at least `h` from `G`, and on normals the height is the distance from `G`. One-to-one edge coordinates and the
glued Lipschitz function `delta` are proved from these geometric conditions, not assumed. -/
structure EdgedWalls (D : Device) (rho h : ℝ) extends Faces D rho h where
  /-- on normals the height is the distance from `G`, as in `Walls` -/
  dist_eq : ∀ y ∈ D.G, ∀ s ∈ Ioo 0 (len y), Metric.infDist (D.pos y - s • D.normal y) D.heatedPlace = s
  /-- (H4): openings and cold walls are at a distance of at least `h` from `G` -/
  apart : ∀ z ∈ D.Cold ∪ D.Op, h ≤ Metric.infDist (D.pos z) D.heatedPlace
  num : ℕ -- the number of edges
  edge : Fin num → Edge D rho h -- the edges
  /-- each edge satisfies the paper's condition: open edge, closed edge, or rim around a duct -/
  geom : ∀ i, (edge i).Alone ∨
    ((edge i).ClosedAlone ∧ (edge i).startHeated = false ∧ (edge i).endHeated = false) ∨
    ((edge i).Duct ∧ (edge i).startHeated = false ∧ (edge i).endHeated = false)
  fluid : ∀ i, (edge i).point '' (edge i).chart ⊆ D.Om
  wall : ∀ i, ∀ c : ℝ × ℝ × ℝ, c.1 ∈ (edge i).places → c.2 ∈ (edge i).kind.wall →
    c.2.1 ^ 2 + c.2.2 ^ 2 < (2 * h) ^ 2 → (edge i).point c ∈ D.pos '' D.walls
  heatedFace : ∀ i, ∀ r ∈ (edge i).places, ∀ x ∈ Ioo (-(2 * h)) 0, (edge i).point (r, x, 0) ∈ D.heatedPlace
  heatedSide : ∀ i, (edge i).kind = EdgeKind.square → ∀ r ∈ (edge i).places, ∀ s ∈ Ioo (-(2 * h)) 0,
    (edge i).point (r, 0, s) ∈ D.heatedPlace
  insulatedSide : ∀ i, (edge i).kind = EdgeKind.rim → ∀ r ∈ (edge i).places, ∀ x ∈ Ioo 0 (2 * h),
    (edge i).point (r, x, 0) ∈ D.pos '' D.Ins
  /-- if an edge starts or ends at a perpendicular heated wall, the distance from `G` is at most the distance to that end -/
  start_heated : ∀ i, (edge i).startHeated = true → ∀ c ∈ (edge i).chart,
    Metric.infDist ((edge i).point c) D.heatedPlace ≤ c.1
  end_heated : ∀ i, (edge i).endHeated = true → ∀ c ∈ (edge i).chart,
    Metric.infDist ((edge i).point c) D.heatedPlace ≤ (edge i).length - c.1
  /-- different edges are at least `4 h` apart (from the ball of radius `4 h`) -/
  separate : ∀ i j, i ≠ j → ∀ r ∈ (edge i).places, ∀ r' ∈ (edge j).places,
    4 * h ≤ dist ((edge i).base r) ((edge j).base r')
  near_open : 0 < num → IsOpen near -- when there are edges, the set of points on normals is open
  /-- points on normals within `2 h` of an edge lie in its coordinates, where the distance from `G` is at least `min planar cut` -/
  near_edge : ∀ i, ∀ r ∈ (edge i).places, ∀ x ∈ near, dist x ((edge i).base r) < 2 * h →
    ∃ c' ∈ (edge i).chart, (edge i).point c' = x ∧ c'.2.1 ^ 2 + c'.2.2 ^ 2 ≤ dist x ((edge i).base r) ^ 2 ∧
      min ((edge i).kind.planar c'.2) ((edge i).cut c'.1) ≤ Metric.infDist x D.heatedPlace
  /-- up to volume zero, each point of the fluid nearer than `h` to `G` lies on a normal or beyond an edge -/
  covered : ∀ᵐ x ∂volume.restrict D.Om, Metric.infDist x D.heatedPlace < h →
    x ∈ near ∨ ∃ i, ∃ c ∈ (edge i).chart, (edge i).point c = x ∧ c.2 ∈ (edge i).kind.beyond ∧
      c.2.1 ^ 2 + c.2.2 ^ 2 ≤ Metric.infDist x D.heatedPlace ^ 2 ∧
      ((edge i).kind.dist c.2 < (edge i).cut c.1 ∨ (edge i).cut c.1 = h)

/-- The total length `l` of the edges. -/
noncomputable def EdgedWalls.totalLength {D : Device} {rho h : ℝ} (W : EdgedWalls D rho h) : ℝ :=
  ∑ i, (W.edge i).length

/-! ### Definitions for the single results -/

open Real

/-- `S = tanh (k h' / (1 + h' / R)) - 2 ln 2 / (k R)`, with `rho = 1 / R`. -/
noncomputable def Sfun (rho k hp : ℝ) : ℝ := tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k

/-- `b = ((1 + h' / R) / (1 - 2 h' / R)) ^ (1/2)`, meant for `h' < R / 2`. Without edges it does not matter, because it
occurs only in products with a power of the length of the edges, which is then 0. -/
noncomputable def bfun (rho hp : ℝ) : ℝ := √((1 + hp * rho) / (1 - 2 * hp * rho))

/-- The right side of (5.4). `ll` is the total length of the edges. -/
noncomputable def jointBound (alpha mu AA ll c1 c2 rho PP k hp : ℝ) : ℝ :=
  1 / Sfun rho k hp ^ 2 * (2 / 3 * alpha * AA * k + PP / (12 * mu * alpha * k ^ 2) + c1 * alpha * ll) +
    bfun rho hp * c2 / (2 * k * Sfun rho k hp) * √(ll * PP / mu)

/-- The allowed pairs `(k, h')`: `k > 0`, `0 < h' ≤ h`, `S > 0`, and `h' < R / 2` if there are edges. -/
def allowed (rho h : ℝ) (edges : Prop) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ h ∧ (edges → 2 * p.2 * rho < 1) ∧ 0 < Sfun rho p.1 p.2}

/-- `q_* = (alpha A² P / (4 mu)) ^ (1/3)`. -/
noncomputable def qStar (alpha mu AA PP : ℝ) : ℝ := (alpha * AA ^ 2 * PP / (4 * mu)) ^ (1 / 3 : ℝ)

/-- The factor `K` of Theorem 5.2, for `P > 0`: the infimum of the right side of (5.4) over all allowed `k` and `h'`,
divided by `q_*`. `Paper.theorem_5_2_factor` shows that it is a smallest value, which is taken. -/
noncomputable def Kfactor (alpha mu AA ll c1 c2 rho h P : ℝ) (edges : Prop) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ jointBound alpha mu AA ll c1 c2 rho P p.1 p.2) '' allowed rho h edges) / qStar alpha mu AA P

/-- The hypotheses of Theorem 5.2. `rho` stands for `1 / R`, and `rho = 0` for `R = ∞`. Without edges
(`W.num = 0`) no bound on the temperature is asked. The walls are described up to a height `hW` that is at least `h`. With
edges the height `R / 2` is enough, because only heights `h' < R / 2` are used then. -/
structure JointCase (D : Device) (alpha mu rho h c1 c2 : ℝ) {hW : ℝ} (W : EdgedWalls D rho hW) (u : ℝ → E3 → E3)
    (T : ℝ → E3 → ℝ) (q P : ℝ) : Prop where
  alpha_pos : 0 < alpha
  mu_pos : 0 < mu
  rho_nonneg : 0 ≤ rho
  h_pos : 0 < h
  height : h ≤ hW ∨ (0 < W.num ∧ 1 ≤ 2 * hW * rho)
  flow : IsHeatFlow D alpha u T
  temp_mem : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1
  heat_mean : IsMean (heatRate D alpha T) q
  power_mean : IsMean (powerRate D mu u) P
  c1_pos : 0 < c1
  c2_pos : 0 < c2
  c1_ge : ∀ i, (W.edge i).kind.c1 ≤ c1
  c2_ge : ∀ i, (W.edge i).kind.c2 ≤ c2

/-- The heat that the fluid carries out through the openings, `∮ T u · n`. Where `T = 0` at the inlets, only the fluid that
leaves counts. -/
noncomputable def carriedOut (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (t : ℝ) : ℝ :=
  ∫ z in D.Op, T t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf

/-- `∮ T² u · n` over the openings, whose mean is `O` in the proof of Theorem 3.2. -/
noncomputable def carriedOutSq (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (t : ℝ) : ℝ :=
  ∫ z in D.Op, T t (D.pos z) ^ 2 * ⟪u t (D.pos z), D.normal z⟫ ∂D.surf

/-- The heat that is conducted into the fluid through the openings, in sum. It counts negative if heat is conducted out. -/
noncomputable def conductedIn (D : Device) (alpha : ℝ) (T : ℝ → E3 → ℝ) (t : ℝ) : ℝ :=
  alpha * ∫ z in D.Op, D.normalDeriv (T t) z ∂D.surf

/-- The volume of fluid that leaves per time. -/
noncomputable def outflow (D : Device) (u : ℝ → E3 → E3) (t : ℝ) : ℝ :=
  ∫ z in D.Op, max ⟪u t (D.pos z), D.normal z⟫ 0 ∂D.surf

/-- The conditions of Theorem 5.2 that do not speak of the temperature. -/
structure JointWalls (D : Device) (alpha mu rho h c1 c2 : ℝ) {hW : ℝ} (W : EdgedWalls D rho hW) : Prop where
  alpha_pos : 0 < alpha
  mu_pos : 0 < mu
  rho_nonneg : 0 ≤ rho
  h_pos : 0 < h
  height : h ≤ hW ∨ (0 < W.num ∧ 1 ≤ 2 * hW * rho)
  c1_pos : 0 < c1
  c2_pos : 0 < c2
  c1_ge : ∀ i, (W.edge i).kind.c1 ≤ c1
  c2_ge : ∀ i, (W.edge i).kind.c2 ≤ c2

/-- `w` is regular enough for the integrations by parts with its negative part `min (w, 0)`: the divergence theorem for
the fields `min (w, 0) ∇w` and `min (w, 0)² u`, and the fundamental theorem of calculus in time for
`∫ min (w, 0)²`. -/
structure IsRegularNeg (D : Device) (u : ℝ → E3 → E3) (w : ℝ → E3 → ℝ) : Prop where
  div_grad : ∀ t > 0, D.DivThm (fun x ↦ min (w t x) 0 • gradient (w t) x)
    fun z ↦ min (w t (D.pos z)) 0 * D.normalDeriv (w t) z
  div_flow : ∀ t > 0, D.DivThm (fun x ↦ (min (w t x) 0 ^ 2) • u t x)
    fun z ↦ min (w t (D.pos z)) 0 ^ 2 * ⟪u t (D.pos z), D.normal z⟫
  value_sq : ∀ t ≥ 0, IntegrableOn (fun x ↦ min (w t x) 0 ^ 2) D.Om
  grad_sq : ∀ t > 0, MemLp (gradient (w t)) 2 (volume.restrict D.Om)
  time : ∀ tau ≥ 0,
    IntervalIntegrable (fun t ↦ ∫ x in D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, min (w t x) 0 * deriv (fun r ↦ w r x) t
      = ((∫ x in D.Om, min (w tau x) 0 ^ 2) - ∫ x in D.Om, min (w 0 x) 0 ^ 2) / 2

/-- The temperature 1 on `G`, and `Tb` at the inlets and on the other walls that are not insulated. -/
noncomputable def topTemp (D : Device) (Tb : ℝ → D.Bd → ℝ) : ℝ → D.Bd → ℝ := fun t z ↦
  open Classical in if z ∈ D.G then 1 else Tb t z

/-- The hypotheses of Corollary 6.3 (a): uneven temperatures between 0 and 1, and the two solutions `T'`, `T''` with
which `T` is compared, for the same flow, inlets and outlets and with the same start. -/
structure UnevenCase (D : Device) (alpha : ℝ) (u : ℝ → E3 → E3) (In : ℝ → Set D.Bd) (Tb : ℝ → D.Bd → ℝ)
    (T T' T'' : ℝ → E3 → ℝ) : Prop where
  flow : IsHeatFlowWith D alpha u In Tb T
  flow' : IsHeatFlowWith D alpha u In (topTemp D Tb) T'
  flow'' : IsHeatFlowWith D alpha u In (unitTemp D) T''
  range : ∀ t > 0, ∀ z, 0 ≤ Tb t z ∧ Tb t z ≤ 1
  start : ∀ x ∈ D.Om, 0 ≤ T 0 x ∧ T 0 x ≤ 1
  start' : ∀ x ∈ D.Om, T' 0 x = T 0 x
  start'' : ∀ x ∈ D.Om, T'' 0 x = T 0 x
  regular' : IsRegularNeg D u fun t x ↦ T' t x - T t x
  regular'' : IsRegularNeg D u fun t x ↦ T' t x - T'' t x
  regular0 : IsRegularNeg D u fun t x ↦ 1 * T'' t x + 0
  regular1 : IsRegularNeg D u fun t x ↦ (-1) * T'' t x + 1

/-- Two fluids `D1`, `D2` and a solid wall `Sol` through which they exchange heat. The boundary of the solid consists of its
face to the first fluid (`Sol.G`), its face to the second fluid (`Sol.Cold`) and its insulated outer rim. `map1`, `map2`
take the heated walls of the fluids to these faces: the same places and areas, opposite normals. All other walls of the
fluids are insulated. Temperatures are counted so that the first fluid enters with 0 and the second with 1. `cap1`,
`cap2`, `capS` are heat capacities per volume. That the heat stored in the solid stays bounded is part of `solid`
(`IsRegular.bounded`). -/
structure TwoFluids (D1 D2 Sol : Device) (alpha1 alpha2 alphaS cap1 cap2 capS : ℝ) (u1 u2 : ℝ → E3 → E3)
    (In1 : ℝ → Set D1.Bd) (In2 : ℝ → Set D2.Bd) (T1 T2 TS : ℝ → E3 → ℝ) where
  map1 : D1.Bd → Sol.Bd
  map2 : D2.Bd → Sol.Bd
  measurePreserving1 : MeasurePreserving map1 (D1.surf.restrict D1.G) (Sol.surf.restrict Sol.G)
  measurePreserving2 : MeasurePreserving map2 (D2.surf.restrict D2.G) (Sol.surf.restrict Sol.Cold)
  pos1 : ∀ z ∈ D1.G, Sol.pos (map1 z) = D1.pos z ∧ Sol.normal (map1 z) = -D1.normal z
  pos2 : ∀ z ∈ D2.G, Sol.pos (map2 z) = D2.pos z ∧ Sol.normal (map2 z) = -D2.normal z
  disjoint_fluids : Disjoint D1.Om D2.Om
  disjoint_solid1 : Disjoint D1.Om Sol.Om
  disjoint_solid2 : Disjoint D2.Om Sol.Om
  disjoint_faces : Disjoint D1.heatedPlace D2.heatedPlace
  cold1 : D1.Cold = ∅
  cold2 : D2.Cold = ∅
  open_solid : Sol.Op = ∅
  alpha1_pos : 0 < alpha1
  alpha2_pos : 0 < alpha2
  alphaS_pos : 0 < alphaS
  cap1_pos : 0 < cap1
  cap2_pos : 0 < cap2
  capS_pos : 0 < capS
  /-- the first fluid enters with the temperature 0 -/
  flow1 : IsHeatFlowWith D1 alpha1 u1 In1 (fun t z ↦ D1.G.indicator (fun z ↦ T1 t (D1.pos z)) z) T1
  /-- the second fluid enters with the temperature 1 -/
  flow2 : IsHeatFlowWith D2 alpha2 u2 In2 (fun t z ↦ open Classical in if z ∈ D2.G then T2 t (D2.pos z) else 1) T2
  /-- conduction in the solid, without a source -/
  solid : IsHeatFlowWith Sol alphaS (fun _ _ ↦ 0) (fun _ ↦ ∅) (fun t z ↦ TS t (Sol.pos z)) TS
  /-- the temperature is continuous at the faces -/
  temp1 : ∀ t > 0, ∀ z ∈ D1.G, TS t (D1.pos z) = T1 t (D1.pos z)
  temp2 : ∀ t > 0, ∀ z ∈ D2.G, TS t (D2.pos z) = T2 t (D2.pos z)
  /-- the flux of heat is continuous at the faces, up to area zero -/
  flux1 : ∀ t > 0, ∀ᵐ z ∂D1.surf, z ∈ D1.G →
    cap1 * alpha1 * D1.normalDeriv (T1 t) z = -(capS * alphaS * Sol.normalDeriv (TS t) (map1 z))
  flux2 : ∀ t > 0, ∀ᵐ z ∂D2.surf, z ∈ D2.G →
    cap2 * alpha2 * D2.normalDeriv (T2 t) z = -(capS * alphaS * Sol.normalDeriv (TS t) (map2 z))
  start1 : ∀ x ∈ D1.Om, 0 ≤ T1 0 x ∧ T1 0 x ≤ 1
  start2 : ∀ x ∈ D2.Om, 0 ≤ T2 0 x ∧ T2 0 x ≤ 1
  startS : ∀ x ∈ Sol.Om, 0 ≤ TS 0 x ∧ TS 0 x ≤ 1
  regular10 : IsRegularNeg D1 u1 fun t x ↦ 1 * T1 t x + 0
  regular20 : IsRegularNeg D2 u2 fun t x ↦ 1 * T2 t x + 0
  regularS0 : IsRegularNeg Sol (fun _ _ ↦ 0) fun t x ↦ 1 * TS t x + 0
  regular11 : IsRegularNeg D1 u1 fun t x ↦ (-1) * T1 t x + 1
  regular21 : IsRegularNeg D2 u2 fun t x ↦ (-1) * T2 t x + 1
  regularS1 : IsRegularNeg Sol (fun _ _ ↦ 0) fun t x ↦ (-1) * TS t x + 1

/-- The fluid fills the space of height `H` between a hot plate below and a cold plate above, both with the shape
`base`, and insulated side walls at right angles to the plates. There are no openings. The area on the plates is the area
in the plane. -/
structure PlateGap (D : Device) (H : ℝ) where
  /-- the shape of the plates -/
  base : Set (ℝ × ℝ)
  measurable_base : MeasurableSet base
  height_pos : 0 < H
  region : D.Om = {x : E3 | (x 0, x 1) ∈ base ∧ 0 < x 2 ∧ x 2 < H}
  no_openings : D.Op = ∅
  hot_place : D.heatedPlace = {x : E3 | (x 0, x 1) ∈ base ∧ x 2 = 0}
  cold_place : D.pos '' D.Cold = {x : E3 | (x 0, x 1) ∈ base ∧ x 2 = H}
  hot_normal : ∀ z ∈ D.G, D.normal z = -EuclideanSpace.single 2 1
  cold_normal : ∀ z ∈ D.Cold, D.normal z = EuclideanSpace.single 2 1
  side_normal : ∀ z ∈ D.Ins, D.normal z 2 = 0
  hot_area : (D.surf.restrict D.G).map (fun z ↦ (D.pos z 0, D.pos z 1)) = volume.restrict base
  cold_area : (D.surf.restrict D.Cold).map (fun z ↦ (D.pos z 0, D.pos z 1)) = volume.restrict base

/-- The Boussinesq equations: `buoy` stands for `ρ g β D`, the force of buoyancy per volume for the temperature difference
`D`, `press` for the pressure, `dens` for the density, and `force` for any further body force per volume (such as the
Coriolis force in a rotating cell) whose long-time mean work on the fluid is zero. The divergence theorem holds for the
fields in the balance of kinetic energy, and the fundamental theorem of calculus in time for the kinetic energy, which is
finite at the start. -/
structure IsBoussinesq (D : Device) (mu dens buoy : ℝ) (u : ℝ → E3 → E3) (T press : ℝ → E3 → ℝ)
    (force : ℝ → E3 → E3) : Prop where
  dens_pos : 0 < dens
  smooth : ∀ t > 0, ContDiffOn ℝ 2 (u t) D.Om
  press_smooth : ∀ t > 0, ContDiffOn ℝ 1 (press t) D.Om
  time : ∀ t > 0, ∀ x ∈ D.Om, DifferentiableAt ℝ (fun r ↦ u r x) t
  momentum : ∀ t > 0, ∀ x ∈ D.Om, ∀ i : Fin 3,
    dens * (deriv (fun r ↦ u r x i) t + fderiv ℝ (u t) x (u t x) i)
      = -fderiv ℝ (press t) x (EuclideanSpace.single i 1) + mu * divergence (gradient fun y ↦ u t y i) x
        + (if i = 2 then buoy * T t x else 0) + force t x i
  work_int : ∀ t > 0, IntegrableOn (fun x ↦ ⟪u t x, force t x⟫) D.Om
  work_zero : IsMean (fun t ↦ ∫ x in D.Om, ⟪u t x, force t x⟫) 0
  div_energy : ∀ t > 0, D.DivThm (fun x ↦ (‖u t x‖ ^ 2) • u t x)
    fun z ↦ ‖u t (D.pos z)‖ ^ 2 * ⟪u t (D.pos z), D.normal z⟫
  div_press : ∀ t > 0, D.DivThm (fun x ↦ press t x • u t x)
    fun z ↦ press t (D.pos z) * ⟪u t (D.pos z), D.normal z⟫
  /-- `stress` stands for the boundary values of twice the rate of strain. Where `u = 0` the term with it is 0 -/
  div_stress : ∀ t > 0, ∃ stress : D.Bd → Matrix (Fin 3) (Fin 3) ℝ,
    D.DivThm (fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j, 2 * strain (u t) x i j * u t x j)
      fun z ↦ ∑ i, ∑ j, stress z i j * u t (D.pos z) j * D.normal z i
  start_sq : MemLp (u 0) 2 (volume.restrict D.Om)
  energy_time : ∀ tau ≥ 0,
    IntervalIntegrable (fun t ↦ ∫ x in D.Om, ⟪u t x, deriv (fun r ↦ u r x) t⟫) volume 0 tau ∧
    ∫ t in (0 : ℝ)..tau, ∫ x in D.Om, ⟪u t x, deriv (fun r ↦ u r x) t⟫
      = ((∫ x in D.Om, ‖u tau x‖ ^ 2) - ∫ x in D.Om, ‖u 0 x‖ ^ 2) / 2

/-- The limits of Theorems 3.2, 4.1, 5.1 and 5.2 for the heat `q` at the power `P`, each of them for a device whose heated
walls are as the theorem asks: without edges and flat or bent towards the fluid (`Walls D 0 h`), such walls with edges,
walls without edges that bend away from the fluid, and walls with edges and curvature. -/
def LimitsHold (D : Device) (alpha mu h q P : ℝ) : Prop :=
  (Walls D 0 h → ∀ k > 0, q ≤ alpha * D.area * k * ((1 - Real.tanh (k * h) ^ 2 / 3) / Real.tanh (k * h))
    + P / (12 * mu * alpha * k ^ 2 * Real.tanh (k * h) ^ 2)) ∧
  (Walls D 0 h → 0 < P → q ≤ qStar alpha mu D.area P *
    (Real.cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
      Real.sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2) ∧
  (∀ W : EdgedWalls D 0 h, ∀ c1 c2 : ℝ, 0 ≤ c1 → 0 ≤ c2 → (∀ i, (W.edge i).kind.c1 ≤ c1) →
    (∀ i, (W.edge i).kind.c2 ≤ c2) →
    (∀ k > 0, q ≤ alpha * D.area * k * ((1 - Real.tanh (k * h) ^ 2 / 3) / Real.tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * Real.tanh (k * h) ^ 2)
      + c1 * alpha * W.totalLength / Real.tanh (k * h) ^ 2
      + c2 / (2 * k * Real.tanh (k * h)) * √(W.totalLength * P / mu)) ∧
    (0 < P → q ≤ (qStar alpha mu D.area P + c2 * √(alpha * W.totalLength * qStar alpha mu D.area P)
        + c1 * alpha * W.totalLength) *
      (Real.cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        Real.sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2)) ∧
  (∀ R > 0, Walls D (1 / R) h →
    (∀ k > 0, 0 < tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R) →
      q ≤ 1 / (tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R)) ^ 2 *
        (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2))) ∧
    (0 < P → ∀ lam : ℝ, lam = alpha * D.area / qStar alpha mu D.area P →
      0 < tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R →
      q ≤ qStar alpha mu D.area P / (tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R) ^ 2)) ∧
  (∀ rho hW : ℝ, 0 ≤ rho → ∀ W : EdgedWalls D rho hW, h ≤ hW ∨ (0 < W.num ∧ 1 ≤ 2 * hW * rho) →
    ∀ c1 c2 : ℝ, 0 < c1 → 0 < c2 → (∀ i, (W.edge i).kind.c1 ≤ c1) → (∀ i, (W.edge i).kind.c2 ≤ c2) →
    (∀ p ∈ allowed rho h (0 < W.num), q ≤ jointBound alpha mu D.area W.totalLength c1 c2 rho P p.1 p.2) ∧
    (0 < P → q ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P))

end HeatLimit
