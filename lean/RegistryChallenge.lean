-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A limit on the heat that a flow takes from walls, for a given dissipated power

The definitions and the compared theorems. This file imports Mathlib only and has open proofs. The library in
`HeatLimit/` proves the theorems, in `HeatLimit/Paper.lean`. The numbers are those of version 1 of the paper.

The number `1 / R` of the paper is written `rho`, with `rho = 0` for `R = ∞`. An integral of a function that is not
integrable has the value 0 in Lean, so the structures below ask for integrability where it matters.

The comments of this file name all conditions. Conditions that stand in the definitions and are not proved for concrete
domains: the divergence theorem for the fields that are named in `IsRegular`, `IsRegularNeg` and `IsBoussinesq`, and the
fundamental theorem of calculus in time there ("regular enough for the integrations by parts"); the volume element in
normal coordinates (`Faces.tube`); and, in Corollary 6.3, the comparison solutions with their mean heats. For walls with
edges, both the one-to-one edge coordinates up to `2 h` (for `h < R / 2`) and the glued Lipschitz function `delta` in
space are proved in `HeatLimit/OwnSteps.lean` from the coordinate conditions of `EdgedWalls`, which include three facts
the paper reads off from its ball condition (`near_open`, `near_edge`, and `covered` for heated ends).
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

namespace HeatLimit.Paper

open MeasureTheory Set Filter Topology Real HeatLimit
open scoped ENNReal NNReal RealInnerProductSpace

variable {D : Device} {alpha mu h : ℝ} {u : ℝ → E3 → E3} {T : ℝ → E3 → ℝ} {q P : ℝ}

/-- Lemma 3.1. For `k > 0`, `0 < h ≤ ∞`, a function `J ≥ 0` on `(0, h)` that does not increase and a function `f` with
`f 0 = 0` that is absolutely continuous on `[0, h)`, that is on `[0, b]` for every `b < h`,
`2 k ∫ g f² J ≤ ∫ f'² J` with `g s = k sech² (k s)`, as an inequality between numbers in `[0, ∞]` (for `h ≤ 0` both sides
are 0). For `J = 1`, `h = ∞` and `f s = tanh (k s)` both sides are finite and equal. -/
theorem lemma_3_1 (k : ℝ) (hk : 0 < k) :
    (∀ (h : EReal) (J f : ℝ → ℝ), (∀ s ∈ seg h, 0 ≤ J s) → AntitoneOn J (seg h) → f 0 = 0 →
      (∀ b ∈ seg h, AbsolutelyContinuousOnInterval f 0 b) →
      2 * ENNReal.ofReal k * ∫⁻ s in seg h, ENNReal.ofReal (k / cosh (k * s) ^ 2 * f s ^ 2 * J s)
        ≤ ∫⁻ s in seg h, ENNReal.ofReal (deriv f s ^ 2 * J s)) ∧
    IntegrableOn (fun s ↦ k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun s ↦ deriv (fun r ↦ tanh (k * r)) s ^ 2) (Ioi 0) ∧
    2 * k * ∫ s in Ioi (0 : ℝ), k / cosh (k * s) ^ 2 * tanh (k * s) ^ 2
      = ∫ s in Ioi (0 : ℝ), deriv (fun r ↦ tanh (k * r)) s ^ 2 := by sorry

/-- Theorem 3.2, inequality (3.2) for all `k > 0` and inequality (3.3) for `P > 0`, for heated walls without edges that are
flat or bend towards the fluid.
`q_* = (alpha A² P / (4 mu)) ^ (1/3)` is `qStar`, and `λ = alpha A / q_*`. -/
theorem theorem_3_2 (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) :
    (∀ k > 0, q ≤ alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) ∧
    (0 < P → q ≤ qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2) := by sorry

/-- Proposition 3.3, for the walls of Theorem 3.2. There are no cold walls, `0 ≤ T ≤ 1` at the openings, and at each
time no heat is conducted through the openings in sum. This last condition is an idealization, as the paper says, see
`proposition_3_3_conduction`. `V > 0` is the mean volume of fluid that leaves per time. Then `q` is also the mean of the
heat that leaves with the fluid, so `ε = q / V` is the mean temperature of the leaving fluid, `0 ≤ ε ≤ 1`, and the
limits (3.2) and (3.3) hold with the factor `1 - ε / 2` on the right side. -/
theorem proposition_3_3 {V : ℝ} (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hT : ∀ t > 0, ∀ z ∈ D.Op, 0 ≤ T t (D.pos z) ∧ T t (D.pos z) ≤ 1)
    (hinlet : ∀ t > 0, conductedIn D alpha T t = 0)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    (hVpos : 0 < V) :
    IsMean (carriedOut D u T) q ∧ (0 ≤ q / V ∧ q / V ≤ 1) ∧
    (∀ k > 0, q ≤ (1 - q / V / 2) * (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2))) ∧
    (0 < P → q ≤ (1 - q / V / 2) * (qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2)) := by sorry

/-- The remark after Proposition 3.3: heat may be conducted out through the openings, but in sum not in. The walls are
those of Theorem 3.2, there are no cold walls, `0 ≤ T ≤ 1` at the openings, and `V > 0` is the mean volume of fluid that
leaves per time. `E` is the mean of the heat that leaves with the fluid, and `ε = E / V`. Then `q ≥ E = ε V`, and the
mean `O` of `∮ T² u · n` is at least `ε² V`, if it exists. For `q > 0` and `η = ε² V / q` we have `η ≤ 1`, and the
limits (3.2) and (3.3) hold with the factor `1 - η / 2`. -/
theorem proposition_3_3_conduction {V E : ℝ} (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hCold : D.Cold = ∅)
    (hT : ∀ t > 0, ∀ z ∈ D.Op, 0 ≤ T t (D.pos z) ∧ T t (D.pos z) ≤ 1)
    (hinlet : ∀ t > 0, conductedIn D alpha T t ≤ 0)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hV : IsMean (outflow D u) V)
    (hVpos : 0 < V) (hE : IsMean (carriedOut D u T) E) :
    E ≤ q ∧ (∀ O, IsMean (carriedOutSq D u T) O → (E / V) ^ 2 * V ≤ O) ∧
    (0 < q → (E / V) ^ 2 * V / q ≤ 1 ∧
    (∀ k > 0, q ≤ (1 - (E / V) ^ 2 * V / q / 2) *
      (alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
        + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2))) ∧
    (0 < P → q ≤ (1 - (E / V) ^ 2 * V / q / 2) * (qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2))) := by sorry

/-- Theorem 4.1, inequality (4.1) for all `k > 0` and inequality (4.2) for `P > 0`, for walls that are flat or bend towards the fluid, with rims, square edges
and edges of thin plates, if `0 ≤ T ≤ 1`. The constants of the three kinds are `EdgeKind.c1` and `EdgeKind.c2`:
0.60 and 1.18 for rims, 0.60 and 1.44 for square edges, 1.21 and 7.6 for thin plates. `c1`, `c2` are the largest ones of
the kinds that occur, or any larger numbers. -/
theorem theorem_4_1 (W : EdgedWalls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hT : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1' : ∀ i, (W.edge i).kind.c1 ≤ c1) (hc2' : ∀ i, (W.edge i).kind.c2 ≤ c2) :
    (∀ k > 0, q ≤ alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)
      + c1 * alpha * W.totalLength / tanh (k * h) ^ 2
      + c2 / (2 * k * tanh (k * h)) * √(W.totalLength * P / mu)) ∧
    (0 < P → q ≤ (qStar alpha mu D.area P + c2 * √(alpha * W.totalLength * qStar alpha mu D.area P)
        + c1 * alpha * W.totalLength) *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2) := by sorry

/-- Step 1 of the proof of Theorem 4.1, in the plane across an edge: there is no jump at the borders of the region beyond
the edge. `kd.planar` takes the place of the distance from `G`. It has a Lipschitz constant, it is `d` beyond the edge, the
height over the face `s = 0`, `x ≤ 0` (for a thin plate on both sides), and for a square edge the distance `x` from the
second face. -/
theorem trial_functions_fit (kd : EdgeKind) :
    (∃ C, LipschitzWith C kd.planar) ∧ (∀ p ∈ kd.beyond, kd.planar p = kd.dist p) ∧
    (∀ p : ℝ × ℝ, p.1 ≤ 0 → (kd ≠ EdgeKind.plate → 0 ≤ p.2) → kd.planar p = |p.2|) ∧
    (kd = EdgeKind.square → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 ≤ 0 → kd.planar p = p.1) := by sorry

/-- Appendix A, the constants of Theorem 4.1. The integrals are `N₁ = ∫ z sech⁴ z = (2/3) ln 2 - 1/6`,
`M = ∫ z (1 - tanh z)² = π²/12 - ln 2`, `N₃ = ∫ z³ sech⁴ z = (3/4) ζ(3) - ln 2` with the series for `ζ(3)`, all from 0 to
infinity, and for `0 < γ < 1` the integrals `𝒯 / γ = π + 2 artanh γ`, written with the logarithm, and `Θ`. The numbers
formed with them are at most `c₁` and `c₂` of rims, square edges and thin plates, with `γ = 0.473`. -/
theorem appendix_A_constants :
    (IntegrableOn (fun z : ℝ ↦ z / cosh z ^ 4) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z / cosh z ^ 4 = 2 / 3 * log 2 - 1 / 6) ∧
    (IntegrableOn (fun z : ℝ ↦ z * (1 - tanh z) ^ 2) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z * (1 - tanh z) ^ 2 = π ^ 2 / 12 - log 2) ∧
    (IntegrableOn (fun z : ℝ ↦ z ^ 3 / cosh z ^ 4) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z ^ 3 / cosh z ^ 4 = 3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) ∧
    (∀ gam : ℝ, 0 < gam → gam < 1 →
      (IntegrableOn (fun tau : ℝ ↦ 1 / √(tau * |tau - (1 - gam ^ 2)|)) (Ioo 0 1) ∧
        ∫ tau in Ioo (0 : ℝ) 1, 1 / √(tau * |tau - (1 - gam ^ 2)|) = π + log ((1 + gam) / (1 - gam))) ∧
      ∫ beta in (-(π / 2))..(π / 2), (sin beta ^ 2 + cos beta ^ 2 / gam ^ 2) ^ 2
        = 3 * π / 8 * (1 + 1 / gam ^ 4) + π / 4 / gam ^ 2) ∧
    (2 * (2 / 3 * log 2 - 1 / 6) ≤ EdgeKind.rim.c1 ∧ 4 * √(2 * (π ^ 2 / 12 - log 2) / 3) ≤ EdgeKind.rim.c2) ∧
    (2 * (2 / 3 * log 2 - 1 / 6) ≤ EdgeKind.square.c1 ∧ 4 * √(π ^ 2 / 12 - log 2) ≤ EdgeKind.square.c2) ∧
    (π / 2 * (2 / 3 * log 2 - 1 / 6) * (gammaPlate + 1 / gammaPlate) ≤ EdgeKind.plate.c1 ∧
      4 / √3 * √(gammaPlate * (3 / 4 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - log 2) *
          (3 * π / 8 * (1 + 1 / gammaPlate ^ 4) + π / 4 / gammaPlate ^ 2)) *
        (gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate)))) ≤ EdgeKind.plate.c2) := by sorry

/-- The remark after Theorem 4.1: if `0 ≤ T ≤ 1` holds at the start, it holds at all times. This is the maximum principle,
here proved from the integrations by parts with the negative parts of `T` and `1 - T`, for which `T` has to be regular
enough (`h0`, `h1`). -/
theorem temperature_range (halpha : 0 < alpha) (hF : IsHeatFlow D alpha u T)
    (h0 : IsRegularNeg D u fun t x ↦ 1 * T t x + 0) (h1 : IsRegularNeg D u fun t x ↦ (-1) * T t x + 1)
    (hstart : ∀ x ∈ D.Om, 0 ≤ T 0 x ∧ T 0 x ≤ 1) : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1 := by sorry

/-- "The start does not matter" (after the proof of Theorem 4.1), for all walls of Theorem 5.2: two temperatures for the
same flow, the same inlets and outlets and the same temperatures at the walls and in the entering fluid have the same
mean heat, if both means and the mean power exist and the difference of the two is regular enough (`hreg`). -/
theorem start_does_not_matter {rho : ℝ} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ} {T1 T2 : ℝ → E3 → ℝ} {q1 q2 : ℝ}
    (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2)
    (hreg : IsRegular D u fun t x ↦ T1 t x - T2 t x)
    (hq1 : IsMean (heatRate D alpha T1) q1) (hq2 : IsMean (heatRate D alpha T2) q2)
    (hP : IsMean (powerRate D mu u) P) : q1 = q2 := by sorry

/-- Theorem 5.1 for walls without edges that may bend away from the fluid with principal radii of curvature of at least `R`:
inequality (5.1) for every `k > 0` with `S > 0`, and inequality (5.2) for `P > 0`, if the bracket in it is positive. -/
theorem theorem_5_1 {R : ℝ} (hR : 0 < R) (W : Walls D (1 / R) h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) :
    (∀ k > 0, 0 < tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R) →
      q ≤ 1 / (tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R)) ^ 2 *
        (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2))) ∧
    (0 < P → ∀ lam : ℝ, lam = alpha * D.area / qStar alpha mu D.area P →
      0 < tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R →
      q ≤ qStar alpha mu D.area P / (tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R) ^ 2) := by sorry

/-- Theorem 5.2 for walls that may have edges and may bend away from the fluid, `rho = 1 / R`, or `rho = 0` for `R = ∞`:
inequality (5.4) for all allowed `k` and `h'`, and `q ≤ K q_*` for `P > 0`. With edges `0 ≤ T ≤ 1` is asked. -/
theorem theorem_5_2 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P) :
    (∀ k hp : ℝ, 0 < k → 0 < hp → hp ≤ h → (0 < W.num → 2 * hp * rho < 1) →
      0 < tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k →
      q ≤ 1 / (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k) ^ 2 *
          (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2) + c1 * alpha * W.totalLength)
        + √((1 + hp * rho) / (1 - 2 * hp * rho)) * c2 /
          (2 * k * (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k)) * √(W.totalLength * P / mu)) ∧
    (0 < P → q ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) := by sorry

/-- Theorem 5.2, the factor `K` for given walls and every `P > 0`. (a) The right side of (5.4) has a smallest value over
all allowed `k` and `h'`, which is taken, and `K` is this value divided by `q_*`. (b) `K` does not grow with `P`. (c)
The explicit bound (5.6), for every `h'` with `0 < h' ≤ h`, with edges `h' < R / 2`, for which the bracket in the
denominator is positive. No flow is needed here. -/
theorem theorem_5_2_factor {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointWalls D alpha mu rho h c1 c2 W)
    (hP : 0 < P) :
    IsLeast ((fun p : ℝ × ℝ ↦ jointBound alpha mu D.area W.totalLength c1 c2 rho P p.1 p.2) ''
        allowed rho h (0 < W.num))
      (Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) ∧
    (∀ P' ≥ P, Kfactor alpha mu D.area W.totalLength c1 c2 rho h P' (0 < W.num)
      ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num)) ∧
    (∀ lam hp : ℝ, lam = alpha * D.area / qStar alpha mu D.area P → 0 < hp → hp ≤ h →
      (0 < W.num → 2 * hp * rho < 1) → 0 < tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho →
      Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num)
        ≤ (1 + bfun rho hp * c2 * √(lam * W.totalLength / D.area) + c1 * lam * W.totalLength / D.area) /
          (tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho) ^ 2) := by sorry

/-- The last sentence of Theorem 5.2: with a larger distance `h` and a larger radius `R` (a smaller `rho = 1 / R`) the factor
`K` is the same or smaller, for `P > 0`. `AA` is the area, `ll` the length of the edges; it is positive if there are edges
and 0 if there are none. -/
theorem theorem_5_2_monotone {AA ll rho rho' h' c1 c2 : ℝ} {edges : Prop} (halpha : 0 < alpha) (hmu : 0 < mu)
    (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho' : 0 ≤ rho') (hle : rho' ≤ rho) (hh : 0 < h) (hhle : h ≤ h')
    (hP : 0 < P) (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    Kfactor alpha mu AA ll c1 c2 rho' h' P edges ≤ Kfactor alpha mu AA ll c1 c2 rho h P edges := by sorry

/-- The title and the introduction: eight times the power at most doubles the limit `K q_*`, for `P > 0`. This is a statement
on the limit and not on the heat itself. -/
theorem eight_times_the_power {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW}
    (H : JointWalls D alpha mu rho h c1 c2 W) (hP : 0 < P) :
    Kfactor alpha mu D.area W.totalLength c1 c2 rho h (8 * P) (0 < W.num) * qStar alpha mu D.area (8 * P)
      ≤ 2 * (Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) := by sorry

/-- Corollary 6.1, under the hypotheses of Theorem 5.2 and for `P > 0`: `St ≤ (K / 2) (f / Pr) ^ (1/3)`, with a
reference velocity `U > 0`, the Stanton number `St = q / (U A)`, the friction factor `f = 2 P / (ρ U³ A)` and the
Prandtl number `Pr = mu / (ρ alpha)`. `dens` is the density `ρ`. -/
theorem corollary_6_1 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P)
    (hPpos : 0 < P) {U dens St f Pr : ℝ} (hU : 0 < U) (hdens : 0 < dens) (hSt : St = q / (U * D.area))
    (hf : f = 2 * P / (dens * U ^ 3 * D.area)) (hPr : Pr = mu / (dens * alpha)) :
    St ≤ 1 / 2 * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * (f / Pr) ^ (1 / 3 : ℝ) := by sorry

/-- Corollary 6.2, inequality (6.2), under the hypotheses of Theorem 5.2 and for `P > 0`: a lower bound for `A² P` if a
heat `Q > 0` per time is taken from the walls. `rhoc` is the heat capacity per volume and `Dt` the difference of
temperature. -/
theorem corollary_6_2 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc)
    (hDt : 0 < Dt) (H : JointCase D alpha mu rho h c1 c2 W u T (Q / (rhoc * Dt)) P) (hPpos : 0 < P) :
    4 * mu / (alpha * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) ^ 3) * (Q / (rhoc * Dt)) ^ 3
      ≤ D.area ^ 2 * P := by sorry

/-- Corollary 6.2, inequality (6.3), for a heat `Q > 0`, under the hypotheses of Theorem 3.2, also for `P = 0`. -/
theorem corollary_6_2_without_power (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc) (hDt : 0 < Dt)
    (hq0 : q = Q / (rhoc * Dt)) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {t : ℝ}
    (ht : t = tanh (q * h / (alpha * D.area))) :
    4 * mu / alpha * q ^ 3 * (t ^ 3 + 3 * t ^ 2 - 3 * t) ≤ D.area ^ 2 * P := by sorry

/-- Corollary 6.3 (a): uneven temperatures between 0 and 1, at the start too (`UnevenCase`). The limits of Theorems 3.2, 4.1, 5.1 and 5.2 hold for the mean
heat `q`, for walls as these theorems ask. `T'` and `T''` are the two solutions with which `T` is compared in the proof. They
and their mean heats `q'` and `q''` are given, and `q ≤ q' ≤ q''`. -/
theorem corollary_6_3_a {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ} {T' T'' : ℝ → E3 → ℝ} {q' q'' : ℝ}
    (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) (hmu : 0 < mu) (hh : 0 < h)
    (hq : IsMean (heatRate D alpha T) q) (hq' : IsMean (heatRate D alpha T') q')
    (hq'' : IsMean (heatRate D alpha T'') q'') (hP : IsMean (powerRate D mu u) P) :
    q ≤ q' ∧ q' ≤ q'' ∧ LimitsHold D alpha mu h q P := by sorry

/-- Corollary 6.3 (b): two fluids on the two sides of a solid wall. Temperatures are counted from the entering
temperature of the first fluid, 0, to that of the second, 1. At the start all temperatures, also in the solid, lie
between 0 and 1. The limits of Theorems 3.2, 4.1, 5.1 and 5.2 hold for the mean heat `q1` that the first fluid takes up
and for the mean heat `q2` that the second one gives off, each with its own area, power and distances and for walls as
these theorems ask. `T1'`, `T2'` are the solutions of the comparison in (a), one for each side; the second one is
counted downward. They and their mean heats are given. -/
theorem corollary_6_3_b {D1 D2 Sol : Device} {alpha1 alpha2 alphaS cap1 cap2 capS mu1 mu2 h1 h2 : ℝ}
    {u1 u2 : ℝ → E3 → E3} {In1 : ℝ → Set D1.Bd} {In2 : ℝ → Set D2.Bd} {T1 T2 TS T1' T2' : ℝ → E3 → ℝ}
    {q1 q2 q1' q2' P1 P2 : ℝ}
    (H : TwoFluids D1 D2 Sol alpha1 alpha2 alphaS cap1 cap2 capS u1 u2 In1 In2 T1 T2 TS)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hs1 : IsHeatFlowWith D1 alpha1 u1 In1 (unitTemp D1) T1') (hs2 : IsHeatFlowWith D2 alpha2 u2 In2 (unitTemp D2) T2')
    (h01 : ∀ x ∈ D1.Om, T1' 0 x = T1 0 x) (h02 : ∀ x ∈ D2.Om, T2' 0 x = 1 - T2 0 x)
    (hr1 : IsRegularNeg D1 u1 fun t x ↦ T1' t x - T1 t x)
    (hr2 : IsRegularNeg D2 u2 fun t x ↦ T2' t x - ((-1) * T2 t x + 1))
    (hr10 : IsRegularNeg D1 u1 fun t x ↦ 1 * T1' t x + 0) (hr11 : IsRegularNeg D1 u1 fun t x ↦ (-1) * T1' t x + 1)
    (hr20 : IsRegularNeg D2 u2 fun t x ↦ 1 * T2' t x + 0) (hr21 : IsRegularNeg D2 u2 fun t x ↦ (-1) * T2' t x + 1)
    (hq1 : IsMean (heatRate D1 alpha1 T1) q1) (hq2 : IsMean (fun t ↦ -heatRate D2 alpha2 T2 t) q2)
    (hq1' : IsMean (heatRate D1 alpha1 T1') q1') (hq2' : IsMean (heatRate D2 alpha2 T2') q2')
    (hP1 : IsMean (powerRate D1 mu1 u1) P1) (hP2 : IsMean (powerRate D2 mu2 u2) P2) :
    LimitsHold D1 alpha1 mu1 h1 q1 P1 ∧ LimitsHold D2 alpha2 mu2 h2 q2 P2 := by sorry

/-- Corollary 6.4: dissolved substances with the diffusivity `alpha`, for the walls of Theorem 5.2, `C > 0` and `P > 0`. With
edges the concentration has to lie between 0 and `C`. Uptake: the concentration is `C` at `G` and 0 in the
entering fluid and at the other walls that are not tight; `M` is the mean amount that is taken up per time. Absorption: it
is 0 at `G` and `C` in the entering fluid and at these walls; `M` is the mean amount that `G` absorbs per time. -/
theorem corollary_6_4 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointWalls D alpha mu rho h c1 c2 W) {C M : ℝ}
    (hC : 0 < C) {In : ℝ → Set D.Bd} {conc : ℝ → E3 → ℝ}
    (hrange : 0 < W.num → ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ conc t x ∧ conc t x ≤ C)
    (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) :
    (IsHeatFlowWith D alpha u In (fun t z ↦ C * unitTemp D t z) conc →
      IsMean (fun t ↦ alpha * ∫ z in D.G, D.normalDeriv (conc t) z ∂D.surf) M →
      M ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C *
        (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ)) ∧
    (IsHeatFlowWith D alpha u In (fun t z ↦ C * (1 - unitTemp D t z)) conc →
      IsMean (fun t ↦ -(alpha * ∫ z in D.G, D.normalDeriv (conc t) z ∂D.surf)) M →
      M ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * C *
        (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ)) := by sorry

/-- Corollary 6.5: natural convection between two plates at the distance `H`, with insulated side walls and no openings
(`PlateGap`), for the Boussinesq equations with any further force `force` whose mean work is zero (such as the Coriolis
force). `buoy` is the force of buoyancy per volume at the temperature difference between the plates,
`Nu = q H / (alpha A)` and `Ra = buoy H³ / (mu alpha)`. If `Nu > 1`, then `Nu ≤ N coth² N`. The balance of energy
behind it is `P ≤ mu alpha² A (Nu - 1) Ra / H³`, and both sides are equal, as in the paper, if the kinetic energy stays
bounded. -/
theorem corollary_6_5 {H : ℝ} (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    {dens buoy : ℝ} (hbuoy : 0 < buoy) {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {Nu Ra N : ℝ}
    (hNu : Nu = q * H / (alpha * D.area)) (hRa : Ra = buoy * H ^ 3 / (mu * alpha))
    (hN : N = (1 / 4 * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) :
    (1 < Nu → Nu ≤ N * (cosh N / sinh N) ^ 2) ∧ P ≤ mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3 ∧
      ((∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, ‖u t x‖ ^ 2 ≤ C) → P = mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3) := by sorry

/-- Proposition 6.6: two plates at the distance `H`, with insulated side walls and no openings (`PlateGap`), any forces
drive the fluid, and `P > 0`. -/
theorem proposition_6_6 {H : ℝ} (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) {N2 : ℝ}
    (hN2 : N2 = (P * H ^ 3 / (64 * mu * alpha ^ 2 * D.area)) ^ (1 / 3 : ℝ)) :
    q * H / (alpha * D.area) ≤ N2 * (cosh N2 / sinh N2) ^ 2 := by sorry

/-- Proposition 6.6 in natural convection as in Corollary 6.5 (allowing any further force doing zero mean work), for `Nu > 1`. -/
theorem proposition_6_6_convection {H : ℝ} (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) {dens buoy : ℝ} (hbuoy : 0 < buoy) {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force) (hq : IsMean (heatRate D alpha T) q)
    (hP : IsMean (powerRate D mu u) P) {Nu Ra N2 : ℝ} (hNu : Nu = q * H / (alpha * D.area))
    (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) (hNu1 : 1 < Nu) (hN2 : N2 = (1 / 64 * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) :
    Nu ≤ N2 * (cosh N2 / sinh N2) ^ 2 := by sorry

/-- "For large `Ra` this is `Nu ≤ (1/2) Ra ^ (1/2)`" (Corollary 6.5, `c = 1/4`) "and `Nu ≤ (1/8) Ra ^ (1/2)`"
(Proposition 6.6, `c = 1/64`) "up to small terms": for every `ε > 0`, all large `Ra` and all `Nu > 1` the inequality
`Nu ≤ N coth² N` with `N = (c (Nu - 1) Ra) ^ (1/3)` gives `Nu ≤ (√c + ε) √Ra`. -/
theorem large_Ra (c : ℝ) (hc : 0 < c) (eps : ℝ) (heps : 0 < eps) :
    ∃ Ra0 : ℝ, ∀ Ra ≥ Ra0, ∀ Nu > 1,
      Nu ≤ (c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ) *
        (cosh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) / sinh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ))) ^ 2 →
      Nu ≤ (√c + eps) * √Ra := by sorry

/-- The hypotheses of Theorem 3.2 hold together: there is a device with a positive heat and a positive power. -/
theorem example_without_edges : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (Walls D 0 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P := by sorry

/-- The hypotheses of Theorems 4.1 and 5.2 hold together, with a rim and a positive power (and the temperature 1). -/
theorem example_with_a_rim : ∃ (D : Device) (h : ℝ) (W : EdgedWalls D 0 h) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ)
    (q P : ℝ), 0 < W.num ∧ JointCase D 1 1 0 h 0.60 1.18 W u T q P ∧ (∀ t x, T t x = 1) ∧ 0 < P := by sorry

/-- The hypotheses of Proposition 6.6 hold together: there are two plates at the distance 1 with a positive heat and a
positive power. -/
theorem example_two_plates : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (PlateGap D 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P := by sorry

end HeatLimit.Paper
