-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import HeatLimit.Hardy
public import HeatLimit.Strain
public import HeatLimit.Theorems
public import HeatLimit.Share
public import HeatLimit.Start
public import HeatLimit.Cost
public import HeatLimit.Mass
public import HeatLimit.Uneven
public import HeatLimit.Plates
public import HeatLimit.Witness
public import HeatLimit.WitnessPlates
public import HeatLimit.Fit
public import HeatLimit.Numerics

/-!
# The results of the paper

One theorem or two for each numbered result, in the order and with the numbers of version 1 of the paper. All conditions
stand in the statements and in the definitions of `HeatLimit/Defs.lean`. In particular "a flow" and "a temperature" have
the regularity that `IsHeatFlowWith` asks for, and every long-time mean that is named is assumed to exist.
-/

@[expose] public section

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
      = ∫ s in Ioi (0 : ℝ), deriv (fun r ↦ tanh (k * r)) s ^ 2 :=
  ⟨fun h J f hJ hanti h0 hf ↦ lemma_line k hk h J hJ hanti f h0 hf, lemma_line_eq k hk⟩

/-- Theorem 3.2, inequality (3.2) for all `k > 0` and inequality (3.3) for `P > 0`, for heated walls without edges that are
flat or bend towards the fluid.
`q_* = (alpha A² P / (4 mu)) ^ (1/3)` is `qStar`, and `λ = alpha A / q_*`. -/
theorem theorem_3_2 (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) :
    (∀ k > 0, q ≤ alpha * D.area * k * ((1 - tanh (k * h) ^ 2 / 3) / tanh (k * h))
      + P / (12 * mu * alpha * k ^ 2 * tanh (k * h) ^ 2)) ∧
    (0 < P → q ≤ qStar alpha mu D.area P *
      (cosh (h / (alpha * D.area / qStar alpha mu D.area P)) /
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2) :=
  ⟨fun _ hk ↦ theorem_3_2_finite W hh halpha hmu hF hq hP hk, HeatLimit.theorem_3_2 W hh halpha hmu hF hq hP⟩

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
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2)) :=
  HeatLimit.proposition_3_3 W hh halpha hmu hF hCold hT hinlet hq hP hV hVpos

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
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2))) :=
  proposition_3_3_remark W hh halpha hmu hF hCold hT hinlet hq hP hV hVpos hE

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
        sinh (h / (alpha * D.area / qStar alpha mu D.area P))) ^ 2) :=
  ⟨fun _ hk ↦ theorem_4_1_finite W hh halpha hmu hF hT hq hP hc1 hc2 hc1' hc2' hk,
    HeatLimit.theorem_4_1 W hh halpha hmu hF hT hq hP hc1 hc2 hc1' hc2'⟩

/-- Step 1 of the proof of Theorem 4.1, in the plane across an edge: there is no jump at the borders of the region beyond
the edge. `kd.planar` takes the place of the distance from `G`. It has a Lipschitz constant, it is `d` beyond the edge, the
height over the face `s = 0`, `x ≤ 0` (for a thin plate on both sides), and for a square edge the distance `x` from the
second face. -/
theorem trial_functions_fit (kd : EdgeKind) :
    (∃ C, LipschitzWith C kd.planar) ∧ (∀ p ∈ kd.beyond, kd.planar p = kd.dist p) ∧
    (∀ p : ℝ × ℝ, p.1 ≤ 0 → (kd ≠ EdgeKind.plate → 0 ≤ p.2) → kd.planar p = |p.2|) ∧
    (kd = EdgeKind.square → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 ≤ 0 → kd.planar p = p.1) :=
  ⟨kd.planar_lipschitz, fun _ hp ↦ kd.planar_beyond hp, fun _ hx hs ↦ kd.planar_face hx hs,
    fun hk _ hx hs ↦ hk ▸ EdgeKind.planar_side hx hs⟩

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
        (gammaPlate * (π + log ((1 + gammaPlate) / (1 - gammaPlate)))) ≤ EdgeKind.plate.c2) :=
  ⟨integral_z_sech_four, integral_z_one_sub_tanh_sq, integral_z_cube_sech_four,
    fun gam h0 h1 ↦ ⟨integral_segments gam h0 h1, integral_angle_sq gam h0⟩, ⟨rim_c1, rim_c2⟩, ⟨rim_c1, square_c2⟩,
    ⟨plate_c1, plate_c2⟩⟩

/-- The remark after Theorem 4.1: if `0 ≤ T ≤ 1` holds at the start, it holds at all times. This is the maximum principle,
here proved from the integrations by parts with the negative parts of `T` and `1 - T`, for which `T` has to be regular
enough (`h0`, `h1`). -/
theorem temperature_range (halpha : 0 < alpha) (hF : IsHeatFlow D alpha u T)
    (h0 : IsRegularNeg D u fun t x ↦ 1 * T t x + 0) (h1 : IsRegularNeg D u fun t x ↦ (-1) * T t x + 1)
    (hstart : ∀ x ∈ D.Om, 0 ≤ T 0 x ∧ T 0 x ≤ 1) : ∀ t > 0, ∀ x ∈ D.Om, 0 ≤ T t x ∧ T t x ≤ 1 := by
  obtain ⟨In, hW⟩ := hF
  have hout : ∀ z ∈ D.Cold ∪ D.Op, unitTemp D 0 z = 0 := fun z hz ↦ indicator_of_notMem (fun hG ↦ by
    rcases hz with hz | hz
    · exact disjoint_left.1 D.disjoint_G_Cold hG hz
    · exact disjoint_left.1 D.disjoint_G_Op hG hz) _
  have hin : ∀ z ∈ D.G, unitTemp D 0 z = 1 := fun z hz ↦ indicator_of_mem hz _
  have a0 := (hW.difference_const 1 0 h0 fun t _ z hz ↦ by
    change 0 ≤ 1 * unitTemp D 0 z + 0; rw [hout z hz]; norm_num).nonneg hW.toIsFlow halpha
    (fun t ht z hz ↦ by
      rw [hW.heated t ht z hz]; change 0 ≤ 1 * unitTemp D 0 z + 0; rw [hin z hz]; norm_num)
    (fun x hx ↦ by have := (hstart x hx).1; linarith)
  have a1 := (hW.difference_const (-1) 1 h1 fun t _ z hz ↦ by
    change 0 ≤ (-1) * unitTemp D 0 z + 1; rw [hout z hz]; norm_num).nonneg hW.toIsFlow halpha
    (fun t ht z hz ↦ by
      rw [hW.heated t ht z hz]; change 0 ≤ (-1) * unitTemp D 0 z + 1; rw [hin z hz]; norm_num)
    (fun x hx ↦ by have := (hstart x hx).2; linarith)
  exact fun t ht x hx ↦ ⟨by have := a0 t ht x hx; linarith, by have := a1 t ht x hx; linarith⟩

/-- "The start does not matter" (after the proof of Theorem 4.1), for all walls of Theorem 5.2: two temperatures for the
same flow, the same inlets and outlets and the same temperatures at the walls and in the entering fluid have the same
mean heat, if both means and the mean power exist and the difference of the two is regular enough (`hreg`). -/
theorem start_does_not_matter {rho : ℝ} {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ} {T1 T2 : ℝ → E3 → ℝ} {q1 q2 : ℝ}
    (W : EdgedWalls D rho h) (hrho : 0 ≤ rho) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (h1 : IsHeatFlowWith D alpha u In Tb T1) (h2 : IsHeatFlowWith D alpha u In Tb T2)
    (hreg : IsRegular D u fun t x ↦ T1 t x - T2 t x)
    (hq1 : IsMean (heatRate D alpha T1) q1) (hq2 : IsMean (heatRate D alpha T2) q2)
    (hP : IsMean (powerRate D mu u) P) : q1 = q2 :=
  HeatLimit.start_does_not_matter W hrho hh halpha hmu h1 h2 hreg hq1 hq2 hP

/-- Theorem 5.1 for walls without edges that may bend away from the fluid with principal radii of curvature of at least `R`:
inequality (5.1) for every `k > 0` with `S > 0`, and inequality (5.2) for `P > 0`, if the bracket in it is positive. -/
theorem theorem_5_1 {R : ℝ} (hR : 0 < R) (W : Walls D (1 / R) h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) :
    (∀ k > 0, 0 < tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R) →
      q ≤ 1 / (tanh (k * h / (1 + h / R)) - 2 * log 2 / (k * R)) ^ 2 *
        (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2))) ∧
    (0 < P → ∀ lam : ℝ, lam = alpha * D.area / qStar alpha mu D.area P →
      0 < tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R →
      q ≤ qStar alpha mu D.area P / (tanh (h / lam / (1 + h / R)) - 2 * log 2 * lam / R) ^ 2) :=
  ⟨fun _ hk hS ↦ theorem_5_1_finite hR W hh halpha hmu hF hq hP hk hS,
    fun hPpos _ hlam hS ↦ HeatLimit.theorem_5_1 hR W hh halpha hmu hF hq hP hPpos hlam hS⟩

/-- Theorem 5.2 for walls that may have edges and may bend away from the fluid, `rho = 1 / R`, or `rho = 0` for `R = ∞`:
inequality (5.4) for all allowed `k` and `h'`, and `q ≤ K q_*` for `P > 0`. With edges `0 ≤ T ≤ 1` is asked. -/
theorem theorem_5_2 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P) :
    (∀ k hp : ℝ, 0 < k → 0 < hp → hp ≤ h → (0 < W.num → 2 * hp * rho < 1) →
      0 < tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k →
      q ≤ 1 / (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k) ^ 2 *
          (2 / 3 * alpha * D.area * k + P / (12 * mu * alpha * k ^ 2) + c1 * alpha * W.totalLength)
        + √((1 + hp * rho) / (1 - 2 * hp * rho)) * c2 /
          (2 * k * (tanh (k * hp / (1 + hp * rho)) - 2 * log 2 * rho / k)) * √(W.totalLength * P / mu)) ∧
    (0 < P → q ≤ Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) :=
  ⟨fun _ _ hk h0 hle hR hS ↦ theorem_5_2_finite H hk h0 hle hR hS, fun hPpos ↦ HeatLimit.theorem_5_2 H hPpos⟩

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
          (tanh (hp / lam / (1 + hp * rho)) - 2 * log 2 * lam * rho) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Kfactor_isLeast H.alpha_pos H.mu_pos (area_pos D) H.c1_pos H.c2_pos H.rho_nonneg H.h_pos hP
      W.totalLength_pos W.totalLength_zero
  · exact fun P' hle ↦ Kfactor_antitone H.alpha_pos H.mu_pos (area_pos D) H.c1_pos H.c2_pos H.rho_nonneg H.h_pos
      hP W.totalLength_pos W.totalLength_zero hle
  · exact fun lam hp hlam h0 hle hR hS ↦ Kfactor_le H.alpha_pos H.mu_pos (area_pos D) H.c1_pos H.c2_pos H.rho_nonneg
      H.h_pos hP W.totalLength_pos W.totalLength_zero hlam h0 hle hR hS

/-- The last sentence of Theorem 5.2: with a larger distance `h` and a larger radius `R` (a smaller `rho = 1 / R`) the factor
`K` is the same or smaller, for `P > 0`. `AA` is the area, `ll` the length of the edges; it is positive if there are edges
and 0 if there are none. -/
theorem theorem_5_2_monotone {AA ll rho rho' h' c1 c2 : ℝ} {edges : Prop} (halpha : 0 < alpha) (hmu : 0 < mu)
    (hAA : 0 < AA) (hc1 : 0 < c1) (hc2 : 0 < c2) (hrho' : 0 ≤ rho') (hle : rho' ≤ rho) (hh : 0 < h) (hhle : h ≤ h')
    (hP : 0 < P) (hyes : edges → 0 < ll) (hno : ¬ edges → ll = 0) :
    Kfactor alpha mu AA ll c1 c2 rho' h' P edges ≤ Kfactor alpha mu AA ll c1 c2 rho h P edges :=
  Kfactor_mono halpha hmu hAA hc1 hc2 hrho' hle hh hhle hP hyes hno

/-- The title and the introduction: eight times the power at most doubles the limit `K q_*`, for `P > 0`. This is a statement
on the limit and not on the heat itself. -/
theorem eight_times_the_power {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW}
    (H : JointWalls D alpha mu rho h c1 c2 W) (hP : 0 < P) :
    Kfactor alpha mu D.area W.totalLength c1 c2 rho h (8 * P) (0 < W.num) * qStar alpha mu D.area (8 * P)
      ≤ 2 * (Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * qStar alpha mu D.area P) :=
  limit_eight H.alpha_pos H.mu_pos (area_pos D) H.c1_pos H.c2_pos H.rho_nonneg H.h_pos hP W.totalLength_pos
    W.totalLength_zero

/-- Corollary 6.1, under the hypotheses of Theorem 5.2 and for `P > 0`: `St ≤ (K / 2) (f / Pr) ^ (1/3)`, with a
reference velocity `U > 0`, the Stanton number `St = q / (U A)`, the friction factor `f = 2 P / (ρ U³ A)` and the
Prandtl number `Pr = mu / (ρ alpha)`. `dens` is the density `ρ`. -/
theorem corollary_6_1 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} (H : JointCase D alpha mu rho h c1 c2 W u T q P)
    (hPpos : 0 < P) {U dens St f Pr : ℝ} (hU : 0 < U) (hdens : 0 < dens) (hSt : St = q / (U * D.area))
    (hf : f = 2 * P / (dens * U ^ 3 * D.area)) (hPr : Pr = mu / (dens * alpha)) :
    St ≤ 1 / 2 * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) * (f / Pr) ^ (1 / 3 : ℝ) :=
  HeatLimit.corollary_6_1 H hPpos hU hdens hSt hf hPr

/-- Corollary 6.2, inequality (6.2), under the hypotheses of Theorem 5.2 and for `P > 0`: a lower bound for `A² P` if a
heat `Q > 0` per time is taken from the walls. `rhoc` is the heat capacity per volume and `Dt` the difference of
temperature. -/
theorem corollary_6_2 {rho hW c1 c2 : ℝ} {W : EdgedWalls D rho hW} {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc)
    (hDt : 0 < Dt) (H : JointCase D alpha mu rho h c1 c2 W u T (Q / (rhoc * Dt)) P) (hPpos : 0 < P) :
    4 * mu / (alpha * Kfactor alpha mu D.area W.totalLength c1 c2 rho h P (0 < W.num) ^ 3) * (Q / (rhoc * Dt)) ^ 3
      ≤ D.area ^ 2 * P :=
  HeatLimit.corollary_6_2 hQ hrhoc hDt H hPpos

/-- Corollary 6.2, inequality (6.3), for a heat `Q > 0`, under the hypotheses of Theorem 3.2, also for `P = 0`. -/
theorem corollary_6_2_without_power (W : Walls D 0 h) (hh : 0 < h) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) {Q rhoc Dt : ℝ} (hQ : 0 < Q) (hrhoc : 0 < rhoc) (hDt : 0 < Dt)
    (hq0 : q = Q / (rhoc * Dt)) (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) {t : ℝ}
    (ht : t = tanh (q * h / (alpha * D.area))) :
    4 * mu / alpha * q ^ 3 * (t ^ 3 + 3 * t ^ 2 - 3 * t) ≤ D.area ^ 2 * P :=
  corollary_6_2_finite W hh halpha hmu hF hQ hrhoc hDt hq0 hq hP ht

/-- Corollary 6.3 (a): uneven temperatures between 0 and 1, at the start too (`UnevenCase`). The limits of Theorems 3.2, 4.1, 5.1 and 5.2 hold for the mean
heat `q`, for walls as these theorems ask. `T'` and `T''` are the two solutions with which `T` is compared in the proof. They
and their mean heats `q'` and `q''` are given, and `q ≤ q' ≤ q''`. -/
theorem corollary_6_3_a {In : ℝ → Set D.Bd} {Tb : ℝ → D.Bd → ℝ} {T' T'' : ℝ → E3 → ℝ} {q' q'' : ℝ}
    (H : UnevenCase D alpha u In Tb T T' T'') (halpha : 0 < alpha) (hmu : 0 < mu) (hh : 0 < h)
    (hq : IsMean (heatRate D alpha T) q) (hq' : IsMean (heatRate D alpha T') q')
    (hq'' : IsMean (heatRate D alpha T'') q'') (hP : IsMean (powerRate D mu u) P) :
    q ≤ q' ∧ q' ≤ q'' ∧ LimitsHold D alpha mu h q P :=
  ⟨(H.heat_le halpha hq hq' hq'').1, (H.heat_le halpha hq hq' hq'').2,
    HeatLimit.corollary_6_3_a H halpha hmu hh hq hq' hq'' hP⟩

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
    LimitsHold D1 alpha1 mu1 h1 q1 P1 ∧ LimitsHold D2 alpha2 mu2 h2 q2 P2 := by
  obtain ⟨c1, c2⟩ := HeatLimit.corollary_6_3_b H hs1 hs2 h01 h02 hr1 hr2 hr10 hr11 hr20 hr21
  refine ⟨HeatLimit.corollary_6_3_a c1 H.alpha1_pos hmu1 hh1 hq1 hq1' hq1' hP1,
    HeatLimit.corollary_6_3_a c2 H.alpha2_pos hmu2 hh2 (hq2.congr fun t ht ↦ ?_) hq2' hq2' hP2⟩
  rw [H.flow2.heatRate_affine (-1) 1 ht]; ring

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
        (alpha * D.area ^ 2 * P / (4 * mu)) ^ (1 / 3 : ℝ)) :=
  ⟨fun hconc hM ↦ corollary_6_4_uptake H hC hconc hrange hM hP hPpos,
    fun hconc hM ↦ corollary_6_4_absorption H hC hconc hrange hM hP hPpos⟩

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
      ((∃ C : ℝ, ∀ t ≥ 0, ∫ x in D.Om, ‖u t x‖ ^ 2 ≤ C) → P = mu * alpha ^ 2 * D.area * (Nu - 1) * Ra / H ^ 3) :=
  ⟨fun hNu1 ↦ HeatLimit.corollary_6_5 S halpha hmu hF hbuoy hB hq hP hNu hRa hNu1 hN,
    S.power_le halpha hmu hF hB hq hP hNu hRa, fun hb ↦ S.power_eq halpha hmu hF hB hb hq hP hNu hRa⟩

/-- Proposition 6.6: two plates at the distance `H`, with insulated side walls and no openings (`PlateGap`), any forces
drive the fluid, and `P > 0`. -/
theorem proposition_6_6 {H : ℝ} (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu) (hF : IsHeatFlow D alpha u T)
    (hq : IsMean (heatRate D alpha T) q) (hP : IsMean (powerRate D mu u) P) (hPpos : 0 < P) {N2 : ℝ}
    (hN2 : N2 = (P * H ^ 3 / (64 * mu * alpha ^ 2 * D.area)) ^ (1 / 3 : ℝ)) :
    q * H / (alpha * D.area) ≤ N2 * (cosh N2 / sinh N2) ^ 2 :=
  HeatLimit.proposition_6_6 S halpha hmu hF hq hP hPpos hN2

/-- Proposition 6.6 in natural convection as in Corollary 6.5 (allowing any further force doing zero mean work), for `Nu > 1`. -/
theorem proposition_6_6_convection {H : ℝ} (S : PlateGap D H) (halpha : 0 < alpha) (hmu : 0 < mu)
    (hF : IsHeatFlow D alpha u T) {dens buoy : ℝ} (hbuoy : 0 < buoy) {press : ℝ → E3 → ℝ} {force : ℝ → E3 → E3}
    (hB : IsBoussinesq D mu dens buoy u T press force) (hq : IsMean (heatRate D alpha T) q)
    (hP : IsMean (powerRate D mu u) P) {Nu Ra N2 : ℝ} (hNu : Nu = q * H / (alpha * D.area))
    (hRa : Ra = buoy * H ^ 3 / (mu * alpha)) (hNu1 : 1 < Nu) (hN2 : N2 = (1 / 64 * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) :
    Nu ≤ N2 * (cosh N2 / sinh N2) ^ 2 :=
  HeatLimit.proposition_6_6_convection S halpha hmu hF hbuoy hB hq hP hNu hRa hNu1 hN2

/-- "For large `Ra` this is `Nu ≤ (1/2) Ra ^ (1/2)`" (Corollary 6.5, `c = 1/4`) "and `Nu ≤ (1/8) Ra ^ (1/2)`"
(Proposition 6.6, `c = 1/64`) "up to small terms": for every `ε > 0`, all large `Ra` and all `Nu > 1` the inequality
`Nu ≤ N coth² N` with `N = (c (Nu - 1) Ra) ^ (1/3)` gives `Nu ≤ (√c + ε) √Ra`. -/
theorem large_Ra (c : ℝ) (hc : 0 < c) (eps : ℝ) (heps : 0 < eps) :
    ∃ Ra0 : ℝ, ∀ Ra ≥ Ra0, ∀ Nu > 1,
      Nu ≤ (c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ) *
        (cosh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ)) / sinh ((c * (Nu - 1) * Ra) ^ (1 / 3 : ℝ))) ^ 2 →
      Nu ≤ (√c + eps) * √Ra :=
  HeatLimit.large_Ra c hc eps heps

/-- The hypotheses of Theorem 3.2 hold together: there is a device with a positive heat and a positive power. -/
theorem example_without_edges : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (Walls D 0 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P :=
  witness_walls

/-- The hypotheses of Theorems 4.1 and 5.2 hold together, with a rim and a positive power (and the temperature 1). -/
theorem example_with_a_rim : ∃ (D : Device) (h : ℝ) (W : EdgedWalls D 0 h) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ)
    (q P : ℝ), 0 < W.num ∧ JointCase D 1 1 0 h 0.60 1.18 W u T q P ∧ (∀ t x, T t x = 1) ∧ 0 < P :=
  witness_edges

/-- The hypotheses of Proposition 6.6 hold together: there are two plates at the distance 1 with a positive heat and a
positive power. -/
theorem example_two_plates : ∃ (D : Device) (u : ℝ → E3 → E3) (T : ℝ → E3 → ℝ) (q P : ℝ),
    Nonempty (PlateGap D 1) ∧ IsHeatFlow D 1 u T ∧ IsMean (heatRate D 1 T) q ∧ IsMean (powerRate D 1 u) P ∧
      0 < q ∧ 0 < P :=
  witness_plates

end HeatLimit.Paper
