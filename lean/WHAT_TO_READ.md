# What to read

## The short way

1. `HeatLimit/Paper.lean` holds the compared theorems, in the order of the paper.
2. `HeatLimit/Defs.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

The other files of `HeatLimit/` are the proofs. All numbers are those of version 1 of the paper.

The comments above the compared theorems name their hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## What is proved

All names stand in the namespace `HeatLimit.Paper`.

| Paper | Lean |
| --- | --- |
| Lemma 3.1 | `lemma_3_1` |
| Theorem 3.2 | `theorem_3_2` |
| Proposition 3.3 and the remark after it | `proposition_3_3`, `proposition_3_3_conduction` |
| Theorem 4.1 | `theorem_4_1` |
| Step 1 of its proof in the plane across an edge, and the constants of Appendix A | `trial_functions_fit`, `appendix_A_constants` |
| The remark on temperatures between 0 and 1, and "The start does not matter" (Section 4) | `temperature_range`, `start_does_not_matter` |
| Theorem 5.1 | `theorem_5_1` |
| Theorem 5.2: the limits; the factor `K`; larger `h` and `R` | `theorem_5_2`, `theorem_5_2_factor`, `theorem_5_2_monotone` |
| The title: eight times the power at most doubles the limit | `eight_times_the_power` |
| Corollary 6.1 | `corollary_6_1` |
| Corollary 6.2 | `corollary_6_2`, `corollary_6_2_without_power` |
| Corollary 6.3 | `corollary_6_3_a`, `corollary_6_3_b` |
| Corollary 6.4 | `corollary_6_4` |
| Corollary 6.5 | `corollary_6_5` |
| Proposition 6.6 | `proposition_6_6`, `proposition_6_6_convection` |
| "For large Ra", after Corollary 6.5 and in Proposition 6.6 | `large_Ra` |
| Devices that satisfy the hypotheses | `example_without_edges`, `example_with_a_rim`, `example_two_plates` |

## What is assumed

No axiom is added, and no theorem of others is a hypothesis under its name. The following conditions stand in the definitions.

1. **"Regular enough for the integrations by parts" (H6).** For `t > 0`, `IsFlow` and `IsHeatFlowWith` ask that `u` is continuously differentiable in the fluid and continuous up to the walls, and `T` is twice continuously differentiable in the fluid, continuous up to `G` and differentiable in time. `IsRegular` lists the remaining conditions: the divergence theorem (`DivThm`) for the fields `w ∇T`, `T ∇T`, `w u`, `w T u` and `T² u` with bounded Lipschitz weights `w`; limits of `T`, `u` and the normal derivative along almost every normal; square integrable `T`, `u`, `∇T` and strain at each time; the fundamental theorem of calculus in time for `∫ w T` and `∫ T²`; and a bound for `∫ T²`. `IsRegularNeg` asks the same for the negative part of a difference of temperatures, where the maximum principle is used, and `IsBoussinesq` for the fields in the balance of kinetic energy, with a kinetic energy that is finite at the start. For smooth fields in good domains these are classical facts. That a concrete domain and flow fulfil them is not proved here, except for the examples.
2. **Coordinates near the wall.** The field `tube` of `Faces` is the volume element `(1 - κ₁ s)(1 - κ₂ s)` in normal coordinates, a classical formula. For walls with edges, `EdgedWalls` assumes `near_open` and imposes extra conditions on distance and coverage. The conditions `near_edge` and `covered` together exclude edges ending at a heated wall, so Theorems 4.1 and 5.2 and their applications in Corollaries 6.1–6.4 have narrower scope in Lean. In Theorems 4.1 and 5.2, `Alone.plane` and `ClosedAlone.plane` assume the paper’s transverse uniqueness step. If two points on the same edge are less than `4h` apart and the second lies in the plane normal to the edge at the first, their parameters agree, modulo the period for a closed edge.
3. **In Corollary 6.3.** The comparison solutions `T'` and `T''` of the proof are given, with their mean heats. The paper asks for these means, too, and takes the existence of the solutions for granted.

Proved, and not assumed, are: both balances of heat, the maximum principle, the inequality for the strain, the one-to-one coordinates up to `2 h` (when `h < R / 2`) around every edge (`EdgedWalls.injective`), the glued three-dimensional Lipschitz function `delta` (`EdgedWalls.exists_delta`, in `HeatLimit/OwnSteps.lean`, using ordinary distance from `G`), all steps beyond the edges with their constants, the existence and the properties of `K`, and the balance of energy in natural convection (allowing any further body force with zero long-time mean work, such as the Coriolis force). For the last one Lean needs less than the paper: `P ≤ μ α² A (Nu - 1) Ra / H³` holds because the kinetic energy is not negative, and this is enough for Corollary 6.5. The equality of the paper is proved for a kinetic energy that stays bounded. That it stays bounded, for which the paper gives a short reason, is not proved here.

## What is not formalized

1. That a flow and a temperature exist for a given device, and that the long-time means exist. The theorems are about flows and temperatures that have them, as in the paper. The paper adds that the condition `0 ≤ T ≤ 1` of Theorem 4.1 is no restriction, because the start does not matter. In Lean `temperature_range` and `start_does_not_matter` give this if a solution with a start between 0 and 1 exists that has a mean heat and is regular, and the difference of the two solutions is regular, too.
2. A single period of a device that repeats itself (Section 2): in Lean the fluid region is the whole device.
3. That `P` equals the work of pumps and forces (Section 2). In Lean, as in the proofs of the paper, `P` is the power that viscosity turns into heat.
4. After Theorem 3.2, remark (c) on a viscosity that varies in space and remark (d) with the better constant for plane flows. Of (d) only the inequality for the strain is proved (`strain_bound_plane`). Numbers in the remarks, for example those for `coth² (h/λ)`, are not proved either.
5. The examples and values without a number in Sections 4 to 6: the warm disk, the sphere, water in a tube, the behaviour of `K q_*` for small `P`.
6. Sections 7 and 8 with their appendices: the computed flows, among them the 30 percent and the factor 3.4 of the abstract, and the comparison with 554 measurements.
7. What the introduction says about other limits and about the values for water and air.

## How the statements express the paper

- **The device.** `Device` is an open set of finite volume in `EuclideanSpace ℝ (Fin 3)`, with a boundary whose points are places together with the side from which the fluid touches them. So a thin plate has two boundary points at each place. `surf` is the area and `normal` the unit normal out of the fluid. The boundary consists of the heated wall `G`, insulated walls, cold walls and openings. These are data of the device. That they fit the region enters through the divergence theorem and the coordinates near the wall. The temperature is a function of the place only, so at a plate without thickness both sides have the same prescribed temperature.
- **Flow and temperature.** `IsHeatFlow` is (H1), (H2) and (H3) with the regularity of (H6). Times are the numbers `t > 0`, the start is `t = 0`. `T` is the temperature above that of the entering fluid, divided by `D`. The inlets `In t` may change with time. Conditions on the normal derivative hold up to area zero, because at the border between a heated and an insulated wall the gradient is in general infinite.
- **Heat, power and means.** `heatRate` is `α ∫_G ∂ₙT`, `powerRate` is `2 μ ∫ |e|²`, and `IsMean F m` says that `F` is integrable on every interval `[0, τ]` and that `(1/τ) ∫₀^τ F` tends to `m`. The hypotheses ask for these means, so no value is filled in silently.
- **Walls without edges.** `Walls D rho h` describes (H4) and (H5). Up to the height `len y ≤ h` the points on the normal at `y` have `y` as their nearest point of `G`, almost all points nearer than `h` lie on a normal, and all curvatures counted towards the fluid are at least `-rho`. So `rho = 0` stands for walls that are flat or bend towards the fluid, and `rho = 1/R` for walls that may bend away with radii of at least `R`.
- **Edges.** `EdgeKind` has the three kinds (i) to (iii) with their constants, and `Edge` the coordinates along an edge and in the planes across it. In `EdgedWalls`, each edge satisfies one of three geometric forms from the paper: an open edge (`Alone`, no corners) or closed edge (`ClosedAlone`, no corners) with curvature at most `rho` and the ball condition of radius `4h`, or a rim around a duct (`Duct`, continuous base curve, finitely many corners allowed on whose smooth open pieces the derivative and frame conditions hold). Although `startHeated` and `endHeated` appear in the definitions, the hypotheses exclude a heated end. For example, take a straight rim with `h = 1`, distance `y = 0.5` from the heated end, and `x = s = 0.3`. The distance to `G` is at most `√0.18`, but `d = x + s = 0.6` exceeds the cutoff `y`. Thus `covered` requires the point to lie on a normal, while `near_edge` then requires distance at least `0.5`. The same conflict holds throughout an open set. Openings and cold walls are at ordinary distance at least `h` from `G`, normals have height equal to the distance from `G`, and different edges are at least `4h` apart. From these geometric conditions `HeatLimit/OwnSteps.lean` proves both that the coordinates up to `2h` are one-to-one (`EdgedWalls.injective`) and that the glued Lipschitz function `delta` exists in space (`EdgedWalls.exists_delta`).
- **The constants.** `c1` and `c2` are any positive numbers that are not smaller than the constants of the kinds that occur (in Theorem 4.1 also 0, if there is no edge). With the largest of these constants the statements are those of the paper.
- **The factor `K`.** `Kfactor` is the infimum of the right side of (5.4) over all allowed pairs `(k, h')`, divided by `q_*`. `theorem_5_2_factor` shows that for `P > 0` this infimum is a smallest value, which is taken. This needs no flow, only the walls and the numbers. In `JointCase` the walls are described up to a height `hW ≥ h`, or, with edges, up to `R/2`, because only `h' < R/2` occurs then.
- **`theorem_5_2_monotone`** is the last sentence of Theorem 5.2: with a larger `h` and a larger `R` the factor `K` is the same or smaller.
- **Uneven temperatures.** `UnevenCase` has the temperature `T` and the two solutions `T'` and `T''` of the proof, with the same flow, openings and start. `LimitsHold` collects the limits of Theorems 3.2, 4.1, 5.1 and 5.2, each for walls as this theorem asks.
- **Two fluids.** `TwoFluids` has two devices for the fluids and one for the solid between them, with disjoint interiors (`disjoint_fluids`, `disjoint_solid1`, `disjoint_solid2`), two faces with no common point (`disjoint_faces`), and one constant diffusivity and heat capacity in the solid. The faces of the solid are the heated walls of the fluids, with equal area and opposite normals. The temperature is continuous there, the heat flux is continuous up to area zero, and the integral of the square of the temperature in the solid stays bounded. Temperatures are counted from the entering temperature of the first fluid, 0, to that of the second, 1. At the start all temperatures, also in the solid, lie between these two. The heat of the second fluid is the heat that it gives off.
- **Dissolved substances.** `conc` is the concentration. In `corollary_6_4` the first part is uptake and the second absorption. With edges the concentration has to lie between 0 and `C`, as the temperature between 0 and 1 in Theorem 5.2.
- **Share of the heat (Proposition 3.3).** That no heat is conducted out through the inlets is an idealization, as the paper says: in general the temperature near an inlet is higher than at the inlet, and some heat is conducted out. `proposition_3_3_conduction` has the form without this idealization.
- **Two plates.** `PlateGap` has the hot plate at the height 0, the cold one at the height `H`, both with the shape `base`, and insulated side walls. `IsBoussinesq` has the equation of momentum with the pressure, the viscosity, the buoyancy `buoy` per volume (which stands for `ρ g β D`, so `Ra = buoy H³ / (μ α)`), and any further body force `force` whose long-time mean work on the fluid is zero (such as the Coriolis force in a rotating cell).
- **Values that Lean fills in.** Lean gives the value 0 to the integral of a function that is not integrable, to a limit that does not exist (`limUnder` gives some value), and to a quotient by 0. `DivThm`, `IsMean` and `normal_limit` ask for integrability and for the limits where it matters. The infimum in `Kfactor` is over a set that is not empty and bounded below for `P > 0`.

## Where a proof takes another route

- **Lemma 3.1** is proved first on intervals `[0, a]` without the weight `J`. A weight that does not increase is then built from its level sets, which are such intervals, so no integration by parts with a weight that jumps is needed.
- **The maximum principle** is proved with the negative part of the temperature, from the same integrations by parts as the balance of `T²`.
- **Proposition 6.6.** The two halves of the gap are treated as two devices, the second with the plates exchanged.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the theorems from a file with open proofs and checks with Lean's kernel and with nanoda, an independent checker, that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the axioms of the compared theorems.

None of these checks can tell whether a statement says what the paper says. For that, compare `HeatLimit/Paper.lean` and `HeatLimit/Defs.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
