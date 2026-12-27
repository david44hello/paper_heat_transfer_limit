<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000207](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000207&version=1).**

**Partial formalization.** The conditions `near_edge` and `covered` together exclude edges ending at a heated wall, so Theorems 4.1 and 5.2 and their applications in Corollaries 6.1–6.4 have narrower scope in Lean. The formalized main theorems use Lean's three standard axioms and take no theorem from the literature as a hypothesis. In Theorems 4.1 and 5.2, Lean assumes a step of the paper's own proof for open and closed edges. Within distance `4h` (strictly), the plane normal to the edge at a point meets that edge only at that point, with the parameter taken modulo the period for a closed edge.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_transfer_limit/
<!-- LIVE-LINKS-END -->

# Eight Times the Power at Most Doubles the Proven Limit on the Heat a Flow Can Take from a Wall: Lean 4 proofs

Theorem numbers as in version 1 of the paper.

This folder gives Lean 4 versions of the numbered results under the restrictions above. They give upper limits for the heat that walls at rest give off to a flow without slip, in the mean over a long time, if the power that viscosity turns into heat is given (assuming the long-time means exist). They hold for every velocity field without divergence that vanishes at the walls, laminar or turbulent, under the conditions named below. The temperature difference is the one between the heated walls and the entering fluid, and below temperatures are counted in units of it: 0 for the entering fluid, 1 for the heated walls.

**Proved:**

- **Lemma 3.1** (the inequality along a normal of the wall, with the case of equality).
- **Theorem 3.2 and Proposition 3.3**, for heated walls without edges that are flat or bend towards the fluid. Proposition 3.3 asks for no cold walls, `0 ≤ T ≤ 1` at the openings, a mean outflow `V > 0`, and that at each time no heat is conducted through the openings in sum; the remark after it asks that at each time none is conducted in, in sum.
- **Theorem 4.1**, for such walls with straight rims, square edges and edges of thin plates, and with rims around ducts, with the constants of Appendix A, for temperatures between 0 and 1. Also the two statements around it: a temperature that starts between 0 and 1 stays there, if it is regular enough for the maximum principle, and two solutions that differ only in their start (with the same flow, same inlets at each time and same boundary values) have the same mean heat, if both mean heats and the mean power exist and their difference is regular enough.
- **Theorem 5.1**, for walls without edges that bend away from the fluid, and **Theorem 5.2**, for edges and curvature together, with edges for temperatures between 0 and 1: the limit for all allowed `k` and `h'`, and for `P > 0` the factor `K` as a smallest value that is taken, that `K` does not grow with the power, and the explicit bound for `K`. So eight times the power at most doubles the limit.
- **Corollaries 6.1 to 6.5** (Stanton number and friction factor, a lower bound for `A² P` at a given heat, uneven temperatures and two fluids, dissolved substances, natural convection) and **Proposition 6.6** (both plates). Corollaries 6.1, 6.2 with `K`, 6.4 and Proposition 6.6 for any forces ask `P > 0`. With edges, 6.1, 6.2 and 6.4 ask `0 ≤ T ≤ 1` (6.4: concentrations between 0 and `C`). Corollary 6.3 asks this range at the boundary and at the start, for temperatures continuous on `G` and equal on both faces of a thin plate; in 6.3 (b) the two fluids and the solid wall have disjoint interiors, the two faces have no common point, the solid has one constant diffusivity and heat capacity, temperature and heat flux are continuous at the faces of the solid wall, and the integral of the square of its temperature stays bounded. Corollary 6.5 and Proposition 6.6 in natural convection allow any further body force whose long-time mean work is zero (such as the Coriolis force in a rotating cell).

**Assumed.** No axiom is added. The following are conditions in the definitions and theorems:

1. *"Regular enough for the integrations by parts"* (H6): for `t > 0` the velocity is continuously differentiable in the fluid and continuous up to the walls, and the temperature is twice continuously differentiable in the fluid, continuous up to `G` and differentiable in time; the divergence theorem holds for the fields that the proofs use, with boundary values as limits along the normals, the fundamental theorem of calculus in time holds for the integrals of `w T` (with every bounded Lipschitz weight `w`) and of `T²`, `T`, `u`, `∇T` and the strain are square integrable at each time, and the integral of `T²` stays bounded at all times. The same is asked for the negative part of a temperature or of a difference of two temperatures where the maximum principle is used, and for the kinetic energy in natural convection, which has to be finite at the start. For smooth fields in good domains the divergence theorem is a classical theorem. That a concrete domain and flow fulfil these conditions is not formalized in Lean here, except for the examples.
2. *Coordinates near the wall:* the volume element `(1 - κ₁ s)(1 - κ₂ s)` in normal coordinates (`Faces.tube`), a classical formula. For walls with edges, `EdgedWalls` assumes that the set of points on normals is open (`near_open`) and requires transverse uniqueness (`Alone.plane` or `ClosedAlone.plane`). The distance and coverage conditions at a heated end (`near_edge` and `covered`) are stronger than the construction in the paper. See [the guide](WHAT_TO_READ.md).
3. *In Corollary 6.3:* the solutions with which the temperature is compared in the proof are given, with their mean heats.

Proved, and not assumed, are: both balances of heat, the maximum principle, the inequality for the strain, the one-to-one coordinates up to `2 h` (when `h < R / 2`, as Theorem 5.2 uses for `h' < R / 2`) around every open edge (`Alone`), closed edge (`ClosedAlone`) and rim around a duct (`Duct`), the glued three-dimensional Lipschitz function `delta` from ordinary distance on normals and `d` beyond edges (with different edges separated by at least `4 h`, as in the paper's ball of radius `4 h`), all steps beyond the edges with their constants, the existence and properties of `K`, and the balance of energy in natural convection (with any further zero-mean-work force). In natural convection `P ≤ μ α² A (Nu - 1) Ra / H³` is proved, which is enough for Corollary 6.5. The paper has an equality here, which is proved for a kinetic energy that stays bounded.

**Not in Lean:**

- Free corners, edges along a curved wall, and walls that twist along an edge. The paper does not cover them either.
- That a flow and a temperature exist for a given device or a given start, and that their means exist.
- A single period of a device that repeats itself, and that `P` equals the work of pumps and forces (Section 2).
- A viscosity that varies in space, and the better constant for plane flows (remarks (c) and (d) after Theorem 3.2). Only the inequality for the strain in the plane is proved.
- The computed flows of Section 7, among them the 30 percent and the factor 3.4 of the abstract, and the 554 measurements of Section 8.
- Numerical examples and remarks without a number, among them the behaviour of `K q_*` as `P` tends to 0 (after Theorem 5.2), and what the introduction says about other limits.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements and the definitions. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_heat_transfer_limit).

`RegistryChallenge.lean` is the one file with open proofs. It states the compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 27 distinct declarations across 25 mapped rows (7 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 41 files with about 18,500 lines. The first build takes a few minutes.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
