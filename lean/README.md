<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All numbered results of the paper are proved, given the divergence theorem for the fields of the proofs and the volume element near a wall (classical theorems, not formalized in Lean here for concrete domains) and, only for walls with edges, two short steps of this paper's own proof (all listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_transfer_limit/
<!-- LIVE-LINKS-END -->

# Eight Times the Power at Most Doubles the Proven Limit on the Heat a Flow Can Take from a Wall: Lean 4 proofs

Theorem numbers as in version 1 of the paper.

This folder proves all numbered results of the paper in Lean 4: upper limits for the heat that walls at rest give off to a flow without slip, in the mean over a long time, if the power that viscosity turns into heat is given. They hold for every velocity field without divergence that vanishes at the walls, laminar or turbulent, under the conditions named below. The temperature difference is the one between the heated walls and the entering fluid, and below temperatures are counted in units of it: 0 for the entering fluid, 1 for the heated walls.

**Proved:**

- **Lemma 3.1** (the inequality along a normal of the wall, with the case of equality).
- **Theorem 3.2 and Proposition 3.3**, for heated walls without edges that are flat or bend towards the fluid. Also the remark after the proposition, on heat that is conducted out through the inlets.
- **Theorem 4.1**, for such walls with rims, square edges and edges of thin plates, with the constants of Appendix A, for temperatures between 0 and 1. Also the two statements around it: a temperature that starts between 0 and 1 stays there, and two solutions that differ only in their start have the same mean heat, if their difference is regular enough.
- **Theorem 5.1**, for walls without edges that bend away from the fluid, and **Theorem 5.2**, for edges and curvature together, with edges for temperatures between 0 and 1: the limit for all allowed `k` and `h'`, and for `P > 0` the factor `K` as a smallest value that is taken, that `K` does not grow with the power, and the explicit bound for `K`. So eight times the power at most doubles the limit.
- **Corollaries 6.1 to 6.5** (Stanton number and friction factor, a lower bound for `A² P` at a given heat, uneven temperatures and two fluids, dissolved substances, natural convection) and **Proposition 6.6** (both plates), under the conditions of the paper, among them `P > 0`, and `0 ≤ T ≤ 1` where the walls have edges.

**Assumed.** No axiom is added. The following are conditions in the definitions and theorems:

1. *"Regular enough for the integrations by parts"* (H6): the divergence theorem for the fields that the proofs use, with boundary values as limits along the normals, the fundamental theorem of calculus in time for the integrals of `T` and `T²`, and a bound for the integral of `T²` that holds at all times. The same is asked for the negative part of a temperature or of a difference of two temperatures where the maximum principle is used, and for the kinetic energy in natural convection, which has to be finite at the start. For smooth fields in good domains the divergence theorem is a classical theorem. That a concrete domain and flow fulfil these conditions is not formalized in Lean here, except for the examples.
2. *Coordinates near the wall:* the volume element `(1 - κ₁ s)(1 - κ₂ s)` in normal coordinates, a classical formula.
3. *Two short steps of this paper's own proof, only for walls with edges.* They are conditions in the definition `EdgedWalls`. (a) The coordinates around an edge are one-to-one up to the distance `2h`. The paper derives this in step 2 of the proof of Theorem 5.2 from its condition on the ball of radius `4h` around each point of an edge. (b) The trial function needs a function `delta` that is the height on the normals and `d` beyond an edge, and these pieces have to fit together to one Lipschitz function in space, which near a point on a normal is at most the distance from the foot of this normal. That the pieces fit is proved in the plane across an edge (`trial_functions_fit`). Both (a) and (b) hold in the example with a rim. Theorems 3.2 and 5.1, Propositions 3.3 and 6.6 and Corollary 6.5 do not need them.
4. *In Corollary 6.3:* the solutions with which the temperature is compared in the proof are given, with their mean heats.

Both balances of heat, the maximum principle, the inequality for the strain and the existence of the smallest value `K` are proved. In natural convection `P ≤ μ α² A (Nu - 1) Ra / H³` is proved, which is enough for Corollary 6.5. The paper has an equality here, which is proved for a kinetic energy that stays bounded.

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

The library has 37 files with about 16,400 lines. The first build takes a few minutes.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
