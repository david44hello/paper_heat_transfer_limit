# Eight Times the Power at Most Doubles the Proven Limit on the Heat a Flow Can Take from a Wall

Lean 4 proofs of all numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25605707](https://doi.org/10.5281/zenodo.25605707)). The conditions under which they are proved are named below.

Fluids carry heat from walls, and moving them costs power. Let walls of area $`A`$ be warmer by $`D`$ than the fluid that enters a device, and let the flow dissipate the power $`P > 0`$ in the mean over a long time. The temperature obeys the heat equation with this flow, without heat made by friction. All entering fluid has one temperature, the other walls are insulated or as cold as this fluid, and conduction through outlets is neglected. The walls may have edges, and then the temperatures have to lie between those of the entering fluid and the heated walls. The heat that the walls give off per time is, in the mean, at most

```math
K\,\rho c D\,\Bigl(\frac{\alpha A^2 P}{4\mu}\Bigr)^{1/3},
```

with the viscosity $`\mu`$, the thermal diffusivity $`\alpha`$ and the heat capacity per volume $`\rho c`$, all constant. The factor $`K`$ is the smallest value of an explicit formula. It corrects for edges, curvature and the distance $`h`$ to openings and cold walls, and it does not grow with $`P`$. So eight times the power at most doubles this limit. Of the velocity the proofs use that it has no divergence and vanishes at the walls.

Below, temperatures are counted from that of the entering fluid, in units of $`D`$: the entering fluid has the temperature 0 and the heated walls have the temperature 1.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/HeatLimit/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible.

1. **Walls without edges.**
   - **Lemma 3.1.** The inequality $`2k\int g f^2 J \le \int f'^2 J`$ along a normal, with $`k > 0`$ and $`g(s) = k\,\mathrm{sech}^2(ks)`$, for $`J \ge 0`$ that does not increase and an absolutely continuous $`f`$ with $`f(0) = 0`$, and a case of equality.
   - **Theorem 3.2.** The limit for walls that are flat or bend towards the fluid. For $`P > 0`$ it holds with $`\coth^2(h/\lambda)`$ in place of $`K`$, where $`\lambda = \alpha A/q_*`$ and $`q_* = (\alpha A^2P/(4\mu))^{1/3}`$.
   - **Proposition 3.3.** The factor $`1 - \varepsilon/2`$, if there are no cold walls, the temperature at the openings lies between 0 and 1, no heat is conducted through the openings in sum, and the leaving fluid has the mean temperature $`\varepsilon`$. Also the form in which heat is conducted out.
   - **Theorem 5.1.** The limit for walls that bend away from the fluid with radii of curvature of at least $`R`$.
2. **Walls with edges.**
   - **Theorem 4.1.** Rims, square edges and edges of thin plates, with explicit constants, for temperatures between those of the entering fluid and the wall.
   - **Theorem 5.2.** Edges and curvature together, under the same condition on the temperatures, the factor $`K`$, and its properties.
3. **Consequences.**
   - **Corollaries 6.1 to 6.5.** With a reference velocity $`U > 0`$ and the area $`A`$ of the heated walls, the Stanton number $`\mathrm{St} = q/(UA)`$, where $`q`$ is the mean heat divided by $`\rho c D`$, is at most $`\frac K2 (f/\mathrm{Pr})^{1/3}`$ for the friction factor $`f = 2P/(\rho U^3 A)`$; a lower bound for $`A^2P`$ at a given heat; uneven temperatures and two fluids on the two sides of a wall; dissolved substances; natural convection.
   - **Proposition 6.6.** The limit between two plates, with both plates used.

**Conditions.** The definitions ask for the divergence theorem for the fields of the proofs, the fundamental theorem of calculus in time, and the volume element in normal coordinates. These are classical facts. As in the paper, the integral of the square of the temperature has to stay bounded in time, and Corollary 6.3 takes the comparison solutions with their mean heats as given. For walls with edges, both the one-to-one coordinates around an edge up to `2h` (for `h < R/2`) and the glued Lipschitz function in space are proved in Lean from the coordinate conditions of `EdgedWalls`, which include three facts the paper reads off from its ball condition. The guide in the [`lean` folder](lean/README.md) has the details and lists what is not formalized, among it the computed flows and the comparison with measurements.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
