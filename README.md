# Eight Times the Power at Most Doubles the Proven Limit on the Heat a Flow Can Take from a Wall

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/QFTLP.QGQFJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25628954  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25605707

## Abstract

Boilers, engines and computer chips use fluids to carry heat from walls. Stronger flow usually helps but costs power. We know of no general law on how good a surface can be. Here we prove one for walls that may be curved and have edges, as in ducts, fins and tubes. Left out are some shapes, such as free corners, and openings or cold walls that touch the warm ones. In every incompressible flow past such walls at rest, without slip, laminar or turbulent, forced or buoyant, the heat that walls of area A give off per time is, in the long-time mean, at most 0.63 K ρc D (α A² P/μ)^(1/3). The explicit factor K, finite for P > 0, corrects for edges, curvature and nearby openings or cold walls. It is close to 1 for thin thermal layers. D is the temperature difference between these walls and the entering fluid, the coldest part of the device, P the mean power dissipated by the flow, and μ, α and ρc are the constant viscosity, thermal diffusivity and heat capacity per volume. Frictional heat and conduction through outlets are neglected. So the Stanton number, formed with the temperature of the entering fluid, is at most (K/2)(f/Pr)^(1/3), with Fanning's friction factor f, formed with P, and Prandtl number Pr. For a given device, fluid and temperature difference, eight times the power at most doubles this limit. A law with this exponent was known for two plates. Judging by computed flows, the limit cannot be improved by more than a factor of 3.4: a simple pattern of inlets and outlets close to a wall reaches 30 percent of it, at every power if its size adapts. It gives heat exchangers an absolute scale. On this scale, 554 measurements on tubes, channels, fins and natural convection lie between 0.4 and 7 percent, and below 5 percent for walls covered here. Better surfaces may exist. The same limit holds for dilute passive solutes.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_heat_transfer_limit/tree/main/lean (the main theorems are checked with lake comparator and nanoda 0.4.32). **Partial formalization.** The Lean versions of the numbered results (Lemma 3.1, Theorems 3.2, 4.1, 5.1 and 5.2, Propositions 3.3 and 6.6 and Corollaries 6.1 to 6.5) and the statements on the remark after Proposition 3.3, step 1 of Theorem 4.1 across an edge, the temperature range, independence of the start, the title, the constants of Appendix A, the large-Ra asymptotics and three example devices are proved in Lean, with no result of the literature and no custom axiom assumed. They are stated in 27 theorems and use only Lean's three standard axioms. Conditions that stand in the definitions and are not proved for concrete domains (except for the three examples, none of which has openings): for t > 0 the velocity is continuously differentiable in the fluid and continuous up to the walls, the temperature is twice continuously differentiable in the fluid, continuous up to the heated wall G and differentiable in time, the divergence theorem holds for the fields of the proofs (with boundary values as limits along the normals), the fundamental theorem of calculus in time holds for the integrals of w T (with every bounded Lipschitz weight w) and T², T, u, ∇T and the strain are square integrable at each time, the integral of T² stays bounded at all times (H6), and the volume element in normal coordinates is (1 - κ₁ s)(1 - κ₂ s). Proposition 3.3 asks for no cold walls, 0 ≤ T ≤ 1 at the openings, mean outflow V > 0, and no net conduction through the openings at each time (an idealization; the remark after it drops the last condition). For walls with edges, both the one-to-one edge coordinates up to 2h (for h < R/2) and the glued three-dimensional Lipschitz function delta using ordinary distance are proved in Lean from the coordinate conditions of EdgedWalls, including `near_open`. The conditions `near_edge` and `covered` together exclude edges ending at a heated wall, so Theorems 4.1 and 5.2 and their applications in Corollaries 6.1–6.4 have narrower scope in Lean. In Theorem 5.2 the walls are described up to height hW ≥ h, or hW ≥ R/2 when there are edges. In Theorems 4.1 and 5.2, Lean assumes a step of the paper's own proof for open and closed edges. Within distance `4h` (strictly), the plane normal to the edge at a point meets that edge only at that point, with the parameter taken modulo the period for a closed edge. Corollary 6.3 takes the comparison solutions and their mean heats as given, for temperatures continuous on G and equal on both faces of a thin plate; Corollary 6.3(b) requires disjoint fluid and solid interiors, two interface faces with no common point, one constant diffusivity and heat capacity in the solid, continuous temperature and heat flux at the faces, and bounded integral of T² in the solid. Corollary 6.5 and Proposition 6.6 in natural convection allow any further body force with zero long-time mean work (such as the Coriolis force) and prove P ≤ μ α² A (Nu - 1) Ra / H³, with equality if the kinetic energy stays bounded. Not formalized: that a flow, a temperature and their long-time means exist for a given device, a single period of a repeating device and that P equals the work of pumps and forces (Section 2), that the kinetic energy stays bounded in natural convection, remarks (a) to (d) after Theorem 3.2 (except the plane strain inequality of (d)), numerical examples and remarks without a number (among them K q_* as P → 0 and the introduction's remarks on other limits and values for water and air), the computed flows of Section 7 (including the 30 percent and factor 3.4 of the abstract), and the comparison with 554 measurements in Section 8.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000207&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_transfer_limit/

## Contents

- `paper/heat_transfer_limit_v2.pdf`: the paper (v2, 24 pages).
- `paper/heat_transfer_limit_v2.tex`: its LaTeX source.
- `paper/figures/figure_shares.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_transfer_limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_transfer_limit/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:55:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_transfer_limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_transfer_limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 12:35:22 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-25 12:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
