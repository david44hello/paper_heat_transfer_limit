# Eight Times the Power at Most Doubles the Proven Limit on the Heat a Flow Can Take from a Wall

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/QFTLP.QGQFJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25605708  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25605707

## Abstract

Boilers, engines and computer chips use fluids to carry heat from walls. Stronger flow usually helps but costs power. We know of no general law on how good a surface can be. Here we prove one for walls that may be curved and have edges, as in ducts, fins and tubes. Left out are some shapes, such as free corners, and openings or cold walls that touch the warm ones. In every incompressible flow past such walls at rest, without slip, laminar or turbulent, forced or buoyant, the heat that walls of area A give off per time is, in the long-time mean, at most 0.63 K ρc D (α A² P/μ)^(1/3). The explicit factor K, finite for P > 0, corrects for edges, curvature and nearby openings or cold walls. It is close to 1 for thin thermal layers. D is the temperature difference between these walls and the entering fluid, the coldest part of the device, P the mean power dissipated by the flow, and μ, α and ρc are the constant viscosity, thermal diffusivity and heat capacity per volume. Frictional heat and conduction through outlets are neglected. So the Stanton number, formed with the temperature of the entering fluid, is at most (K/2)(f/Pr)^(1/3), with Fanning's friction factor f, formed with P, and Prandtl number Pr. For a given device, fluid and temperature difference, eight times the power at most doubles this limit. A law with this exponent was known for two plates. Judging by computed flows, the limit cannot be improved by more than a factor of 3.4: a simple pattern of inlets and outlets close to a wall reaches 30 percent of it, at every power if its size adapts. It gives heat exchangers an absolute scale. On this scale, 554 measurements on tubes, channels, fins and natural convection lie between 0.4 and 7 percent, and below 5 percent for walls covered here. Better surfaces may exist. The same limit holds for dilute passive solutes.

## Contents

- `paper/heat_transfer_limit_v1.pdf`: the paper (v1, 24 pages).
- `paper/heat_transfer_limit_v1.tex`: its LaTeX source.
- `paper/figures/figure_shares.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:55:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
