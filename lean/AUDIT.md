# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HeatLimit.Paper.appendix_A_constants` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_2` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_2_without_power` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_3_a` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_3_b` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_4` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.corollary_6_5` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.eight_times_the_power` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.example_two_plates` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.example_with_a_rim` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.example_without_edges` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.large_Ra` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.lemma_3_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.proposition_3_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.proposition_3_3_conduction` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.proposition_6_6` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.proposition_6_6_convection` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.start_does_not_matter` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.temperature_range` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_3_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_4_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_5_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_5_2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_5_2_factor` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.theorem_5_2_monotone` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HeatLimit.Paper.trial_functions_fit` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
