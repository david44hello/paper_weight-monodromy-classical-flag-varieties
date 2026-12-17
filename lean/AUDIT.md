# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 25.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `WMFlags.cor2_2_symmetry` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.cor4_2_grid` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.corC_numbers` | 57 | None |
| `WMFlags.corC_rank` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.lemma2_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.lemma2_1_all` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.lemma5_2_unique` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.lemma5_3_mu_inj` | 41 | `Quot.sound`, `propext` |
| `WMFlags.lemma5_3_mu_roots` | 42 | `Quot.sound`, `propext` |
| `WMFlags.monodromy_filtration_unique` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_2_pigeonhole` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_1_span` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_1_survivors` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_1_vandermonde` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_3_expansion` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_3_gysin` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_3_nonzero` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop3_3_3_revSign` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop7_1_dimension` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop7_2_gysin` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.prop7_2_plucker` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.sec3_2_signSum_idem` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.section3_dimensions` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.section7_1_typeD` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.theoremA_constant_ratio` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.theoremB_descent` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.theoremB_final_step` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.thm4_1_count` | 33 | `Quot.sound`, `propext` |
| `WMFlags.thm4_1_jet_surjective` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.thm6_1_injective` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.weil_numbers_inverse` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `WMFlags.weil_numbers_weights` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
