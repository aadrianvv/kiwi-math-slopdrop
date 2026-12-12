# Replay of the shore checks (verification campaign, 2026-12)

Each script was run as shipped, from this directory, with `python3 <script> < /dev/null` (Python 3.13, standard library only; the scripts import each other, so do not use `python3 -I`), one at a time on one core, with a 600 s limit. None of these scripts is a proof step: the README calls them exact local replays and exploratory utilities, and the finite catalogue is in [../../finite/AUDIT.md](../../finite/AUDIT.md). Exit status, wall time and the last output line (truncated to 120 characters) were:

| Exit | Script | Seconds | Last output line |
|---|---|---|---|
| 0 | `explore_speyer_ballot_kernels.py` | 0.8 | `7 7 L [1] R [1]` |
| 0 | `explore_speyer_disjoint_triangle_simultaneous_geometry.py` | 38.0 | `termwise certificates 0 90` |
| 0 | `explore_speyer_single_triangle_rank7_shores.py` | 0.3 | `hub [1, 2, 3, 5, 9, 13, 17, 27, 33, 38, 49, 65, 73, 81, 94, 97, 110, 121] cubes 0 hubs 6` |
| 0 | `explore_speyer_strict_three_flag_receiver_geometry.py` | 0.2 | `obstruction Counter({(1, 1, 0): 12, (1, 0, 1): 6, (1, 0, 0): 1})` |
| 0 | `explore_speyer_two_triangles_all_supports.py` | 22.1 | `{None: 349, 6: 6, 2: 38, 4: 22, 5: 14, 3: 47, 1: 22, 7: 2} [22, 2629, 238, 6915, 448]` |
| 1 | `explore_speyer_two_triangles_dependent_supports.py` | 0.0 | `json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)` |
| 0 | `explore_speyer_two_triangles_doubled_directions.py` | 0.6 | `verified structural certificates 1` |
| 1 | `explore_speyer_two_triangles_first_attachment.py` | 2.9 | `AssertionError: ([2, 3, 4, 5, 8, 16, 25, 32, 64, 75, 88, 112, 121], 12, 1, 6272, 8064, 6284, 8076, 0, 1)` |
| 0 | `search_negative_cubic_mixed.py` | 86.2 | `binary 7 checked 119 min 1` |
| 0 | `search_speyer_cyclic_reserve_failure.py` | 24.2 | `obstruction [39, 62, 22, 37, 25, 46, 32, 24, 14, 1, 2] {3: [(-1, 1), (-6, 6), (-6, 6), (-9, 9), (-5, 5), (-9, 9), (-9, 9` |
| 1 | `search_speyer_high_score_prefix.py` | 0.0 | `json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)` |
| 0 | `search_speyer_single_free_diagonal.py` | 5.4 | `verified exact alternating family for ranks 2 through 6` |
| 0 | `search_speyer_single_triangle_pair_obstruction.py` | 33.8 | `2487 {0: 2487}` |
| 0 | `verify_cubic_mixed_beta.py` | 5.1 | `K_3,6 with same-side link: cubic correction 21 curve degree 36` |
| 0 | `verify_induction_stall_and_cubic.py` | 0.1 | `Vamos maximal primal and dual: 0 0 cubic corrections: [6, 6, 6, 6, 6, 6, 6, 6]` |
| 0 | `verify_speyer_balanced_rank7_fano_crowded.py` | 0.7 | `3 [1, 2, 3, 4, 5, 6, 7, 89, 106, 8, 116, 16, 32, 64] [24, 112, 190, 137, 36, 0, 0] connected True` |
| 0 | `verify_speyer_balanced_rank7_triangle_free_cubic.py` | 8.3 | `orbits 153 connected orbits 153 minimum g3,g4,g5 [57, 29, 4] max cyclic flats 128` |
| 0 | `verify_speyer_ballot_divided_symmetrization.py` | 0.5 | `ballot localization 53 exact matroids` |
| 0 | `verify_speyer_cap_delannoy_probabilities.py` | 0.7 | `Checked 896 singleton and 1917 two-cut coefficient settings.` |
| 0 | `verify_speyer_cyclic_free_coextension.py` | 0.8 | `cyclic subset convolution: 804 exact marked matroids` |
| 0 | `verify_speyer_disjoint_no_four_mark_fixture.py` | 0.3 | `20-point disjoint-triangle fixture, upper losses 2 candidate lower supports 8` |
| 0 | `verify_speyer_disjoint_triangle_mark_selection.py` | 0.2 | `verified selections 1` |
| 0 | `verify_speyer_fano_triad_arbitrary_amalgam.py` | 3.3 | `7 13 old min d 0 right 0 glued 0` |
| 0 | `verify_speyer_free_separator_transfer.py` | 2.0 | `Vamos x Vamos: {1: 1391, 2: 4906, 3: 6841, 4: 4745, 5: 1680, 6: 276, 7: 16}` |
| 0 | `verify_speyer_half_imbalance_receiver.py` | 88.7 | `nontrivial whole sender None` |
| 0 | `verify_speyer_low_score_deletion_contraction_expansion.py` | 5.9 | `3 5 10 checked 28` |
| 0 | `verify_speyer_low_series_pair_first_attachment.py` | 5.5 | `300 source/receiver pairs, 33 positive sources, all paid by first attachment` |
| 0 | `verify_speyer_near_free_separators.py` | 0.2 | `(21, 42, 4)` |
| 0 | `verify_speyer_nested_cap_bound.py` | 9.5 | `Checked 273302 coefficients: cap bound, duality, and the b=1 formula.` |
| 0 | `verify_speyer_omega_boundary.py` | 1.5 | `checked 3630 eligible cuts across 198 matroids; 61864 terms with multi-flat forced chains` |
| 0 | `verify_speyer_positive_envelope.py` | 7.2 | `Vámos 8 2 16 72 (643525304946475, 7636010352760425, 42117628048626098, 143222376000643041, 335748701848943058, 574650922` |
| 0 | `verify_speyer_positive_first_halfline_slice.py` | 5.1 | `10 4750` |
| 0 | `verify_speyer_rank7_affine_cube_residual.py` | 74.1 | `16 591584 228 228 [244, 150, 28]` |
| 0 | `verify_speyer_saturated_dense_spanning_exterior.py` | 2.5 | `r,c,q,g,A,K 19 19 9 0 0 45` |
| 0 | `verify_speyer_shared_two_triangle_quintic_geometry.py` | 140.4 | `cube fixture [1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 32, 33, 64, 112, 114] [12, 7, 7, 5, 2]` |
| 0 | `verify_speyer_single_triangle_three_scores.py` | 0.2 | `24-point three-hub fixture: [(0, 13), (0, 9), (0, 5)] (1, 13)` |
| 0 | `verify_speyer_singleton_two_flag_threshold.py` | 2.9 | `arbitrary threshold and lowest mark 1637 1637` |
| 0 | `verify_speyer_three_common_with_four_fixture.py` | 0.1 | `nonaffine upper: both core scores cannot lie in its fixed complement` |
| 0 | `verify_speyer_two_ray_terminal_grouping.py` | 3.3 | `10 2037` |
| 0 | `verify_speyer_two_triangles_small_geometry.py` | 0.1 | `{(1, 2, 1): 1, (0, 0, 0): 1}` |

The three nonzero exits are expected:

* `explore_speyer_two_triangles_dependent_supports.py` and `search_speyer_high_score_prefix.py` read a JSON list of samples from standard input or a file argument (line 52, resp. 48) and stop with `JSONDecodeError` on empty input. No such input file is bundled.
* `explore_speyer_two_triangles_first_attachment.py` stops on an assertion for a non-3-connected input (a 2-separation on the pair 4, 5). See `review/ARCHIVE-RESPONSES.md`, section "Speyer first-attachment failure": this is outside the 3-connected hypothesis of the shared-triangle argument and is not a counterexample to a stated claim.

The five short replays suggested in the README all exit 0. The 15-point cube fixture of the shared-two-triangle note gives `[12, 7, 7, 5, 2]` (12 score orders, 7 live cube losses, 5 and 2 receivers of the two kinds), as stated in that note. `verify_speyer_rank7_affine_cube_residual.py` reproduces the 16-point counts 591,584 and 228 and the minima (244, 150, 28) quoted in the triangle-free reduction note.
