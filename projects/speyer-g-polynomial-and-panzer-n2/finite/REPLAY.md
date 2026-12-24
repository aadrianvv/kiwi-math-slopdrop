# Replay record for the finite catalogues (verification campaign, 2026-12)

This file records what the review re-ran, on one core, with each single computation capped at ten minutes. It also records what was not re-run. "Zip" means one of the three replay archives in this folder. They were extracted outside the repository.

## Build

* nauty: the zipped notes used nauty 2.9.3. The review built nauty 2.8.8 (`./configure && make nauty.a`, 21 s). A different nauty version gives different canonical labels, so the catalogue files were compared as **sets of isomorphism classes** with [`checks/catalogue-keys.cpp`](checks/catalogue-keys.cpp). That tool has the zipped enumerator's `key()` and a main that prints one key per line.
* Each C++ program was built with `g++ -O3 -march=native -std=c++17`: the enumerator, the key tool, the affine generator and the hyperplane deduplicator against `nauty.h`/`nauty.a`, and both scorers stand-alone.

## Catalogue generation (completeness)

| Run | Command (zip sources) | Exit, time | Outcome |
|---|---|---|---|
| sizes 6–15 from wheels | `enumerate_speyer_small_binary_catalogue 15 cat` | 0, 162 s | low-rank-orientation counts by size equal the Chun–Mayhew–Oxley table; at 14: 1, 121, 3360, 10035; at 15: 0, 1, 140, 10012, 81218 (ranks 3–7) |
| 15-5, 15-6, 15-7 vs zipped files | key tool, `sort`, `comm` | 0 | identical sets of classes |
| 16-5, 16-6 from regenerated 15 | `… target 16 R p OUT` | 0, 6 s and 158 s | 142 and 27,135; identical class sets to the zipped files |
| 16-7, six generation shards | `… target 16 7 b OUT K 6`, K = 0…5, zipped 15-7 and 15-6 as parents | 0, 238–256 s each | shard totals 538,888 / 539,021 / 538,179 / 539,020 / 538,841 / 538,542, equal to the zipped note; shard 0 is contained in the zipped 16-7 class set; the set comparison of the union with the zipped file was stopped unfinished |
| 16-7 file | `sha256sum` | 0 | `565f0ece…cad93` as stated; the copies in both zips are identical |
| 17-5 from zipped 16-5 | `… target 17 5 c OUT` | 0, 4 s | 128, identical class set to `lower-rank-17/` |
| 17-6 from zipped 16-6, 16-5 | single run | 124 (killed at 600 s) | not completed as one run |
| 17-6, three shards | `… target 17 6 c OUT K 3`, K = 0, 1, 2 | 0, 256 s, 230 s, 220 s | union is 68,454 classes, identical to `lower-rank-17/speyer-binary-catalogue-17-6.txt` |
| 17-7, reduced instance | `… target 17 7 c OUT 0 256` (shard 0 of 256) | 0, 60 s | 281,225 classes |
| 17-7, full | not run | — | estimated at more than two hours on one core; the 171 MB output, its SHA-256 `172cc831…` and the count 3,622,591 were **not** reproduced |
| affine omitted sets 1–14 | `enumerate_speyer_affine_holes_canonical 14 aug` | 0, 2 s | byte-identical to `augmissing-*.txt`; 696 classes in total, including the empty omitted set |
| affine covering list, 1–10 omitted | `enumerate_speyer_affine_near_full.py cover`, `complement`, then the hyperplane deduplicator | 0, 24 s | 1, 1, 1, 2, 2, 4, 6, 11, 15, 29, the same as canonical augmentation |
| nonaffine pentagon cosets | `python3 nonaffine/enumerate_speyer_dense_pentagon_cosets.py 35 OUT` | 0, under 1 s | 39,899 / 10,555 / 2,090 / 290 / 25 / 1, as `gen.log` |
| nonaffine dedup | `dedup_speyer_binary_hyperplane_incidence rep-N.txt OUT` | 0 | 13, 8, 3, 2, 1, 1; outputs byte-identical to `canonical-35…40.txt` |
| nonaffine greedy variant | `python3 nonaffine/enumerate_speyer_dense_pentagon_cosets_greedy.py 35 OUT`, then dedup | 0, under 1 s | the same classes at every size |

The two Python enumerators need two arguments, a lower bound (at least 35, or at least 29 for the greedy variant) and an output directory. Without them they stop with `IndexError`.

## Scoring

| Input | Command | Exit, time | Outcome |
|---|---|---|---|
| all regenerated catalogues, sizes 6–15 | `score N R FILE` | 0, 33 s | 106,339 matroids, no negative coefficient; 14-7 minima (6,20,35,35,21,0,0) as stated |
| 15-5, 16-5, 17-5 | same | 0, under 1 s each | minima as in the notes and logs |
| 15-6, 16-6, 17-6 | same | 0; 2 s, 8 s, 27 s | 17-6 minima (36,180,363,320,130,20), as stated |
| 15-7 | same | 0, 22 s | (10,38,69,70,37,6,0) |
| 16-7 (zipped file) | same | 0, 290 s | 568,593 tested, no negative, (15,67,128,129,74,14,0) |
| 17-7 reduced instance | `score 17 7 FILE x only-three-connected` | 0, 327 s | all 281,225 are 3-connected, no negative, minima (30,152,318,346,198,40,0), each at least the stated global minimum |
| marked mode, 14-7 and 15-7 | `score N 7 FILE marked` | 0, 23 s and 317 s | no bad mark; minima (0,6,15,20,10,0,0) and (0,6,15,20,10,2,0), as stated |
| affine 50–64, all degrees | `score_speyer_dense_binary_quintic N FILE K` | 0, 142 s for all 105 | every line equals the zipped `score-N-gK.log` |
| nonaffine 35–40, all degrees | same | 0, 17 s for all 42 | every line equals `nonaffine/score-N-gK.log` (196 coefficients) |

The second-difference mode (`second`) was not re-run.

## Independent checks of the scorers

* [`checks/crossvalidate-small-scorer.py`](checks/crossvalidate-small-scorer.py) compares the small scorer with the torus-localization computer of [`../checks/verify-quadratic-penultimate-small.py`](../checks/verify-quadratic-penultimate-small.py). The runs used arguments `7 60 2 5 3`, `9 120 3 6 7` and `10 40 4 6 8`, and covered 220 random simple connected binary matroids of rank 2–6 on at most 10 elements. There were 0 mismatches (3 s, 24 s, 32 s).
* Duality: the scorer gives identical vectors for each of the 10,035 matroids in 14-7 and for its binary dual.
* [`checks/check-beta-and-minus-one.py`](checks/check-beta-and-minus-one.py) checks two invariants on 3,000 rank-7 vectors at 16 and at 17 points: $`g(-1)=-1`$ holds for all of them, and $`g_1`$ equals the beta invariant, computed from the rank function, on 108 of them.
* The dense scorer agrees with the small scorer in all seven degrees on 30 rank-7 matroids with 17 points (74 s).
* Witnesses reproduced: the first row of the 17-point catalogue gives $`(96,640,1607,2010,1342,455,61)`$, and the 14-element matroid of the priority note gives $`(40,216,415,369,157,27,1)`$. The 64-point affine geometry and the 40-point nonaffine representative give the vectors stated in the notes.
* [`checks/check-nonaffine-reps.py`](checks/check-nonaffine-reps.py) checks each of the 28 nonaffine representatives: it is simple, has rank seven, is triangle-free and is nonaffine.

The "independent Python evaluator" mentioned in [AUDIT.md](AUDIT.md) is not in the repository, so it was not run. The checks above were used in its place.
