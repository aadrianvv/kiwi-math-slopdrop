# S0410 formalization scope

Status: 🟡 verified partial result, not a closure of the complete ranked row.

## Checked statements

The modules under `KiwiLean/S0410` define the semantic divisor profile of a finite set of exponent vectors and the predicate `PureO`. They prove:

- `low_pure : PureO (n := 3) lowH`, using the four explicit facets `(0,3,6)`, `(2,5,2)`, `(4,1,4)`, `(6,3,0)`.
- `high_pure : PureO (n := 3) highH`, using `(0,0,9)`, `(2,2,5)`, `(2,5,2)`, `(5,2,2)`.
- `mid_not_pure : ¬ PureO (n := 3) midH`, where `midH` is the coordinatewise midpoint with degree-seven entry 18.

The midpoint proof normalizes every realization to four distinct degree-nine facets, sorts their indices, and excludes every strictly ordered quartet. The checked census has 231 kernel certificates covering all 341,055 quartets, with at most 1,999 quartets per certificate. The filter order is full degree-five coverage, degree-seven count 18, degree-eight count 10, and degree-six count 23. Checked mask tables connect the computation to the semantic divisor profile; no external computation is a Lean premise.

### Arbitrary-field level and Hilbert companion

`Level.midTop` is the vector-valued top trace with three monomial coordinates and one binomial coordinate, exactly as in the manuscript. Over every field `K`, the development proves:

- `Level.midTop_surjective` and `Level.mid_top_finrank`, so the top grade has dimension four;
- `Level.mid_level_pairing_injective` for every `r ≤ 9`, giving the level/top-multiplication assertion;
- `Hilbert.mid_grade_finrank (r)`, so every quotient grade has finite dimension exactly `midH r`, including zero above degree nine.

The ten required matrix ranks are `(1,3,6,10,15,21,23,18,10,4)`. Each generated certificate proves an upper bound by explicit zero/single/pair row identities and a lower bound by a lower-triangular diagonal-one pivot submatrix. Finite identities are checked over `ℕ` with `decide +kernel` and then cast to an arbitrary field. A separate theorem proves independence of the column `Fintype` instance. The deterministic generator is `replays/generate_s0410_ranks.py`; it also checks every row identity, pivot entry, and exact rank before emitting Lean.

### Codimension one

`pureO_one_iff` characterizes every one-variable pure profile as `unitProfile d`: one in degrees at most `d` and zero afterward. `intervalProperty_one` proves the exact one-coordinate Interval Conjecture in codimension one. Two such profiles that agree away from one coordinate are either equal or adjacent socle-degree profiles, so every intermediate value is realized by an endpoint.

## Reproducible verification

From `formalization` run:

```bash
S0410_JOBS=2 ./replays/check-s0410.sh
```

The replay checks the source hashes, compiles every module from empty local oleans with `-DwarningAsError=true --error=hasSorry`, uses `decide +kernel` rather than `native_decide`, and prints the axiom dependencies of the endpoints, aggregate census, midpoint exclusion, level theorems, all ten ranks, the Hilbert-vector theorem, and the codimension-one interval theorem. The approximately 4 GB cgroup limit is why the census is partitioned; `S0410_JOBS=1` is the lower-memory option.

The final cold replay, including the interval module, expanded level/rank/Hilbert modules, and all 231 census chunks, passed with exit 0 in 839 seconds using two workers. The interval module also passed an independent strict compilation, importable build, and axiom audit. The final audit reports only `propext`, `Classical.choice`, and `Quot.sound`; `censusPairsCovered_eq` reports no axioms, and `chunkCensus_certified` reports only `propext` and `Quot.sound`.

## Outstanding ranked scope

This is not a ✅ closure of S0410. The sole remaining mathematical obligation is the general codimension-two Interval Conjecture needed for the claim that three is the first failing codimension. The manuscript cites Boij–Migliore–Miró-Roig–Nagel–Zanello, Proposition 4.5, for this assertion but does not reproduce its proof. The cited proof uses a separate characterization of codimension-two level h-vectors and a Hilbert–Burch degree-matrix construction; neither the characterization nor that construction follows from the checked rank, level, or Hilbert-companion modules, and neither is formalized here. Thus the remaining obligation is a substantial independent algebra development, not a gap in the verified ternary counterexample. Codimension one is now checked, and no general interval claim for arbitrary level Hilbert functions is made.
