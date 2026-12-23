# S0410 formalization scope

Status: 🟡 verified partial result, not a closure of the complete ranked row.

## Checked statements

The modules under `KiwiLean/S0410` define the semantic divisor profile of a finite set of exponent vectors and the predicate `PureO`. They prove:

- `low_pure : PureO (n := 3) lowH`, using the four explicit facets `(0,3,6)`, `(2,5,2)`, `(4,1,4)`, `(6,3,0)`.
- `high_pure : PureO (n := 3) highH`, using `(0,0,9)`, `(2,2,5)`, `(2,5,2)`, `(5,2,2)`.
- `mid_not_pure : ¬ PureO (n := 3) midH`, where `midH` is the coordinatewise midpoint with degree-seven entry 18.

The midpoint proof normalizes every realization to four distinct degree-nine facets, sorts their indices, and excludes every strictly ordered quartet. The checked census has 231 kernel certificates covering all 341,055 quartets, with at most 1,999 quartets per certificate. The filter order is full degree-five coverage, degree-seven count 18, degree-eight count 10, and degree-six count 23. Checked mask tables connect the computation to the semantic divisor profile; no external computation is a Lean premise.

## Reproducible verification

From `formalization` run:

```bash
S0410_JOBS=2 ./replays/check-s0410.sh
```

The replay checks the source hashes, compiles every module from empty local oleans with `-DwarningAsError=true --error=hasSorry`, uses `decide +kernel` rather than `native_decide`, and prints the axiom dependencies of both endpoints, the aggregate census, and `mid_not_pure`. The observed cold replay took about 10 minutes 35 seconds with two workers in the sandbox. The approximately 4 GB cgroup limit is why the census is partitioned; `S0410_JOBS=1` is the lower-memory option.

The final audit reports only `propext`, `Classical.choice`, and `Quot.sound`. `censusPairsCovered_eq` reports no axioms, and `chunkCensus_certified` reports only `propext` and `Quot.sound`.

## Outstanding ranked scope

This is not a ✅ closure of S0410. Still unformalized are:

- the arbitrary-field level-algebra companion for the midpoint, including its type-four assertion;
- the codimension-one and codimension-two interval properties needed for the claim that three is the first failing codimension;
- any general interval claim for level Hilbert functions, which the manuscript explicitly does not make.

The exact rational quotient presentation recorded in the assigned ledger is derivation evidence only and is not used as an unstated Lean assumption.
