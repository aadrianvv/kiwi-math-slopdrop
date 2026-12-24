# S0704 scope: both Möbius monotonicities without realizable monotonicity

Status: ✅ `KiwiLean.S0704.s0704_ranked_closure` proves the complete ranked counterexample and passes the strict two-module cold replay with 18 allowed-axiom reports.

## State space and kernel

`Basic.lean` defines a four-element diamond `Diamond`, a six-element diamond `Upper`, and their ordinal sum `State`. Thus every `stateA` vertex is below every `stateB` vertex. Kernel-checked instances provide `PartialOrder`, `Lattice`, `OrderBot`, and `OrderTop` on all three types. The bottom of `State` is `stateA o`, its top is `stateB T`, and `card_state` proves `Fintype.card State = 10`.

The integer matrix `Pnum` is exactly `180 • P`, where `P` is the actual rational transition matrix. The finite certificates prove:

- every entry of `Pnum` is strictly positive, with minimum `9`, so every entry of `P` is at least `1/20`;
- every row of `Pnum` sums to `180`, and `P_rowStochastic` proves that every row of `P` sums to one.

## The three monotonicity hypotheses

`zeta` is the order zeta matrix and `M` is its explicit inverse. `M_mul_zeta` and `zeta_mul_M` prove both inverse identities. `DownwardMobius P` and `UpwardMobius P` are respectively nonnegativity of

```text
M * P * zeta
M.transpose * P * zeta.transpose.
```

The integer certificates `downward_scaled` and `upward_scaled` prove the corresponding statements for `Pnum`; the matrix-cast lemmas transfer them to the actual rational kernel.

`StochasticMonotone P` quantifies over every comparable pair `x ≤ y` and every `U : Finset State` satisfying the explicit upset predicate. It proves

```text
∑ u ∈ U, P x u ≤ ∑ u ∈ U, P y u.
```

This is the direct all-upsets definition, not a weaker principal-upset or supplied-coupling variant. The scaled certificate checks the finite statement by `decide +kernel`.

## Exact realization predicate and obstruction

`Realizable Q` asks for a natural number `n`, maps `F : Fin n → State → State`, and weights `w : Fin n → ℚ` such that:

- every `F i` is monotone;
- every weight is nonnegative and the weights sum to one;
- for every `x,y`, `Q x y` is exactly the weighted sum of the indicators `F i x = y`.

This is an arbitrary finite-support random isotone map with the prescribed row marginals. Since the state space is finite, considering a finite list loses no generality; the maps are not required to be deterministic, independent, or drawn from a restricted coupling family.

`Closure.lean` defines the projection to the original four-element diamond and the obstruction

```text
L(Q) = Q(o,Bb) + Σ_i Q(b,a_i) - Q(a,Bb) - Σ_i Q(t,a_i) - Q(t,T).
```

`obstruction_P` kernel-checks `L(P) = 7/60`. For every monotone deterministic map `F`, its projected diamond map is monotone and `diamondObstruction_le` proves that its obstruction is nonpositive. The argument uses only the diamond order: the two positive events are disjoint, and each positive event is cancelled by one of the negative events.

If a finite weighted realization existed, linearity would give

```text
L(P) = Σ_i w_i L(delta (F i)) ≤ 0,
```

contradicting `L(P) = 7/60 > 0`. `not_realizable` formalizes this weighted-sum contradiction without any linear-programming or external realization theorem.

## Ranked boundary and verification

The ranked row asks for a strictly positive ten-state kernel on a bounded lattice satisfying both Möbius conditions and stochastic monotonicity but lacking joint isotone realization. All of those obligations are proved. No minimum state count, reversibility, or separation on particular families such as Boolean lattices is claimed.

From `formalization/` run:

```bash
./replays/check-s0704.sh
```

The replay checks source hashes and rebuilds `Basic` and `Closure` sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires all 18 axiom reports, rejects forbidden placeholders/custom axioms, and confirms that every report uses only `propext`, `Classical.choice`, and `Quot.sound`. All finite computations use `decide +kernel`; `native_decide` is not used. No ranked obligation remains.
