> **ID:** `Wave 34.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 419698](https://mathoverflow.net/q/419698)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Tikhomirov’s Apr 2022 MO comments (f(63) and weight-6 ratio), PR #88642 (n <= 6), and 2009 binary-digit reduction; retained scope is the arbitrary-n rank formula.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# An exact two-rank formula for the number of odd descent-set counts

**Target.** [Amdeberhan, MathOverflow 419698](https://mathoverflow.net/questions/419698/number-of-sets-s-for-which-number-of-permutations-in-s-n-with-descent-set-s)
asks for a formula or recurrence for the number f(n) of descent sets S
whose exact descent-class cardinality is odd. The Boolean rank
(popcount) reduction and the values for at most five binary ones are
prior: [Chebikin–Ehrenborg–Pylyavskyy–Readdy, §2](https://arxiv.org/abs/0705.2451).
A [Left to Solve formalization report](https://lefttosolve.com/p/mo-419698)
records only six small n-values and explicitly identifies this mismatch
with the arbitrary-n question. Our result is an all-n rank formula,
removing two entire middle layers from the exponential summation, and
an exact evaluation f(63)=2,290,502,554,263,486,464.
Novelty is a bounded search judgment, not a prioritized publication claim.

## 1. Parity and the Boolean lattice (prior reduction)

Write h for the number of ones in the binary expansion of n.
Let B be the Boolean lattice on an h-set with its bottom and top
removed, and m=|B|=2^h−2. Call a descent position essential if it is
a nonempty proper sum of the binary place values present in n.
The parity of the number of permutations whose descent set is contained
in T equals the parity of the multinomial for the composition with
breakpoints T. That multinomial is odd exactly when the binary addition
of the parts has no carries (Lucas's theorem or the factorial
valuation formula). In this case the binary supports of the cumulative
sums are successive proper subsets of the h present places, forming
a chain in B. Conversely every such chain supplies a no-carry
composition. Inclusion–exclusion for exact descent sets, modulo 2,
therefore says: for D⊆B corresponding to the essential positions
in S, the exact descent-class cardinality has the parity of the number
of chains in D, including the empty chain. Nonessential positions have
no effect on the parity. Thus f(n) is 2^{n−1−m} times the number of
subsets of B with odd chain count.

## 2. Formula eliminating two full ranks

For h≥3 choose any consecutive pair of proper ranks r,r+1, with
u=binom(h,r) and v=binom(h,r+1) elements. Write X,Y for those levels.
For each subset D of the other levels, put

```math
L_D(S)=1+\sum_{W\in D:W\subsetneq S}L_D(W),\qquad
R_D(S)=1+\sum_{W\in D:S\subsetneq W}R_D(W)
\quad\text{in }\mathbb F_2.
```

Compute the first in ascending size and the second in descending size.
They count, modulo 2, chains strictly below or strictly above S in
D, each including the empty chain. Set

```math
c=1+\sum_{W\in D}L_D(W),\quad
a_S=L_D(S)R_D(S)\ (S\in X),\quad
b_T=L_D(T)R_D(T)\ (T\in Y).
```

Finally let M be the u×v matrix with

```math
M_{S,T}=\mathbf1_{S\subset T}L_D(S)R_D(T).
```

Every chain contains at most one element of each of X,Y. A chain
containing both S⊂T cannot have an element strictly between them,
because ranks r and r+1 are consecutive. Thus if x,y are the
membership vectors on X,Y, respectively, its total chain-parity
polynomial is

```math
Q_D(x,y)=c+a^\top x+b^\top y+x^\top M y.
```

This covers disjointly the cases neither level, only one of the
two levels, or both.

Define E(D)=0 unless the two linear systems My=a and M^T w=b
are both consistent over F_2. If they are, choose any solution y0 of
My=a and put

```math
E(D)=(-1)^{c+b^\top y_0}\,2^{u+v-\mathrm{rank}(M)}.
```

The sign is independent of the solution because b is in the row
space of M. Indeed summing (-1)^{Q_D(x,y)} over x gives zero unless
My=a, and otherwise gives 2^u (-1)^{c+b^Ty}. Summing the latter sign
over the affine solution space in y gives zero unless
b annihilates ker M, precisely M^T w=b being consistent. This proves
E(D) is the signed count over all choices in the two levels.

Consequently the answer for arbitrary n with h≥3 is

```math
f(n)=2^{n-1-m}\,\frac{2^m-\sum_{D\subseteq B\setminus(X\cup Y)}E(D)}2.
```

The small cases are f(n)=2^{n−1} for h=1, and f(n)=2^{n−2} for h=2
(two incomparable proper sets, so the parity polynomial is
1+x_1+x_2). Taking r=floor(h/2) is admissible for h≥3 and makes the
formula use 2^{m-u-v} polynomial-size GF(2) eliminations. Unlike
direct enumeration through the parity reduction, it does not sum
over either of the two removed levels.

## 3. Exact evaluation at six binary ones

For h=6 take r=3, so u=20,v=15 and fix subsets at ranks 1,2,5.
Rank 5 is indexed by the unique missing element. The two fixed sets
of flags from ranks 1 and 5 give four types of elements (in neither,
in rank-1 flag, in rank-5 flag, in both). Their multiplicities
a,b,c,d sum to 6. Relabeling the ground set preserves every chain,
so only the 84 quadruples need evaluation, weighted by the
multinomial 6!/(a!b!c!d!). For each, the 15 rank-2 flags range
independently. The resulting signed sum is 30,680,909,900,414,976,
giving (2^62−30,680,909,900,414,976)/2 =
2,290,502,554,263,486,464. For any n with six binary ones the same
integer is multiplied by 2^{n−63}. The C++ replay uses binary Gaussian
elimination; the alternate version eliminates the transposed system
first.
