> **ID:** `Wave 44.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 486510](https://mathoverflow.net/q/486510)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Entire rectangle-partition sign classification is checked; the broader weighted poset-map generalization is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Credits the open-math-agents Lean-checked refutation of the literal question by an empty-support zero (Left to Solve review: $`s=5,u_c=1,n_L=1,n_R=2`$, 28 Nov 2026); retained scope is the exact corrected feasible sign and zeros, plus a poset-map generalization.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-44-1.md)

---

# The exact sign of the rectangle-partition Wronskian

**Theorem.** Let P_a(q) and P_b(q) be the partition enumerators for a×m and b×m rectangles, where m≥1 and a>b≥0. Then

```math
[q^t]\, q(P_a' P_b - P_a P_b') > 0 \iff b+1 \le t \le m(a+b),
```

and is zero otherwise. For a=b all coefficients vanish, and switching a,b negates the coefficients. In [MathOverflow 486510](https://mathoverflow.net/questions/486510/proving-the-sign-pattern-in-a-sum-involving-partition-counting-functions), a=n_L, b=n_R, m=u_c and t=s−u_c. Thus on the question's full feasible support the proposed strict sign holds, while outside it the literal conjecture fails. (The question, posted January 2025, asks whether $`\operatorname{sgn}D=\operatorname{sgn}(n_L-n_R)`$ for $`0<u_c<s`$, $`0<n_L,n_R\le s-u_c`$; with $`n_L>n_R`$ the exceptions in that range are exactly $`t=n_R`$ and $`t>u_c(n_L+n_R)`$, where $`D=0`$.) The empty-support defect was already noted and Lean-checked; the result here is the complete, nondegenerate sign theorem.

## Proof by swapping independent blocks

Conjugate the diagrams and pad to exactly m columns. Then X=(x_1≥⋯≥x_m) has entries 0,…,a, and Y=(y_1≥⋯≥y_m) has entries 0,…,b. The coefficient is the sum of |X|−|Y| over all such ordered pairs of total size t.

Group the pairs by the pointwise upper and lower words U_i=max(x_i,y_i), V_i=min(x_i,y_i). Both are weakly decreasing. At every i with U_i>V_i, one chooses which of X or Y gets U_i. Join i to i+1 if U_{i+1}>V_i. Such a join implies U_i>V_i and U_{i+1}>V_{i+1}. A valid choice must keep the same recipient of U across any join: switching would put V_i and then U_{i+1} into one of the two sequences, making it increase. Conversely, these are the only restrictions from decreasing order. Where no join occurs, either recipient works because even the smaller first entry is at least the larger second entry. Where a join occurs, constant recipient works because U and V are separately decreasing.

Therefore each connected block of strict positions has one sign choice. A block containing i with U_i>b is forced to give U to X; all others are free. These choices are mutually independent: U_i≤a and V_i≤b hold in each class that arises, so bound b is the only lock. Let Δ_C=Σ_{i∈C}(U_i−V_i)>0. If f blocks are free, the sum of |X|−|Y| over this class is exactly

```math
2^f \sum_{C\text{ forced}} \Delta_C ,
```

as each free block cancels. In particular every class is nonnegative, and is positive exactly when some column exceeds b. If t≤b no column can do so. If t>m(a+b), no pair exists. For b+1≤t≤m(a+b), choose an integer k in [b+1,ma]∩[t−mb,t]. Such an X of size k with x_1>b exists: begin with x_1=b+1, fill the remainder of this column up to a, then fill subsequent columns from left to right with height at most a. A Y of size t−k in [0,mb] exists by the same fill rule. Thus at least one class is positive. This proves all signs.

## Strong form and extension to poset maps

Within a class (U,V), the distribution of |X|−|Y| for a uniform admissible pair is a deterministic nonnegative shift plus a sum of independent symmetric signs times Δ_C. Swapping the signs of all free blocks couples the two orders so their differences have sum twice the forced contribution. In particular X's size stochastically dominates Y's under each fixed total size; strict sign of the first moment is an immediate consequence.

The same argument works for two order-preserving integer maps on an arbitrary finite poset with common lower bounds and pointwise upper bounds A(x)≥B(x) (possibly varying). Hold the pointwise min V and max U fixed. For every comparable x<y with U(x)>V(y), add an undirected equality edge between orientation choices. Its endpoints necessarily have distinct values, by monotonicity of U and V. Equality of choices on every such edge is necessary and sufficient for both maps to be isotone. A component containing U(x)>B(x) must give the high value to the first map; all other components are free. Positive site weights may replace the size because pointwise total is preserved. This gives the same componentwise formula and a nonnegative difference at every fixed weighted total. The sharp interval for unit weights is given below.

## Prior work and what is new

The source gave the Wronskian identity and observed that naive two-term pairing sometimes has the wrong sign. [Left to Solve PR 38199](https://github.com/lefttosolve2/open-math-agents/pull/38199) establishes a zero outside feasible support, and its [review](https://lefttosolve.com/p/mo-486510) explicitly leaves the feasible-range theorem untouched, with numerical checks. Not counted as a new refutation. Searches for the source ID, q-binomial Wronskians, and min/max swapping found related q-log-concavity papers and public proof registries, but no matching feasible-range statement or component argument. The novelty claim is provisional.

Related methodology: Lam and Pylyavskyy's cell-transfer work uses pointwise min/max and swaps to compare P-partition enumerators. Its usual product inequalities concern the total monomial weights rather than this signed imbalance at a fixed total; we make no claim to a novel general swapping technique. See T. Lam and P. Pylyavskyy, [Cell transfer and monomial positivity](https://arxiv.org/abs/math/0505273) (J. Algebraic Combin. 2007) and [P-partition products and fundamental quasi-symmetric function positivity](https://arxiv.org/abs/math/0609249) (Adv. Appl. Math. 2007).

Replay checks recurrence coefficient signs independently of the proof and computes the component formula by enumerating actual pairs.

What this writeup adds: the exact sign and zero set on the full range (Lean-checked, `formalization/KiwiLean/Wave44_1.lean`, `wronskian_pos_iff`, `wronskian_zero_outside`), via the block-swap formula, and the poset-map generalization with its sharp support interval (not formalized).

## Sharp positive support for general posets with unit weights

The preceding claim did not assume a simple support interval; in fact one exists whenever the site weights are all one. Suppose both maps use common integer lower bounds ℓ(x) and nested finite integer upper bounds A(x)≥B(x). Normalize these to isotone envelopes

```math
L(x)=max_{y \le x} \ell(y), \quad A*(x)=min_{y \ge x} A(y), \quad B*(x)=min_{y \ge x} B(y).
```

The map sets do not change; if L is not below B* there are no pairs. Otherwise both maps have common minimum L and maxima A*, B*. For each eligible x with A*(x)>B*(x), let F_x(y) be L(y) off the upset of x and max(L(y), B*(x)+1) on that upset. The least feasible first map with f(x)>B*(x) is F_x. Its feasibility follows since for y≥x, A*(y)≥A*(x)>B*(x). Hence

```math
\begin{aligned} T_{\min} &= \min_{x:\,A^*(x)>B^*(x)} \Bigl(\sum_y F_x(y) + \sum_y L(y)\Bigr),\\ T_{\max} &= \sum_y A^*(y) + \sum_y B^*(y) \end{aligned}
```

are the endpoints of the strict-positive interval. If there are no eligible x, the signed coefficients are identically zero.

Indeed, the most saturated pair belongs to each eligible forced class of pairs f(x)>B*(x), and the smallest pair in that class is (F_x,L). To ascend from a particular first map to A*, increase one coordinate by one at a maximal site where it differs from A*. A strict successor already equals its cap, which is at least A*(x), so the increased value still respects order. The same step for the second map uses B*. This path of unit changes visits every integer total between the two extremal pairs and preserves the forcing condition. The min/max block formula of the previous section says that the sign is positive iff such a forced pair exists. This sharp support theorem keeps positive same-site weights for the nonnegativity conclusion, but the interval assertion uses unit weights.

## Reproducibility

SANITY-ONLY (the rectangle theorem is checked in Lean; the poset sections are proved in
the text). From the repository root:
`python3 results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/checks/replay-partition-wronskian.py`
(standard library, about 1–3 s). Expected output: `174420 exact coefficient signs and zero boundaries`
($`m\le10`$, $`a\le18`$, all $`b<a`$, all $`t`$) and `50959 actual min/max classes matched the component formula`
($`m,a\le5`$).
