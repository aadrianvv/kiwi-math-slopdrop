> **ID:** `Wave 59.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [MathOverflow 468413](https://mathoverflow.net/q/468413)
> **Verification Status:** ✅ `wave59_2_ranked_closure` proves the complete ranked statement in Lean 4: exact coefficient evaluation, uniqueness, integrality at every index, and log-concavity without internal zeros for all positive `t,d`. [Full scope and strict three-module replay](../../../formalization/WAVE59-2-NESTED-BINOMIAL-SCOPE.md), with 24 allowed-axiom reports.
> **Scope & Prior-Work Credit:** Credits MO 468413 thread for cover counts; prior Lean proof in open-math-agents refutes shifted claims, not the main unshifted log-concavity proved here.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; see checked scope above.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-59-2.md)

---

# The binomial-basis coefficients of nested binomials are log-concave

For $`t,d\ge1`$ write $`\binom{\binom nt}{d}=\sum_k A_{t,d,k}\binom nk`$. Then for fixed $`t,d`$ the sequence $`k\mapsto A_{t,d,k}`$ is log-concave without internal zeros. This answers the main conjecture in [MathOverflow 468413](https://mathoverflow.net/questions/468413/a-weight-formula-for-subgraphs-of-k-n-and-log-concavity-of-nested-binomial-coe): the coefficients count labeled simple $`t`$-uniform $`d`$-edge hypergraphs with no isolated vertices. The formula by binomial inversion and this interpretation were already known.

**Source question.** MO 468413 (posted 2024-04-05, unanswered) defines $`A_{t,d,k}`$ by $`\binom{\binom nt}{d}=\sum_{k=1}^{td}A_{t,d,k}\binom nk`$ for positive integers $`t,d`$ and asks: "It appears that the integral nested coefficients $`A_{t,d,k}`$ are unimodal and in fact log-concave. … Is this always true?" That is exactly the theorem above (for $`t=1`$ the sequence is the single 1 at $`k=d`$). The same post also asks about real-rootedness of $`f_{t,d}`$ for even $`t`$, palindromicity and log-concavity of the shifted $`h_{t,d}`$, and higher nesting levels; those clauses are **not** addressed here (see Wave 57.5 and the scope audit below). The covering interpretation ($`A_{t,d,k}`$ = number of sets of $`d`$ distinct $`t`$-subsets of $`[k]`$ whose union is $`[k]`$) is stated in the question's comments (comment by the user Nate) and in the asker's weight formula.

Fix $`t`$ and put $`a_k=A_{t,d,k}`$. Add one distinguished new edge to a hypergraph on $`k`$ labeled vertices; deleting it leaves $`s`$ isolated vertices for $`0\le s\le t`$. If $`s>0`$, there are $`\binom{k}{s}\binom{k-s}{t-s}=\binom{k}{t}\binom{t}{s}`$ choices of the isolated set and the old vertices of the edge, with the old hypergraph counted by $`a_{k-s}`$. If $`s=0`$, there are $`\binom{k}{t}-d`$ unused edges, attached to any hypergraph counted by $`a_k`$. Thus

```math
(d+1) A_{t,d+1,k}=\binom{k}{t}\left(\beta_k a_k+\sum_{s=1}^t \binom{t}{s}a_{k-s}\right),
\qquad \beta_k=1-\frac d{\binom{k}{t}}.
```

Use zero values below $`t`$. On and above the left end of the support of $`a`$, $`\beta`$ is nonnegative, at most 1, nondecreasing and concave: $`\binom{k}{t}`$ is positive, increasing and log-concave there, hence its reciprocal is decreasing and log-convex and therefore ordinarily convex.

The following elementary comparison handles the variable coefficient. Suppose $`a`$ is nonnegative and log-concave with interval support. Fix $`k`$ and let $`C_i`$ be the convolution of $`a`$ by the **constant** kernel $`(\beta_k,\binom{t}{1},\dots,\binom{t}{t})`$. Whenever $`\beta_k\in[0,1]`$ that kernel is log-concave with interval support (replacing its initial 1 by a smaller nonnegative number preserves the first inequality). Thus $`C_k^2\ge C_{k-1}C_{k+1}`$ by the standard convolution property. For the actual sequence $`B_i=\beta_i a_i+\sum_{s\ge1}\binom ts a_{i-s}`$, write

```math
B_{k-1}=C_{k-1}-\Delta_- a_{k-1},\quad
B_k=C_k,\quad B_{k+1}=C_{k+1}+\Delta_+ a_{k+1},
```

where $`0\le\Delta_+\le\Delta_-`$ by monotonicity and concavity. We also have $`C_{k-1}a_{k+1}\le C_{k+1}a_{k-1}`$: sum over $`s`$ the inequalities $`a_{k-1-s}a_{k+1}\le a_{k+1-s}a_{k-1}`$, which follow from decreasing successive ratios, with zero boundary values covered by interval support. Multiplying the expressions for $`B_{k-1},B_{k+1}`$ and using these two inequalities gives $`B_{k-1}B_{k+1}\le C_{k-1}C_{k+1}\le B_k^2`$. If $`k-1`$ lies below the left end of the support of $`a`$, then $`B_{k-1}=0`$ and no comparison is needed. This covers all indices including those above the right end, because $`\beta`$ remains concave on the full upper ray. For completeness, the constant convolution property follows by making the sequence the first column of its lower-triangular Toeplitz matrix: log-concavity with interval support gives nonnegative two-by-two minors by decreasing successive ratios, and multiplying the Toeplitz matrices represents convolution and preserves these minors by Cauchy–Binet.

The support of $`\sum_{s=1}^t \binom ts a_{k-s}`$ is the interval from one above the old left endpoint to $`t`$ above the old right endpoint. Adding the $`\beta_k a_k`$ term can at most extend this interval by one step to the left: it cannot introduce a gap. Multiplication by the nonnegative log-concave sequence $`\binom{k}{t}`$ preserves log-concavity and this support. Start at $`d=1`$, where the only nonzero term is $`A_{t,1,t}=1`$, and induct. The proof in fact gives log-concavity of the normalized sequence $`A_{t,d,k}/\binom{k}{t}`$ on $`k\ge t`$. On the interior of a nontrivial support the unnormalized sequence is strictly log-concave because the binomial factor is strict there. Its upper support endpoint is $`td`$; the lower endpoint is the first $`k`$ for which $`\binom{k}{t}\ge d`$, since the recurrence moves it up one precisely when all edges at the previous endpoint were already taken.

## Scope audit
This closes the **unshifted** log-concavity question left open by [Wave 57.5](../wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md). That earlier result treated the separate shifted palindromicity, shifted log-concavity, and even-t real-rootedness claims. Those results are not copied or counted here. No earlier indexed proof of the unshifted two-level statement was found. The arbitrary multilevel extension is not claimed. A second check via exact forward differences tested 104,400 log-concavity inequalities for 2≤t,d≤25, independent of the recurrence. That check is not bundled with this entry; it is `SANITY-ONLY` and superseded by the Lean proof, which covers the coefficient identification (`nested_binomial_coefficients`, with uniqueness via `chooseEval_injective`), log-concavity without internal zeros for all $`t,d\ge1`$, the support, the normalized inequality and the strict interior inequalities (see [`formalization/SCOPES.md`](../../../formalization/SCOPES.md)).

## Prior work and what is new

The coefficients, their covering interpretation and the conjecture are from MO 468413 and its comments. The tools are standard: Cauchy–Binet/total positivity of Toeplitz matrices for convolutions of log-concave sequences with interval support (e.g. Brenti, *Unimodal, log-concave and Pólya frequency sequences in combinatorics*, Mem. AMS 413 (1989); Stanley, *Log-concave and unimodal sequences…*, Ann. New York Acad. Sci. 576 (1989)). What is new here is the add-an-edge recurrence with the variable leading weight $`\beta_k`$ and the comparison lemma that lets the constant-kernel convolution property absorb it; the verification campaign (2026-12) found no earlier proof of the unshifted conjecture.

Zenodo record (added in the verification campaign, 11 December 2026): the same theorem is stated in Z. He, *Strict log-concavity of the support coefficients of a nested binomial*, Zenodo [10.5281/zenodo.25040500](https://doi.org/10.5281/zenodo.25040500) (record created 10 December 2026, after this collection's public release): for all $`t,d\ge1`$ the coefficients $`A_{t,d,k}`$ have interval support and are strictly log-concave at interior points, and $`A_{t,d,k}/\binom kt`$ is log-concave on $`k\ge t`$. The proof is the same: the marked-edge recurrence with the moving zero-shift weight $`1-d/\binom kt`$, comparison with the constant-kernel convolution (Toeplitz minors and Cauchy–Binet), and convexity of $`1/\binom kt`$. No part of this entry's theorem is missing from the record.
