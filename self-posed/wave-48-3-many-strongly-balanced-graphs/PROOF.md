> **ID:** `Wave 48.3` · **Category:** Self-Posed Follow-Up
> **Field:** Graphs, algorithms and games · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/428224)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-48-3.md)

---

# Many strongly balanced graphs of logarithmic girth at every fixed sparse density

**Exact follow-up to [35T41's MathOverflow question 428224 (2022)](https://mathoverflow.net/questions/428224/lower-bound-on-the-number-of-balanced-graphs).** Fix $`1<a\le A<\infty`$. Some $`\gamma=\gamma(a,A)>0`$ works as follows. Uniformly over integers $`an\le m\le An`$, the number of labelled simple Hamiltonian graphs of girth at least $`\lfloor\gamma\log n\rfloor`$ with $`n`$ vertices and $`m`$ edges which are *strictly strongly balanced* is between

```math
\exp(-O_{a,A}(n))\,n^m
\quad\text{and}\quad
\exp(O_{a,A}(n))\,n^m.
```

Here strict strong balance means $`e(G[S])/(|S|-1)<m/(n-1)`$ for every proper $`S`$ of size at least two. This implies ordinary strict balance: for $`k<n`$, $`(k-1)/(n-1)<k/n`$, and a spanning proper subgraph has fewer edges. In particular, the logarithmic count is $`m\log n+O(n)`$ even at fractional density. This growth rate for ordinary (strict) balance was already established at even orders with asymmetry by Hershko–Zhukovskii. Our contribution is both parities with the stronger balance condition and logarithmic girth simultaneously.

## 1. Cyclic discrepancy and the deterministic large-set bound

Fix a labelled Hamilton cycle $`C`$, choosing one deterministic cyclic ordering of it. Put $`L=2(m-n)`$ and give cyclic vertex $`i`$ exactly $`d_i=\lfloor Li/n\rfloor-\lfloor L(i-1)/n\rfloor`$ labelled stubs. The degrees are bounded by a constant $`D=D_A`$ and their sum is $`L`$. Match the stubs uniformly and project to a multigraph $`R`$; use the multigraph union $`G=C+R`$ temporarily. For a proper nonempty set $`S`$ of size $`k`$, let $`c`$ be the number of intervals in $`C[S]`$. Extending the floor differences periodically shows that each interval has stub discrepancy strictly less than one in absolute value. Therefore $`S`$ has at most $`Lk/n+c`$ stubs, and

```math
e(G[S])=k-c+e(R[S])\le mk/n-c/2 .
```

Every such graph is ordinarily strictly balanced before restricting to simple ones. Further, since $`mk/n-m(k-1)/(n-1)=(m/n)(n-k)/(n-1)`$, strict strong balance holds if $`c>2A`$ or if $`n-k\le(n-1)/(4A)`$. Thus only $`O_A(1)`$ cyclic intervals need ever be considered. There are $`O_A(n^{2C_0})`$ such sets, with $`C_0=\lceil 2A\rceil`$, by their cyclic cut edges.

## 2. Random pairings exclude all other medium or large witnesses

Let $`\delta=a-1>0`$. A violating $`k`$-set requires

```math
e(R[S])\ge m(k-1)/(n-1)-k+c
\ \ge (m/n-1)k-A+c.
```

First take $`K<k\le\varepsilon n`$, with $`K`$ a large fixed integer and $`\varepsilon>0`$ small depending on $`a,A`$. Violation needs at least $`t=\lceil\delta k/2\rceil`$ internal matched pairs when $`K>2A/\delta`$. If its stub count is $`s\le Dk`$, there are at most $`s^{2t}/(2^t t!)`$ sets of $`t`$ disjoint pairs, and a specified set occurs with probability $`\prod_{j=1}^t(L-2j+1)^{-1}`$. If $`t>s/2`$ the event is impossible; otherwise the probability of a specified set is at most $`(\delta n)^{-t}`$ by taking $`\varepsilon`$ small. The violation probability is at most $`(C_1 k/n)^t`$ with $`C_1=C_1(a,A)`$. Take $`\varepsilon<1/(4C_1)`$. Uniformly for $`k\le\sqrt n`$ this is at most $`n^{-\delta k/5}`$ for large $`n`$; for larger $`k`$ it is at most $`2^{-\delta\sqrt n/2}`$. Multiplying by the preceding count of cyclic interval sets gives $`o(1)`$ by choosing $`K>5(2C_0+2)/\delta`$. This tail will be proved also after conditioning in Section 3.

For $`\varepsilon n\le k\le n-(n-1)/(4A)`$, the expected internal-pair count is $`s(s-1)/(2(L-1))`$, at most $`(m-n)(k/n)^2+O_A(1)`$ since $`s\le Lk/n+C_0`$. The difference from the required count is at least $`(m/n-1)k(1-k/n)-O_A(1)=\Omega_{a,A,\varepsilon}(n)`$. Expose the matching as consecutive pairs in a uniform stub permutation. A transposition affects the internal-pair count by at most two, and coupling remaining suffixes by a transposition bounds each exposure martingale increment by two. With $`L=O(n)`$, Azuma–Hoeffding gives an $`\exp(-\Omega(n))`$ tail. The polynomial union bound preserves the exponential decay.

## 3. Condition on logarithmic girth

Put $`h=\lfloor\gamma\log n\rfloor`$, choosing the constant $`\gamma>0`$ below. Let $`\mathcal E`$ be the event that $`C+R`$ has no multigraph cycles of length at most $`h`$ (loops and parallel-edge pairs count at lengths one and two). For large $`n`$, $`h\ge K`$; on $`\mathcal E`$ every subset of size at most $`K`$ induces a forest and hence is strictly strongly balanced, since $`m/(n-1)>1`$.

Apply [Lu–Székely, Theorem 3 and the lopsided local lemma](https://arxiv.org/abs/0905.3983) to canonical events specifying the residual stub edges of short cycles. There is no deterministic short cycle for $`n>h`$. For a cycle with $`t`$ residual edges, $`1\le t\le h`$, deleting those edges leaves $`t`$ segments on the fixed Hamilton cycle, including singleton segments. Choose an order of the segments by traversing the cycle from a distinguished residual edge. A choice of the lengths, directions, start positions and stub labels determines the event. The lengths and directions have at most exponentially many choices in $`h`$ (encode a cycle of length $`\ell\le h`$ by a cyclic sequence of fixed/residual indicators and directions). Stubs contribute at most $`D^{2h}`$, and the free labels contribute $`n^t`$. If a specified stub must occur, start the traversal at that stub, leaving at most $`t-1`$ free positions. This gives bounds $`B_0^h n^t`$ total and $`B_0^h n^{t-1}`$ through any given stub for a constant $`B_0`$. Loops and doubled edges satisfy the same counts, including a parallel pair consisting of one fixed and one residual edge.

Each event with $`t`$ pairs has probability at most $`(\delta n)^{-t}`$ for large $`n`$, as $`t=O(\log n)`$. After increasing a constant $`B>1`$ depending only on $`a,A`$, the sum of all bad-event probabilities is at most $`B^h`$, and the sum through a specified stub at most $`B^h/n`$. Take $`\gamma\log B<1/4`$. Any bad event conflicts only with events using one of its at most $`2h`$ stubs, so the sum of conflicting probabilities is $`o(1)`$. The local-lemma parameters $`x_i=2\Pr(A_i)`$ therefore satisfy $`\Pr(A_i)\le x_i\prod_{j\sim i}(1-x_j)`$, with $`\Pr(\mathcal E)\ge\prod_i(1-x_i)\ge\exp(-4B^h)`$.

The large-set violations of Section 2 have exponentially small probability before conditioning, so they still have total probability $`o(1)`$ after conditioning on $`\mathcal E`$. For the polynomial small-set tail we instead use the conditional local-lemma bound. A specified partial matching event $`Q`$ of size $`t`$ satisfies

```math
\Pr(Q\mid\mathcal E)
\le \Pr(Q)\prod_{i\,\mathrm{conflicts}\, Q}(1-x_i)^{-1}
\le \Pr(Q)\exp(8tB^h/n).
```

Indeed, first condition on avoiding the nonconflicting events and use their negative-dependency property for $`Q`$. The denominator for additionally avoiding the conflicting events is bounded below by the product of their $`1-x_i`$, by the standard conditional form of the lopsided local lemma. If $`Q`$ itself is forbidden the inequality is trivial. Applying the inequality to each candidate internal partial matching in the first tail estimate changes $`(Ck/n)^t`$ by at most $`2^t`$ for large $`n`$; decrease $`\varepsilon`$ to retain the same summation. The total small-set failure probability conditioned on $`\mathcal E`$ is therefore still $`o(1)`$.

We conclude that an $`\exp(-O(n^{1/4}))`$ fraction or more of the pairings is simple, has girth greater than $`h`$, and obeys every strict strong balance constraint.

## 4. Count unmarked labelled graphs

Each $`C`$ has at least $`\exp(-O(n^{1/4}))(L-1)!!`$ good pairings. A simple residual graph corresponds to $`\prod_i d_i!\le(D!)^n`$ pairings. There are $`(n-1)!/2`$ possible Hamilton cycles, and a resulting graph has maximum degree at most $`D+2`$, hence at most $`(D+2)^n`$ counted cycles by counting traversals starting at a fixed vertex. Using $`\log((L-1)!!)=(m-n)\log n+O(n)`$ gives the lower bound. The upper bound follows from $`\binom{\binom n2}{m}\le(e\binom n2/m)^m`$.

## Prior scope

The [Ruciński–Vince 1986 construction](https://people.clas.ufl.edu/avince/files/StronglyBalanced.pdf) proves existence and already uses cyclic equidistribution by floor differences. The MathOverflow answer by McKay invokes regular-graph counts, and the comments note this does not address fractional density in general.

**Closest prior:** [Hershko–Zhukovskii, Theorem 2.1 (2026)](https://doi.org/10.1017/jsl.2026.10271) proves the same growth rate with ordinary strict balance and asymmetry for every even order and all bounded densities with $`m\ge n+2`$. Their related model uses a Hamiltonian cycle, equidistribution, and random additional edges. Remark 2.3 explicitly leaves odd orders unstated for their asymmetric theorem; their work reaches closer to density one than this proof. The claim here has different guarantees: both parities, strict strong balance (denominator $`|S|-1`$), bounded maximum degree, and logarithmic girth simultaneously, with no asymmetry claim. Lu–Székely supply the general matching lemma and prior large-girth models, not the simultaneous strict strong balance statement. The MathOverflow question's main growth rate is not scored as new. No matching stronger theorem was located in this pass.

## Prior work and what is new (verification campaign)

The question is MathOverflow [428224](https://mathoverflow.net/q/428224) (35T41, 2022): is the number of labelled balanced graphs with $`n`$ vertices and $`\lceil\alpha n\rceil`$ edges at least $`n^{(1+o(1))\alpha n}`$? McKay's answer covers integer average degree via regular graphs; the asker's comment notes that fractional average degree is not covered. For even $`n`$ and $`n+2\le m\le cn`$ the growth rate $`\exp(-O(n))n^m`$ for strictly balanced (and asymmetric) graphs is Theorem 2.1 of M. Hershko and M. Zhukovskii, *First order distinguishability of sparse random graphs*, [arXiv:2405.09146](https://arxiv.org/abs/2405.09146) (May 2024; J. Symb. Log., 2026, doi:10.1017/jsl.2026.10271), whose Remark 2.3 leaves odd $`n`$ unstated (checked in arXiv v1; the journal version was not accessible). Their random model (Hamilton cycle, equidistributed balancing vertices after Ruciński–Vince, random extra edges) is the same idea as §1 here. The negative-dependency local lemma for random matchings of $`K_N`$ is L. Lu and L. A. Székely, *A new asymptotic enumeration technique: the Lovász Local Lemma*, [arXiv:0905.3983](https://arxiv.org/abs/0905.3983), Theorem 3 (conflict graph of canonical matching events) with Lemma 1; the conditional bound in §3 is the standard induction step of the local lemma. Existence of strongly balanced graphs of every density with the floor-difference equidistribution is A. Ruciński and A. Vince, *Strongly balanced graphs and random graphs*, J. Graph Theory 10 (1986) 251–264. What this writeup adds: the lower bound $`\exp(-O(n))n^m`$ for both parities, for the stronger strict strong balance, together with Hamiltonicity, bounded maximum degree and girth $`\Omega(\log n)`$, for densities $`m/n\in[a,A]`$ with $`a>1`$ fixed (Hershko–Zhukovskii also reach $`m=n+2`$). A search in December 2026 (arXiv, MathOverflow, citing works, Zenodo) found no other work counting strongly balanced graphs.

**Reproducibility.** The proof is purely probabilistic and uses no computation; none is bundled.
