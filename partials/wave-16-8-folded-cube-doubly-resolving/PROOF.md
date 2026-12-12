> **ID:** `Wave 16.8` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2021
> **Target / Source:** [Lü–Ye (2021/22), Conj. 7](https://arxiv.org/abs/2012.00396)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_folded_cube_resolving.py`](checks/replay_folded_cube_resolving.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Lü–Ye Thm. 4.7 linear upper bound (Thm. 4.4 is ordinary metric dimension); Conj. 7.1 and Q7.2 remain open.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-16-8.md)

---

# Sublinear doubly resolving sets for folded hypercubes

**Source and scope.** Lü–Ye (2021 online, 2022 journal),
[Conjecture 7.1 and Question 7.2](https://arxiv.org/html/2012.00396v2#S7).
They ask whether the doubly resolving number $`\Psi(F_n)`$ is at most
$`\beta(F_n)+1`$, and ask about ratios between consecutive even and odd
dimensions. The published upper bounds for $`\Psi(F_n)`$ are linear
(Theorem 4.7). We prove the correct sublinear order for both parities,
with upper constant 4 and lower constant 2. Neither the additive-gap
conjecture nor the limit question is settled.

**Theorem.** For the quotient of the n-cube by antipodal identification,

```math
(2-o(1))\frac{n}{\log_2 n}
\le \Psi(F_n)
\le (4+o(1))\frac{n}{\log_2 n}.
```

Moreover the same upper bound follows from O(n/log n) independent
random coordinate landmarks plus o(n/log n) block-structured landmarks.

Use sign vectors modulo simultaneous negation. A landmark a has
distance $`d([x],[a])=(n-|\langle a,x\rangle|)/2`$.
A doubly resolving set is one for which distinct vertices never have
constant distance difference over all landmarks. Orient y so that
$`1\le s=|\{i:x_i\ne y_i\}|\le n/2`$, and put $`S=\{i:x_i\ne y_i\}`$.
For a landmark set $`A=\sum_{i\in S}a_ix_i`$ and
$`B=\sum_{i\notin S}a_ix_i`$. Then

```math
\frac{|B+A|-|B-A|}{2}
= \mathrm{sgn}(AB)\min\{|A|,|B|\}.
```

In particular a constant difference c requires, at each landmark,
$`|A|=|c|`$ or $`|B|=|c|`$.

## 1. Sparse distances: a small universal block family

Let $`s_0=\lfloor\log_2 n\rfloor`$. Partition the coordinates into
$`b=\Theta(n^{3/4})`$ nonempty blocks of size at most $`k=O(n^{1/4})`$,
all odd except possibly one. For example take consecutive blocks of
the largest odd integer at most $`n^{1/4}`$, and a last remainder if needed.

Choose $`R=O((\log n)^2)`$ seed sign vectors h. They can be chosen so that
for every nonempty support $`S`$ of size at most $`s_0`$ and every sign
assignment $`x|_S`$, some seed has a nonzero signed support sum in at
least one block. Indeed, for a random seed, one nonempty block's signed
sum vanishes with probability at most one half (condition on all but
one of its support signs); there are $`\exp(O((\log n)^2))`$ support
and sign pairs. A union bound proves the assertion.

For a fixed seed/oriented pair, let $`A_i,B_i`$ be its sums on
$`S`$ and $`S^c`$ in block i after multiplying by h.
A block landmark is a product of h with a block-constant
vector of signs $`z`$. Thus the sums tested are
$`A=\sum_i z_i A_i,\ B=\sum_i z_i B_i`$.
Call a block affected if it meets $`S`$. There are at most $`s_0`$.
For a seed with $`A_i\ne0`$ somewhere, independent fair affected
signs give $`A\ne0`$ with probability at least one half. Whatever
those signs were, the affected contribution to B has magnitude
at most $`s_0 k`$. On each untouched odd block, $`B_i`$ is odd and
therefore nonzero. The untouched sum U has
variance $`V=\sum B_i^2\ge b-s_0-1`$ and fourth moment at most
$`3V^2`$. Paley–Zygmund applied to $`U^2`$ gives
$`\Pr(|U|\ge \sqrt{V/2})\ge1/12`$. By symmetry each of the two signs
occurs with probability at least $`1/24`$ at this magnitude.
For large n, $`\sqrt{V/2}>s_0k+s_0`$. Consequently, conditional on
the affected signs and $`A\ne0`$, B has either sign with magnitude
greater than $`|A|`$ with probability at least $`1/24`$ each.
The displayed signed distance difference is then positive and
negative respectively (in order depending on the sign of A).

The number of possible aggregate profiles, including the affected
set, is at most $`2^b(2k+1)^{2b}`$. A family of $`O(b\log(k+1))`$
independent random block sign vectors therefore has both witnesses
for every qualifying profile, by a union bound (each witness per
row has probability at least $`1/48`$). Use this same family for
all seeds. Its product with the seeds has size
$`O(n^{3/4}(\log n)^3)=o(n/\log n)`$. Hence no pair with
$`s\le s_0`$ survives with a constant difference.

## 2. Intermediate distances: condition on the support

Take $`m=\lceil(4+\epsilon)n/\log_2 n\rceil`$ independent uniformly
random coordinate landmarks for any fixed $`\epsilon>0`$. Write
$`s_1=\lfloor n/(\log n)^3\rfloor`$ and
$`\eta=(\log n)^{-1/8}`$. The worst point probability of a sum of
s independent fair signs is $`O(s^{-1/2})`$ by the central binomial
coefficient bound, so the worst absolute-value point probability
has the same bound. Fix $`S,x|_S,c`$ with $`s_0<s\le s_1`$.
The probability more than $`\eta m`$ rows have $`|A|=|c|`$ is at
most

```math
\left(\frac{e C}{\eta\sqrt{s_0}}\right)^{\lceil \eta m\rceil}.
```

There are only
$`\exp(O(n\log\log n/(\log n)^3))`$ possible support/sign/shift
choices, including $`|c|\le n`$. Thus with probability tending
to one, every such choice has at least $`(1-\eta)m`$ rows for
which $`|A|\ne |c|`$. This concentration assertion is used via a
union bound, not by conditioning all remaining coordinates on the
simultaneous event. For each fixed support, signs and shift,
condition only on the random columns of its own support.
On its good rows, $`|B|=|c|`$ is required and has independent row
probability at most $`C/\sqrt{n-s}`$. Thus the probability over
all random landmarks of a collision on a fixed pair/shift *and*
enough good rows for that support is at most
$`(C/\sqrt{n-s})^{(1-\eta)m}`$.
The number of pairs/shifts in this distance range is bounded by
$`2^n\exp(o(n))`$. Since the exponent from the last probability is
$`-(2+\epsilon/2-o(1))n`$ in base two, the union probability tends
to zero.

## 3. Large distances and lower bound

For $`s>s_1`$, both sums are on at least $`s_1`$ coordinates.
On a fixed pair and shift the per-row probability of a constant
difference is at most $`2C/\sqrt{s_1}=n^{-1/2+o(1)}`$.
There are at most $`4^n(2n+1)`$ pair/shift choices, so $`m`$ rows
rule out every such event with probability tending to one.
The three regimes combine. Collapse duplicate landmarks if any;
if the difference was nonconstant on a list it remains so on
its set. Since $`\epsilon>0`$ was arbitrary, this proves the upper
bound.

For the lower bound, a doubly resolving set is an ordinary resolving
set. Uniform input has $`n-1`$ bits of entropy. Each individual
distance on the quotient is the minimum of a $`\mathrm{Bin}(n,1/2)`$
variable and its reflection, so its entropy is at most
$`\tfrac12\log_2 n+O(1)`$. For completeness the standard variance
bound for entropy follows by adding independent uniform noise on
$`[-1/2,1/2]`$ to the binomial and using the continuous Gaussian's
maximum differential entropy at a fixed variance. Subadditivity
of entropy gives the lower bound, also consistent with Lü–Ye
Theorem 4.4. No asymptotic equality, limit of ratios, or priority
certificate is claimed.

## Prior work and what is new

- **Source.** Y. Lü, Q. Ye, *A bridge between the minimal doubly resolving set problem in (folded) hypercubes and the coin weighing problem*, Discrete Appl. Math. 309 (2022) 147–159, doi:10.1016/j.dam.2021.11.016 (arXiv:2012.00396). Conjecture 7.1 ($`\beta(F_n)\le\Psi(F_n)\le\beta(F_n)+1`$) and Question 7.2 (limits of $`\beta,\Psi,\varphi`$ ratios between $`F_{2n}`$ and $`F_{2n-1}`$) are in §7. Their Theorem 2.3 gives $`\Psi\le\beta+\varphi`$, Lemmas 4.5–4.6 give linear bounds on $`\varphi(F_n)`$, and Theorem 4.7 the resulting linear bounds $`\Psi(F_n)\le n/2+o(n)`$ ($`n`$ odd), $`n+o(n)`$ ($`n`$ even).
- **The lower bound is known.** $`\Psi\ge\beta`$ and Lü–Ye Lemma 4.1 with Theorem 4.4 ($`\beta(F_n)\ge\beta(Q_n)=(2+o(1))n/\log_2n`$, from the coin-weighing results of Erdős–Rényi, Lindström and Cantor–Mills) already give $`\Psi(F_n)\ge(2-o(1))n/\log_2 n`$; the entropy proof above is the standard Erdős–Rényi counting argument.
- **What this writeup adds.** The upper bound $`\Psi(F_n)\le(4+o(1))n/\log_2n`$ for both parities, so $`\Psi(F_n)=\Theta(n/\log n)`$, improving Lü–Ye Theorem 4.7 from linear to the correct order. Neither Conjecture 7.1 nor Question 7.2 is settled.

The original section follows.

### Prior art and checks (original text)

Lü–Ye's ordinary metric-dimension lower bound and their sharp
odd-dimensional ordinary metric result are not ours. Their
ordinary Hamming hypercube doubly resolving theorem likewise
does not transfer directly to the antipodal quotient. Searches
by the conjecture, authors, graph name and asymptotic bounds
located the source and summaries of it, but no sublinear bound
for the folded doubly resolving number. Priority is provisional.
The separate replay verifies 43,500 distance identities, 290
exact sign-sum tables and 54 exact block-profile witness
probabilities; the asymptotic theorem uses the proof above.

## Reproducibility

Role: **SANITY-ONLY** — the asymptotic theorem uses no computation. `checks/replay_folded_cube_resolving.py` (standard library only) checks the signed-difference identity $`\tfrac12(|B+A|-|B-A|)=\mathrm{sgn}(AB)\min(|A|,|B|)`$ against folded distances on 43,500 random triples ($`2\le n\le30`$), the point-probability bound $`\max_c\Pr(|A|=c)\le2/\sqrt s`$ and the alternative $`|A|=|c|`$ or $`|B|=|c|`$ exactly for $`s\le20`$, and the $`1/48`$ witness probability exactly on 54 sample block profiles.

```
python3 checks/replay_folded_cube_resolving.py
# expected: 43500 folded distance identities; 290 exact sign-sum tables; 54 exact block-profile witness probabilities   (about 3 s)
```
