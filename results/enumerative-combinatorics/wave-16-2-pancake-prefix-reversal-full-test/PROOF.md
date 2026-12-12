> **ID:** `Wave 16.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Blanco et al., arXiv:2511.16959](https://arxiv.org/abs/2511.16959)
> **Verification Status:** 🟡 Partial or premise-relative Lean 4 verification · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/PANCAKE-PREFIX-REVERSAL-BULK.md`](supporting/PANCAKE-PREFIX-REVERSAL-BULK.md), [`supporting/PANCAKE-PREFIX-REVERSAL-DIAGONAL.md`](supporting/PANCAKE-PREFIX-REVERSAL-DIAGONAL.md)
> **Scope & Prior-Work Credit:** Credits Blanco et al. v3 and Lei–Zhao–Zhu–Wu (arXiv:2610.30892) bounds/boundary regimes. The complete classification, with the odd boundary in the closed form $`(n-m)
mid n`$, is also Theorems 4–5 of Blanco–Golubyatnikov–Konstantinova–Luo–Maslova, [arXiv:2612.09987](https://arxiv.org/abs/2612.09987) (6 Dec 2026), by the same boundary method; this entry is an equivalent positional formulation with a premise-relative Lean replay.
> **Independent overlapping work.** This result was also obtained independently by Blanco, Golubyatnikov, Konstantinova, Luo and Maslova ([arXiv:2612.09987](https://arxiv.org/abs/2612.09987)). The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed. The classification has a Lean replay conditional on the two cited Jones results.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-16-2.md)

---

# A criterion for all triples of prefix reversals

For the published [classification question](https://arxiv.org/abs/2511.16959)
(Blanco et al., abstract and Problems 1–3 of §1: characterize the triples of prefix
reversals generating $`S_n`$) number the positions $`0,\ldots,n-1`$, let $`r_j`$
reverse positions $`0,\ldots,j-1`$ and fix the others, compose right to left, and
let $`2\le k<m<n`$, $`t=m+k-n`$, $`a=n-m`$, $`b=n-k`$.
For $`G=\langle r_n,r_m,r_k\rangle`$ to be $`S_n`$, first require
$`\gcd(a,b)=1`$ and at least one of $`n,m,k\equiv 2,3\pmod4`$.
Under these requirements:
* If $`t\ge0`$, $`G=S_n`$ iff $`n`$ is odd or $`t`$ is odd.
* If $`t<-1`$, or $`t=-1`$ and $`n`$ even, $`G\ne S_n`$.
* If $`t=-1`$ and $`n`$ odd, use the following entirely positional test.
  Number the positions by their order around the explicit cycle $`D`$
  below. For **each** proper divisor $`c`$ of $`n`$ with $`1<c<n`$,
  there must be two positions with the same label modulo $`c`$ which are
  sent by at least one of $`r_k,r_m`$ to different labels modulo $`c`$.
  If all the divisors pass this test then $`G=S_n`$; otherwise no.

The test compares just residue labels of positions, not group orders,
and costs $`O(n\tau(n))`$ integer operations on the boundary, plus divisor
enumeration. This is a full necessary-and-sufficient classification
in arithmetic-plus-positional form; a gcd-only formula on the odd
boundary is not claimed. The first bullet is proved in
PANCAKE-PREFIX-REVERSAL-BULK.md. The second bullet and gcd necessity are
prior [Lei–Zhao–Zhu–Wu](https://arxiv.org/html/2610.30892v1).

**Remark (verification campaign).** On the odd boundary $`t=-1`$ one has
$`a=k+1`$, and the positional test is passed exactly when $`a\nmid n`$: this is the
boundary clause of Theorem 4(1) of Blanco–Golubyatnikov–Konstantinova–Luo–Maslova,
[arXiv:2612.09987](https://arxiv.org/abs/2612.09987) (there $`c=-1`$, $`s=k+1`$:
$`A_n\le H`$ iff $`n`$ odd, $`\gcd(k+1,n+1)=1`$ and $`k+1\nmid n`$; the blocks are the
intervals of length $`a`$). The equivalence was not proved in this writeup; the review
checked it by direct computation of the test for every odd $`n\le401`$ (8022 coprime
boundary triples, no mismatch). So a gcd/divisibility formula on the odd boundary does
exist in the literature.

## Odd boundary

Then $`a+b=n+1`$ are coprime odd integers, $`3\le a<b`$, $`k=a-1`$.
Let $`D=PQP^{-1}Q^{-1}`$, $`P=r_nr_m, Q=r_nr_k`$.
On $`0,\ldots,n-1`$ it agrees with $`x\mapsto x+2a\bmod(n+1)`$
except at $`x=n-2a,n-a`$: their respective values are $`a-1,2a-1`$.
For a direct check, $`P^{-1}(y)=y-a`$ when $`y\ge a`$, and
$`n-1-y`$ otherwise. Applying this after $`Q^{-1}`$ gives
$`b-2-x`$ for $`x\le b-2`$, $`b-1`$ for $`x=b-1`$, and
$`n+b-1-x`$ for $`x\ge b`$. Applying $`P Q`$ to these outputs gives
$`x+2a`$ below $`b-a-1`$; $`a-1`$ at $`b-a-1`$;
$`x+a-b`$ on $`b-a\le x\le b-2`$ and $`x\ge b`$; and $`2a-1`$
at $`x=b-1`$. These are the stated exceptions.

The shift on $`n+1`$ points consists of two parity cycles since
$`\gcd(2a,n+1)=2`$. Remove $`n`$ from its cycle, replacing the edge into
$`n`$ by the edge to its successor $`2a-1`$. Then swap the outputs
$`2a-1`$ and $`a-1`$ at $`n-2a`$ and $`n-a`$; these sit in distinct
cycles, so the swap merges them. This is exactly $`D`$, an $`n`$-cycle.
Reflection $`r_n`$ conjugates $`D`$ to $`D^{-1}`$: on the unmodified
shift edges this follows by reflecting both endpoints, and it
interchanges the two exceptional edges when reversed. Alternatively,
the two special edges $`n-2a\to a-1`$ and $`n-a\to2a-1`$ reverse
to each other under $`x\mapsto n-1-x`$.
Thus in cyclic labels $`r_n`$ is a global reflection.

An invariant partition for the group is in particular invariant under
the $`n`$-cycle; the equivalence class of its zero label is a subgroup
of $`\mathbb Z/n\mathbb Z`$ and all classes are its translates. This
follows by translating the equivalence relation by every cyclic
increment. Conversely the congruence classes modulo $`c\mid n`$
are invariant under $`r_n`$ and are invariant under $`r_m,r_k`$
exactly when the position test fails for $`c`$. Each congruence has
$`n/c`$ positions in each class, so a generator mapping all points of a
class into some single class permutes the classes. Thus passing the
test is exactly primitivity.

## Why primitivity suffices on this boundary

The classification of primitive groups containing an $`n`$-cycle
([Jones, Thm. 1.2(1)](https://arxiv.org/abs/1209.5169)) says that a
primitive $`G`$ not containing $`A_n`$ is of prime-degree affine type,
natural projective semilinear type, or one of the exceptions in
degrees $`11,23`$. The nonidentity permutation $`r_k`$ fixes
$`n-k=b\ge(n+3)/2`$ positions on this boundary, as $`a<b`$.
In affine prime degree a nonidentity map fixes at most one position.

For a nonidentity projective linear transformation on
$`N=(q^d-1)/(q-1)`$ points, fixed points are the projectivizations of
its eigenspaces over $`\mathbb F_q`$. The sum of their vector-space
dimensions is at most $`d`$, and no eigenspace can have dimension $`d`$.
Consequently their projective sizes sum to at most
$`1+(q^{d-1}-1)/(q-1)\le(N+1)/2`$. The sum bound follows by maximizing
the sum of $`1+q+\cdots+q^{e-1}`$ over positive dimensions $`e`$,
moving a unit from a smaller part to a larger one up to $`d-1`$.
For a semilinear transformation with nontrivial field automorphism
$`\sigma`$, either its fixed projective points lie in a hyperplane,
or choose $`d`$ fixed projective points forming a vector-space basis.
In those basis coordinates the map sends $`x_i`$ to
$`\lambda_i\sigma(x_i)`$. In the chart with last nonzero coordinate
$`j`$ normalized to 1, each earlier coordinate has at most
$`q_0=|\mathrm{Fix}(\sigma)|`$ possibilities, including zero:
all nonzero solutions to the fixed-coordinate equation differ by
multiplication by a nonzero fixed-field element. Hence at most
$`1+q_0+\cdots+q_0^{d-1}\le(N+1)/2`$ fixed points, since
$`2q_0^i\le q^i`$ for $`i\ge1`$. This contradicts the support of $`r_k`$.

In degrees 11 and 23,
the eligible $`(n,a)`$ are $`(11,5),(23,5),(23,7),(23,11)`$.
Their groups have order $`n!`$, certified by explicit permutation words in the
[Lean replay](checks/LEAN-REPLAY.md). Thus primitive $`G`$ on this
boundary either contains $`A_n`$ by exclusion or is one of these
four verified $`\,S_n`$'s. An odd generator finishes.

## Prior work and what is new

- **Source.** Blanco, Golubyatnikov, Konstantinova, Maslova, Nikiforov,
  [arXiv:2511.16959](https://arxiv.org/abs/2511.16959) (v3; *DMTCS* 28:1, 2026) classify the
  triples containing one of $`r_2,r_3,r_{n-2},r_{n-1}`$ (their Theorems 1–4) and ask for the
  rest (Problems 1–3, Conjectures 2–5). The $`t=0`$ step uses the 3-cycle of their proof of
  Theorem 2.
- **Lei–Zhao–Zhu–Wu**, [arXiv:2610.30892](https://arxiv.org/abs/2610.30892) (Oct 2026):
  Theorem 3.1 (the region $`t<-1`$ and the even-$`n`$ border $`t=-1`$), Lemma 3.2 (gcd
  necessity) and Lemma 3.3 (the commutator $`PQP^{-1}Q^{-1}`$, the block arguments and the
  $`(h,h+2)`$-cycle product for $`t\ge3`$) supply most of the bulk proof in
  PANCAKE-PREFIX-REVERSAL-BULK.md; their Theorem 3.5 also treats $`t=1,2`$ under a
  shift hypothesis.
- **Blanco–Golubyatnikov–Konstantinova–Luo–Maslova**,
  [arXiv:2612.09987](https://arxiv.org/abs/2612.09987) (6 Dec 2026, "preliminary version"):
  Theorem 3 (a primitive group generated by three prefix reversals contains $`A_n`$),
  Theorems 4–5 (complete arithmetic characterization, including the odd boundary
  $`m+k=n-1`$ in the closed form $`(n-m)\nmid n`$) and Corollary 2 (one side of their
  earlier Conjecture 5). Their Proposition 6 uses the same boundary method as above: an
  $`n`$-cycle in the group, the involution $`r_k`$ fixing more than $`(n+1)/2`$ points, and
  Jones's classification with an involution fixed-point bound (their Lemma 6 and
  Corollary 1). The classification proved here is therefore known; its full statement is
  equivalent to theirs (see the Remark above).
- **Jones**, [*Primitive permutation groups containing a cycle*](https://arxiv.org/abs/1209.5169),
  Bull. Aust. Math. Soc. 89 (2014) 159–165: Theorem 1.2(1) and Corollary 1.3 are used as
  black boxes (also in the Lean replay).

**What this writeup adds.** An independent derivation of the classification in an
equivalent positional form, whose relation in time to arXiv:2612.09987 is not recorded in
this repository, and a Lean replay of the whole classification relative to the two Jones
statements (`formalization/KiwiLean/Wave16_2.lean`). It does not add mathematics beyond
arXiv:2610.30892 and arXiv:2612.09987. A credit to "Kolin Huang's Conj. 5 proof" in the
earlier header could not be resolved to any source and was removed.

## Optional shortcut on the odd boundary

The positional test can use only $`r_k`$, with an explicit label origin.
Write $`n=2L-1,\ a=2h+1`$, and start the cycle at $`a-1`$.
Even positions $`2j`$ have labels $`e=\langle(j-h)a^{-1}\rangle_L`$,
where brackets denote the least residue modulo $`L`$. Odd positions
$`2j+1`$ have labels $`L+\langle(j-2h)a^{-1}\rangle_L`$.
This follows by reading the two parity cycles in the construction of
$`D`$; the odd residue representative $`L-1`$ is the removed point.
The support of $`r_k`$ is

```math
B=\{\pm\langle(j-h)a^{-1}\rangle_L \bmod n : 0\le j<h\}.
```

It acts there as $`x\mapsto -x\bmod n`$ and fixes the complement:
the even position $`2j`$ pairs with the odd position $`2(h-1-j)+1`$,
whose odd label is $`n-e`$. Likewise $`r_m`$ acts on its support as
$`x\mapsto -1-x\bmod n`$, by pairing even $`2j`$ with
odd $`2(L-h-2-j)+1`$, whose label is $`n-1-e`$.
The fixed positions of $`r_m`$ are the images under $`r_n`$ of
the support of $`r_k`$ and its next endpoint, with label 0.
Since $`r_n`$ in these labels is $`x\mapsto L-1-x\bmod n`$, it maps
the center $`0\bmod c`$ of the first reflection to the center of the
second for every $`c\mid n`$: $`2(L-1)\equiv-1\bmod c`$.
Hence both partial reflections preserve congruence modulo a proper
divisor $`c>1`$ exactly when $`B`$ is constant on every nonzero
residue class modulo $`c`$. On the zero class both active and inactive
points map within that class, so no restriction is needed there.
Thus the boundary test is explicitly a support-count test: for each
proper divisor, some nonzero residue must contain both a member and a
nonmember of $`B`$. Since the other classes all have $`n/c`$ labels,
this can be checked in $`O(a+c)`$ per divisor using the formula for $`B`$.

## Reproducibility

- **Role.** The proof's only computation is the order of the four exceptional groups
  $`(n,a)=(11,5),(23,5),(23,7),(23,11)`$, certified in the Lean replay by explicit
  permutation words ([checks/LEAN-REPLAY.md](checks/LEAN-REPLAY.md); THEOREM-CRITICAL, inside
  Lean). The Python script is SANITY-ONLY.
- **Python check.** From the repository root, with `sympy` installed:
  `python3 results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/checks/replay_pancake_overlap.py`
  (no arguments, about 50 s on one core). Expected output:
  `787 overlap triples; 390 interior triples; 351 generate the symmetric group`,
  `361 diagonal instances independently confirmed by group order`,
  `10052 orbit counts independently confirmed by direct position traversal`.
  It compares predicted generation with the sympy group order for the overlap triples with
  $`n\le26`$ and the diagonal $`t=1`$ family with $`n\le42`$, and orbit counts for $`n\le50`$;
  it does not exercise the odd-boundary positional test.
