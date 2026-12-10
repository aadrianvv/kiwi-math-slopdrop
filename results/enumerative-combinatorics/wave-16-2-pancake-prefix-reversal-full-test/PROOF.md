> **ID:** `Wave 16.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Blanco et al., arXiv:2511.16959](https://arxiv.org/abs/2511.16959)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/replay_pancake_overlap.py`](checks/replay_pancake_overlap.py)) · [Lean 4 theorem and external Jones inputs](checks/LEAN-REPLAY.md)
> **Supporting Proofs:** [`supporting/PANCAKE-PREFIX-REVERSAL-BULK.md`](supporting/PANCAKE-PREFIX-REVERSAL-BULK.md), [`supporting/PANCAKE-PREFIX-REVERSAL-DIAGONAL.md`](supporting/PANCAKE-PREFIX-REVERSAL-DIAGONAL.md)
> **Scope & Prior-Work Credit:** Credits Blanco et al. v3, Lei–Zhao–Zhu–Wu (arXiv:2610.30892) bounds/boundary regimes, and Kolin Huang’s Conj. 5 proof; retained scope is the residual arithmetic-plus-positional triple classification.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed. The classification has a Lean replay conditional on the two cited Jones results.

---

# A criterion for all triples of prefix reversals

For the published [classification question](https://arxiv.org/abs/2511.16959)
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

## Prior-work distinction
Blanco et al. classify triples containing $`r_2,r_3,r_{n-2},r_{n-1}`$
and explicitly ask for the remaining classification. Lei et al. give
the gcd obstruction, parity-sensitive triangular exclusions, forward
shifts, and the large-support commutator for $`t\ge0`$. Their
Lemma 3.3 has a shift hypothesis and much of its proof supplies the
bulk classification when transitivity is proved separately. The
boundary $`t=-1`$ cycle obtained by deleting a point and swapping
two images, and the test above, are not asserted there. Targeted
searches of the source citations and the AFTD, Omega, and Davis
registries did not locate the same complete positional classification.
Priority remains provisional.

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
