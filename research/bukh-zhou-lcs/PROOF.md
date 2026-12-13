# A counterexample to the Bukh–Zhou random-permutation conjecture

**Update:** The [sharp-order proof](SHARP.md) matches the known (n^{1/3}) lower bound. This earlier construction is retained for comparison.

Research draft, 13 December 2026. Proposed proof, pending independent review.

## Statement

For two permutations $\sigma,\tau$ written as words on the same alphabet,
let $L(\sigma,\tau)$ be the length of their longest common subsequence.

**Theorem.** For every positive integer $n$ there is a probability law
$\mu_n$ on permutations of $[n]$ such that for two **independent,
identically distributed** draws $\sigma,\tau\sim\mu_n$,
$$
  \mathbb E L(\sigma,\tau)\ \le C n^{4/9}
$$
for an absolute constant $C$. In particular this is $o(\sqrt n)$,
disproving [Bukh and Zhou, Conjecture 9](https://arxiv.org/pdf/1307.0088#page=4).

The construction starts with the finite-field orders in
[Bukh and Zhou, proof of Theorem 6, §7](https://arxiv.org/pdf/1307.0088#page=13).
Their $p$ orders on $p^3$ letters have small cross-intersections, but
two independent choices have the same index with probability $1/p$,
contributing $p^2$ to the expectation if those orders are deterministic.
We **coarsen the second key** and independently randomize inside the
resulting tied blocks. The coarsening is large enough to control this
diagonal cost and small enough to preserve a useful deterministic bound
off the diagonal.

## 1. The probability law

Let $p$ be an odd prime, $1\le t\le p$ an integer, and take as alphabet
$\mathbb F_p^3$. For $u\in\mathbb F_p$ let $[u]$ denote its representative
in $\{0,\dots,p-1\}$. Define in $\mathbb F_p$
$$
 A_i(x,y,z)=i^2x+iy+z,\qquad B_i(x,y,z)=2ix+y .
$$
A single draw chooses $i$ uniformly in $\mathbb F_p$ and lists the letters
in increasing lexicographic order of
$$
 \left([A_i],\ \left\lfloor [B_i]/t\right\rfloor\right),
$$
using a fresh independent uniform random ordering in each tied block.
The two draws use independent indices and independent randomizations,
even when the two indices coincide.

## 2. Distinct indices

Fix $i\ne j$ and an arbitrary common subsequence. Along it the two primary
keys $[A_i]$ and $[A_j]$ are nondecreasing. Their sum increases at every
change of the ordered pair, so the subsequence visits at most $2p-1$
primary cells $(A_i,A_j)=(a,b)$.

Inside one such cell,
$$
 B_i+B_j=2(a-b)/(i-j)\qquad\text{in }\mathbb F_p.
$$
Moreover $B_i$ identifies the letter there. Indeed, given
$A_i=a,A_j=b,B_i=u$, subtracting the first two equations gives
$(i+j)x+y=(a-b)/(i-j)$. Hence
$$
 x=\frac{u-(a-b)/(i-j)}{i-j},\quad y=u-2ix,\quad z=a-i^2x-iy .
$$
Thus the cell has exactly $p$ letters with distinct $B_i$ values.

Write $d=[2(a-b)/(i-j)]$. In integer representatives,
$[B_i]+[B_j]$ is either $d$ or $d+p$. Consider the selected letters
for just one of these two sums. Their two coarse keys are nondecreasing
along the subsequence. Between the first and last of these letters,
either $[B_i]$ did not increase, in which case its coarse key is equal
at the two ends, or $[B_i]$ increased, in which case $[B_j]$ decreased
and its coarse key is equal at the two ends. By monotonicity one of
the coarse keys is therefore constant on these selected letters. Each
key value contains at most $t$ possible representatives, and both
coordinates are injective on the cell. So at most $t$ letters with
each integer sum are used. This holds regardless of all tie-breaks.
Consequently
$$
 L(\sigma,\tau)\le (2p-1)2t < 4pt \qquad(i\ne j). \tag{1}
$$

## 3. Equal indices

For two independent uniform orders of $s\ge1$ labels the expected common
subsequence length is at most $7\sqrt{s}$. Indeed an $r$-subset is in
the same relative order with probability $1/r!$, so
$$
 \Pr(L\ge r)\le \binom sr/r!\le(e^2s/r^2)^r .
$$
For $r\ge6\sqrt s$ this is at most $4^{-r}$; summing the tail proves
the stated bound.

When $i=j$, the ordered blocks coincide in both draws. Now the longest
common subsequence length is the sum of those within the blocks: one
can concatenate optimal subsequences, and any subsequence restricts to
one in each block. For each fixed $(A_i,B_i)$ there are exactly $p$
letters, since $x$ is free and then $y,z$ are forced. Thus there are
$p\lceil p/t\rceil$ blocks, each of size at most $pt$. Since equality
of the indices has probability $1/p$, its unconditional contribution
is at most
$$
 7\lceil p/t\rceil\sqrt{pt} \le 14 p^{3/2}/\sqrt t. \tag{2}
$$

## 4. Conclusion and a finite example

Combining (1) and (2) with $t=\lceil p^{1/3}\rceil$ gives
$$
 \mathbb E L\le 4pt+14p^{3/2}/\sqrt t \le 22p^{4/3}.
$$
For general $n\ge2$ choose a prime between $\lceil n^{1/3}\rceil$ and
$2\lceil n^{1/3}\rceil$ by Bertrand's postulate. Restrict both words to
the same fixed subset of $n$ letters and relabel by a fixed bijection
with $[n]$. Independence and identical distribution are preserved, and
deleting letters cannot increase the longest common subsequence. Since
$p^3=O(n)$ this proves the theorem; $n=1$ is immediate.

For example, take $p=2^{31}-1$, $t=1024$ and $n=p^3$. Then
$$
 \frac{\mathbb E L}{\sqrt n}
 \le \frac{4t}{\sqrt p}+\frac{14}{\sqrt t}
 < \frac18+\frac7{16}=\frac9{16}<1.
$$
Primality here can be verified by trial division up to $\lfloor\sqrt p\rfloor$.
The asymptotic proof does not depend on this example.

## Context

The results of [Kammoun](https://arxiv.org/abs/1904.00725) for
conjugation-invariant random permutations do not apply to general
laws. The counterexample does not disprove any conclusion about twins
in words that Bukh and Zhou deduced *conditionally* on their conjecture.
It disproves the expectation inequality itself, not just the stronger
suggestion concerning the uniform law.

