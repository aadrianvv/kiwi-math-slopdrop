# The smallest first value of a longest increasing subsequence has square-root order

**Exact question.** [MO510614](https://mathoverflow.net/questions/510614/smallest-possible-first-value-of-a-longest-increasing-subsequence-of-a-random-pe)
asks first for the asymptotic order of the expected minimum first value
(M_n) over all longest increasing subsequences (LIS) of a uniform
permutation of [n], and then separately asks whether
(E M_n\sim c\sqrt n) and for the constant or a limiting law.
The first question has the complete answer (E M_n=\Theta(\sqrt n)).
The companion proof [`../PROOF.md`](../PROOF.md) now establishes the limit constant and limit law; this note retains the shorter order-only argument. More precisely,
`1/24 ≤ liminf E M_n/sqrt(n) ≤ limsup E M_n/sqrt(n) ≤ 2`,
and both the upper tail and distance away from 0 are tight on this scale.

**Insertion and deletion identity.** Let (R_n) denote the largest
possible first **position** of an LIS. Insert a new minimum in a
uniformly chosen gap of a uniform permutation of [n] (increase all
old values by one). This produces a uniform permutation of [n+1].
Its LIS length rises by at most one. It rises if and only if the
new minimum is before the first position of some old LIS; there
are exactly (R_n) such gaps. Consequently

```math
E R_n=(n+1)(E L_{n+1}-E L_n).
```

On the other hand, delete a uniformly chosen position from a uniform
permutation of [n+1] and standardize; the result is uniform on [n].
The length falls precisely when the chosen point lies in every LIS.
There are at most (L_{n+1}) such points in any realization, so

```math
E R_n\le E L_{n+1}.
```

In fact the first identity equals the expected number of positions
belonging to all LIS in the size n+1 permutation. By inversion (swapping
axes of the permutation plot), the largest possible first **value**
has the same distribution as (R_n). In particular (E M_n\le E L_{n+1}).
The known asymptotic (E L_n\sim 2\sqrt n) gives the upper constant
2 and, by Markov, the tightness. An elementary first-moment proof
of (E L_n=O(\sqrt n)) suffices for the order claim: the probability
of an increasing k-subsequence is at most (\binom nk/k!\le
(e^2 n/k^2)^k) by the union bound.

**A rectangle gives a uniform lower bound.** For any (s,K>0),
if (M_n\le s\sqrt n) and (R_n\le K\sqrt n), some permutation
point lies in the rectangle of positions up to (K\sqrt n) and
values up to (s\sqrt n). Its expected occupancy is at most (Ks)
(each cell has probability 1/n). Therefore, for fixed (s,K),

```math
\limsup_n P(M_n/\sqrt n\le s)\le Ks+2/K.
```

Optimizing (K=\sqrt{2/s}) bounds the right side by (2\sqrt{2s}).
This establishes the lower-tail scale. Integrate the complementary
bound over (0\le s\le1/8) by Fatou's lemma to get the explicit
(liminf E M_n/\sqrt n\ge1/24).

**Prior checks.** The expected-length estimate itself is classical;
see [Johansson's primary paper](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/1998/0005/0001/MRL-1998-0005-0001-a006.pdf).
[Baik–Deift–Johansson](https://arxiv.org/abs/math/9810105) concern the
length, not the starting statistic. The MathOverflow post inspected
had no answer; the [public attempt log](https://lefttosolve.com/a/RiederIU)
shows it was handed back without a solution. No matching proof of
the order statement or elementary rightmost-start argument was
located in targeted exact-title/statistic, literature and public
agent-proof searches. Our earlier Wave 12 result on linear LIS upper
tails does not address the first element of a longest subsequence.
This draft uses only an order bound; the exact constant is in the companion proof.

Run `python3 checks/lis_first_value.py` from the entry directory for direct finite checks (SANITY-ONLY; see [`../checks/REPLAY.md`](../checks/REPLAY.md)).
