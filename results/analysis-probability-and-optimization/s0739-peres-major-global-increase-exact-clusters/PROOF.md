# Exact rare cut clusters for every symmetric increment law, with arbitrary ties

Research manuscript, 19 December 2026. Independent review requested. A same-package completion of the no-moment symmetric scope, building on [Mori (2022), §2.1.3, PDF pp. 66–67](https://www.lptms.universite-paris-saclay.fr/francesco-mori/files/2022/10/115500_MORI_2022_archivage.pdf#page=66), whose Spitzer transformation proves the exact atomless symmetric bridge law, and the [rare point and cluster theorem](peres-major-strict-weak-global-increase-exact-rare-cluster-law.md). The [atomless companion](peres-symmetric-atomless-global-increase-finite-universality.md) gives an alternative proof of that prior identity and derives exact finite cut laws. The new input here is its extension through the endpoint-tie analysis, not a new proof claim for the atomless identity.

[Peres, *Points of Increase for Random Walks*, Theorems 1.1 and 2.3](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf) and [Bishop–Peres, §6.12](https://www.math.stonybrook.edu/~bishop/fractalbook.pdf#page=199) treat the order \(1/\log n\), including arbitrary symmetric increment distributions. Here the leading constant is exactly \(2\) for both weak and strict up-cuts, with the full conditional location and logarithmic cluster limits, for **every nondegenerate symmetric real increment distribution**. In particular no second moment, attraction to a stable law, lattice irreducibility, or atomlessness is required. The exact **finite** distribution-free identity of the atomless companion is not asserted in the presence of ties.

## 1. Need only the two bridge coefficients

Use \(q_n^+=P(S_i\ge0,\ 1\le i\le n)\), \(q_n^-=P(S_i>0,\ 1\le i\le n)\), each with value one at zero. Let \(b_n^+\) and \(b_n^-\) be the weak/strict two-sided bridge probabilities (initial point minimum, terminal point maximum), with \(b_0^\pm=1\). Put
\[
 R(z)=\exp\left(\frac12\sum_{j\ge1}\frac{P(S_j=0)}{j}z^j\right),\qquad R_*=R(1).
\]
We show \(R_*<\infty\) and
\[
 q_n^\pm\sim \frac{R_*^{\pm1}}{\sqrt{\pi n}},
 \qquad
 b_n^\pm\sim \frac{R_*^{\pm2}}{2n}.
 \tag{1}
\]
The match \(L=\frac{\pi}{2}c^2\) for each convention is exactly the input to §§3–4 of the rare cluster companion; none of those steps uses finite variance separately. Consequently the probability of at least one up-cut is asymptotic to \(2/\log n\), the conditional first time is arcsine, the cuts occupy a single macroscopic time cluster, and the total count divided by \(R_*^{\pm2}\log n/2\) tends to mean-one exponential. The log-window process has the same inverse Poisson extreme finite-dimensional limit independent of the first time.

For an arbitrary nondegenerate symmetric increment law,
\[
                 \sup_x P(S_n=x)\le C(n+1)^{-1/2}.
 \tag{2}
\]
To see this, condition on the magnitudes and then choose the signs of the nonzero increments as independent fair signs. Equal totals over strictly positive magnitudes correspond to an antichain of subsets (adding a label to a strictly larger subset increases the total). Sperner's theorem bounds the conditional maximum atom by \(C/\sqrt{1+M_n}\), where \(M_n\) is the binomial number of nonzero magnitudes. Its expectation has the bound in (2), by a binomial lower-tail estimate. Thus \(R_*<\infty\). The weak/strict Sparre Andersen identities and symmetry give
\[
 Q^\pm(z):=\sum_{n\ge0}q_n^\pm z^n=(1-z)^{-1/2}R(z)^{\pm1}.
 \tag{3}
\]
Monotone Tauberian inversion proves the one-sided equivalents in (1). Splitting a two-sided bridge into its first half and its reverse last half also gives \(b_n^-\le b_n^+\le C/(n+1)\), by independent one-sided conditions.

Let \(\ell_t=P(S_i\ge0\ (1\le i\le t),\,S_t=0)\) be the mass of a nonnegative loop, with \(\ell_0=1\). Splitting into thirds gives
\[
                             \ell_t\le C(t+1)^{-3/2}.
 \tag{4}
\]
The first third must stay nonnegative; reading backward from zero the last third must stay nonpositive, with the same probability by symmetry. Given both outer increment blocks, the middle sum must hit a specified atom, of probability at most \(C/\sqrt{t+1}\) by (2). The two outer probabilities are each at most \(C/\sqrt{t+1}\) by (1)'s one-sided part. The last-zero partition of a nonnegative path gives \(Q^+=(\sum_t\ell_tz^t)Q^-\); hence the loop generating function is \(R(z)^2\).

## 2. Resolve local ties by an infinitesimal continuous perturbation

Take independent i.i.d. symmetric atomless bounded increments \(Z_i\) and perturb \(X_i\) to \(X_i+\epsilon Z_i\). For any fixed number \(n\) of increments, the perturbed walk is symmetric atomless. By Mori’s atomless bridge theorem, its strict bridge probability is \(b_n^0=1/(2n)\) for \(n\ge1\), and its strict one-sided probability is \(q_n^0=\binom{2n}{n}4^{-n}\). Put \(b_0^0=q_0^0=1\). Letting \(\epsilon\downarrow0\) at fixed \(n\) keeps the sign of each nonzero original comparison and resolves each tie by the auxiliary partial sums. There are finitely many comparisons so this limiting representation is exact.

For a nonnegative loop of length \(t\), give it an additional weight equal to the conditional probability that every positive-time zero of that loop has a strictly positive auxiliary partial sum. Denote the resulting (unconditioned) loop mass by \(r_t\), with \(r_0=1,\ 0\le r_t\le\ell_t\). The last-zero partition of a one-sided path in the infinitesimal perturbation representation yields \(Q^0=(\sum_t r_tz^t)Q^-\), since the suffix has no zeros. Therefore
\[
                       \sum_t r_tz^t=R(z).
 \tag{5}
\]

The crucial bridge relation is
\[
                  b_n^0=\sum_{t+u\le n}r_t r_u b_{n-t-u}^-+o(1/n).
 \tag{6}
\]
The identical relation with \(b_n^+\) on the left and \(\ell_t,\ell_u\) in place of \(r_t,r_u\) holds for the unperturbed weak bridges. Here are the uniform error details.

First, the probability of a weak bridge with a zero at some time \(j\ge K\) is bounded by \(\sum_{j\ge K}^n\ell_j b_{n-j}^+\): split at that zero, neglecting the condition that the earlier loop stays below the final maximum. By (4) and the bridge upper bound this is
\[
                O\!\left(\frac1{n\sqrt K}+\frac{\log(n+2)}{n^{3/2}}\right)
 \tag{7}
\]
for fixed \(K\ge1\) and \(n>2K\), by splitting at \(n/2\). The same bound governs any equality to the terminal maximum at time at most \(n-K\), by reversing the increments and reading distances below the terminal point. Thus, except for (7), the last zero is some \(t<K\) and the first terminal-maximum time is \(n-u\), \(u<K\). The bridge then splits into a nonnegative loop of length \(t\), a strict bridge of length \(n-t-u\), and a nonnegative loop of length \(u\) read backward from the final height. Both outer loops must have maximum strictly below the height \(Y\) of the middle bridge; this ensures the specified last zero and first maximum. In the infinitesimal perturbation all ties at zero and at \(Y\) in this split are resolved independently in the corresponding loops by the prefix or reversed suffix auxiliary sums. Their weights are exactly the \(r\)'s.

For fixed \(t,u\), the restrictions on the loop amplitudes cost \(o(1/n)\). For any fixed \(M\), the event that the middle bridge has \(Y\le M\) confines it to the fixed interval \([0,M]\); this has exponentially small probability in its length, because a sufficiently long fixed run of increments above a fixed positive number exits the interval, and such runs may be tested in disjoint blocks. Otherwise the discarded probability is at most \(C/n\) times the probability a loop of its fixed length has amplitude at least \(M\), which tends to zero as \(M\to\infty\). The weights for jitter are between zero and one and do not affect these bounds. This proves the claimed approximation with \(t,u<K\), to error (7) plus \(o(1/n)\) for fixed \(K\). Extending the sums to all \(t,u\) adds at most the order in (7): the coefficient at total \(v=t+u\) is bounded by the coefficient of \((\sum_t\ell_t z^t)^2\), which is \(O((v+1)^{-3/2})\) by splitting its convolution in half; one of \(t,u\ge K\) implies \(v\ge K\). Convolving with \(b_{n-v}^-\le C/(n-v+1)\) gives the same estimate. Let \(n\to\infty\) then \(K\to\infty\), proving (6) and its unweighted version.

## 3. Inversion and constants

The inverse series \(R(z)^{-2}=\exp(-\sum_{j\ge1}P(S_j=0)z^j/j)\) has coefficients \(a_v\) with \(|a_v|\le [z^v]R(z)^2=\ell_v\): expand the exponential and use coefficientwise absolute values. In particular \(\sum a_v=R_*^{-2}\) and \(|a_v|\le C(v+1)^{-3/2}\). Invert (6). If \(e_n=o(1/n)\) is its remainder then
\[
 b_n^-=\sum_{v=0}^n a_v(b_{n-v}^0-e_{n-v})
                 \sim \frac1{2R_*^2 n}.
\]
Indeed, for \(v\le n/2\), multiply by \(n\) and use dominated convergence in the summable coefficients; the \(e\) term is uniformly negligible. The \(v>n/2\) tail is \(O(n^{-3/2}\log(n+2))\), since \(b_j^0+|e_j|=O((j+1)^{-1})\) including the finite initial indices. Apply the unweighted convolution of (6), now with coefficients of \(R(z)^4\), to deduce \(b_n^+\sim R_*^2/(2n)\) by the same argument. This proves (1), and hence all the exact rare-cluster laws announced in §1 for arbitrary symmetric walks.

## Reviewed companion

[Finite first-return shifted renewal identity](major-nonextremal-singletons-cut-renewal.md) is part of the same proof package, not a second rank.
