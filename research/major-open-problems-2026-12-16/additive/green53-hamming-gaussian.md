# Arbitrary-basis Hamming balls: the exact Gaussian covering limit

[Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) asks about a coset in one same-cell sumset of a bounded partition of $\mathbf F_2^n$. He points out the Hamming-ball model. [Jaber–Kumar, *Covering $\mathbf F_2^n$ with Hamming Balls*](https://arxiv.org/abs/2606.07918), Theorem 1 and §1.2, exclude three balls of radius below $n/2-7$ in arbitrary bases, and raise the case of four or more, in particular on the $n/2-c\sqrt n$ scale. Here is an exact covering-proportion result on that scale for **every fixed number** of balls. It does not settle whether $o(n)$ balls can cover there, improve the near-half-radius result for three balls, or treat arbitrary partitions.

## 1. Statement

Fix $K\ge1$ and real $c_1,\ldots,c_K$. Choose $K$ Hamming balls in $\mathbf F_2^n$, with arbitrary centers and independently chosen bases (that is, the bases need not coincide, and no randomness is assumed), of prescribed radii
$$
 r_i(n)=n/2-c_i\sqrt n+o(\sqrt n).
$$
Let $u_n$ be the **minimum uncovered proportion**. Let $\mathcal C_K$ be the compact set of matrices
$$
 \Sigma=\sum_{v\in\{0,\pm1\}^K\setminus\{0\}}\lambda_v vv^\top,
 \qquad \lambda_v\ge0,\quad\Sigma_{ii}=1\ \ (1\le i\le K).
$$
Compactness follows since $\sum_v\lambda_v\le K$. Write $Z_\Sigma$ for a centered Gaussian of covariance $\Sigma$, possibly singular.

**Theorem.**
$$
 \lim_{n\to\infty}u_n=
 \min_{\Sigma\in\mathcal C_K}\Pr\big((Z_\Sigma)_i<2c_i\text{ for every }i\big). \tag{1}
$$
In particular if all $c_i>0$ the minimum is strictly positive. Each Gaussian assigns positive probability to a neighborhood of zero even when singular, and the objective is continuous since the marginal variances are one. Thus no fixed number of arbitrary-basis balls can cover at radius $n/2-c\sqrt n$ with $c>0$ fixed. The same proof gives the analogous exact minimum for simultaneous central strips $|\mathrm{wt}_i(x)-n/2|<c_i\sqrt n+o(\sqrt n)$ when $c_i>0$, with Gaussian event $|(Z_\Sigma)_i|<2c_i$ for all $i$.

## 2. A moment bound from sparse spanning

Let $A$ be a set of distinct nonzero elements of a finite binary vector space, partitionable into at most $K$ linearly independent families, with $|A|\le Kn$. Here $n$ is an asymptotic parameter and $K$ fixed. For $k\ge1$, let $r_k(g)$ count ordered $k$-tuples of **pairwise distinct** elements of $A$ summing to $g$.

**Lemma.** If $\max_g r_2(g)=o(n)$ then for every fixed $k\ge1$,
$$
 \max_g r_k(g)=o(n^{k/2}). \tag{2}
$$

The cases $k=1,2$ hold by assumption or distinctness. Let $k\ge3$ and suppose instead there are a fixed $\epsilon>0$ and targets $g$ along a subsequence with $r_k(g)\ge\epsilon n^{k/2}$. Write $N_a$ for the count starting at $a\in A$. Then
$$
 \sum_{a\in A}N_a^2\le C_{K,k}\, n^{k-1}.
$$
Indeed $N_a$ is bounded by the unrestricted $(k-1)$-tuple count at $g+a$. Summing squares over all targets gives the $(2k-2)$-nd moment of $\sum_{a\in A}\chi_a(x)$ under uniform dual $x$, where $\chi_a(x)=(-1)^{x(a)}$. On each independent family these are independent Rademacher variables, whose even moment bound follows by pairing equal indices. The triangle inequality in $L^{2k-2}$ gives the displayed bound.

There are therefore at least $\delta n$ elements $a$ with $N_a\ge(\epsilon/2K)n^{(k-2)/2}$ for some fixed $\delta>0$: the smaller counts contribute at most half the required sum, then use Cauchy–Schwarz. For each such $a$, any specified $b\ne a$ occurs among the remaining $k-1$ letters of at most
$$
 (k-1)\max_h r_{k-2}(h)=o(n^{(k-2)/2})
$$
of its representations by induction. Greedily deleting all tuples meeting a selected tuple, we get a number tending to infinity, uniformly for these $a$, of **disjoint** $(k-1)$-sets representing $g+a$.

Choose a random subset $A'\subset A$ by including each element independently with a fixed probability $p>0$. Each of the $\delta n$ designated sums $g+a$ belongs to the span of $A'$ with probability $1-o(1)$: one disjoint witness suffices, and each succeeds independently with probability $p^{k-1}$. On the other hand the number of such $a$ for any outcome is at most
$$
 |A\cap\langle A',g\rangle|\le K(|A'|+1)
$$
by the independent partition. Taking expectations gives $\delta n(1-o(1))\le K(pKn+1)$, impossible for sufficiently small fixed $p$. This proves (2).

## 3. Gaussian limit without heavy pair sums

Under the lemma's hypotheses, assign vectors $v_a\in\{0,\pm1\}^K$ to the distinct elements $a\in A$ with
$$
 \Sigma_n=\frac1n\sum_{a\in A}v_a v_a^\top\longrightarrow\Sigma.
$$
Then $n^{-1/2}\sum_a v_a\chi_a$ converges in law to $Z_\Sigma$.

Indeed take any fixed scalar projection; the coefficients are bounded. Compare any fixed moment of order $l$ with that for fully independent Rademachers at all the distinct letters of $A$. Terms where all index multiplicities are even agree. In any additional nonzero term the $j>0$ distinct indices with odd multiplicity must sum to zero. There are at most
$$
 O_l(1)\,r_j(0)\,|A|^{(l-j)/2}=o(n^{l/2})
$$
such terms for each $j$, by pairing the remaining occurrences. Thus all normalized moment differences vanish. The independent moments converge to the Gaussian ones by the usual pair expansion (an index occurring four or more times gives a lower-order count). The Gaussian is moment-determinate, so the scalar moment method and Cramér–Wold give the claim, including degenerate projections.

## 4. Conditioning off the heavy sums

Write $V=\mathbf F_2^n$. A basis for Hamming distance, with any center, gives a dual basis $B_i\subset V^*$ and arbitrary signs $\sigma_{i,a}$ satisfying
$$
 n-2\,\mathrm{wt}_i(x)=\sum_{a\in B_i}\sigma_{i,a}(-1)^{a(x)}.
$$
Here $\mathrm{wt}_i$ denotes the Hamming distance to that center in the chosen coordinates. Conversely any such signs are realized by a center.

Start with $H=0$ in $V^*$. Look at the distinct images of all the $B_i$ together in $V^*/H$. Whenever a nonzero element of the quotient has at least $n^{7/8}$ representations as a sum of two distinct images (unordered), add a lift of that element to the span $H$. These pairs form a matching since either endpoint determines the other one, so the step lowers the number of distinct images by at least $n^{7/8}$. Thus the procedure terminates at dimension at most $Kn^{1/8}$. Now in each $B_i$ discard at most $\dim H$ members so that the retained images form a basis of $V^*/H$: its original images span the quotient. The discarded part of every sum, divided by $\sqrt n$, is uniformly $o(1)$.

Condition a uniform $x$ on the evaluations of all forms in $H$. It is a fixed representative plus a uniform element of $H^\perp$. On that space the remaining letters are the distinct nonzero projected forms $a$ in $V^*/H$, each carrying a vector of signs and zeros $v_a$ determined by the conditioning and by the centers, one nonzero entry per basis using the letter. They satisfy (2)'s hypotheses: the projected bases are independent within each row and overlaps can be assigned to any one of the rows containing them, while the maximum ordered distinct pair count is at most $2n^{7/8}$. The normalized covariance matrix has diagonal $(n-\dim H)/n$ and every subsequential limit lies in $\mathcal C_K$.

The conditional proportion outside all the balls therefore has liminf bounded below by the right side of (1), **uniformly** over the choices of bases, centers and conditioning. Otherwise take a violating sequence of choices and pass to a subsequence of convergent covariance matrices; §3 gives the Gaussian law there, the omitted offsets are uniformly negligible, and the limit gives zero mass to every threshold hyperplane because each marginal is standard normal. Averaging the conditional bound proves the lower limit in (1).

## 5. Realizing every covariance in the formula

Fix any feasible coefficients $\lambda_v$. For each $v$ take $\lfloor n\lambda_v\rfloor$ slots, each marked by $v$. Assign to every slot an independent uniform vector of $V^*$. Each row $i$ uses the slots with $v_i\ne0$, weighted by $v_i$; its slot count is $n-O_K(1)$ and at most $n$. With probability tending to one all assigned vectors are nonzero and distinct and no two different unordered pairs of distinct slots have the same sum: the union bound costs $O_K(n^4 2^{-n})$.

Also with probability tending to one each row has rank deficiency from its slot count at most $n^{1/4}$. Indeed if its count is $l\le n$, the expected size of the kernel of the random column map is $1+(2^l-1)2^{-n}\le2$, so Markov applies. Fix such a realization. In each row discard dependent slots to get an independent family, then complete it arbitrarily to a basis. For applying §3 ignore the completion: it changes every normalized sum by a uniform $o(1)$. The retained vectors, combining the same slot across rows and omitting any unused slots, have at most two ordered representations of each nonzero pair sum, and their covariance converges to $\sum_v\lambda_v vv^\top$ since only $o(n)$ incidences were lost. Thus §3 gives the desired limiting Gaussian. Choosing centers realizing all the prescribed signs proves the upper limit in (1). $\square$
