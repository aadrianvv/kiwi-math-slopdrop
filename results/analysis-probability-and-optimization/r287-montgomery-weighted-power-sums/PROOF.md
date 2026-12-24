# The sharp loss in Montgomery's weighted power-sum problem

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r287.md)

Hugh Montgomery [1, Appendix, Problem 14, p. 197], and later Montgomery and Vorhauer [2, Problem 6], ask whether for $b_j\ge0$ and $|z_j|\ge1$ there is an absolute constant $c>0$ such that

$$
\max_{1\le k\le 2N}\left|\sum_{j=1}^N b_j z_j^k\right|
\ \ge\ c\left(\sum_{j=1}^N b_j^2\right)^{1/2}.
$$

The unit-circle case follows from the Fejér kernel argument; see Cassels's lemma in [3, p. 85, (8)]. We show that allowing even a small fixed increase in the radii changes the answer by a factor of order $\sqrt N$.

**Theorem.** Fix $A>1$ and $\eta>0$. Put $H=\lceil AN\rceil$ and $s_k=\sum_{j=1}^N b_jz_j^k$. Then

$$
\inf_{\substack{b_j\ge0,\ \|b\|_2>0\\ 1\le |z_j|\le 1+\eta}}
\frac{\max_{1\le k\le H}|s_k|}{\|b\|_2}
\ \asymp_{A,\eta}\ N^{-1/2}.
$$

The lower bound holds with no upper bound on the radii. The upper construction has a coefficient equal to one, and even its total mass $\sum b_j$ stays bounded in terms of $A,\eta$. In particular the proposed bound for $H=2N$ is false.

## 1. A universal lower bound

Let $B=\sum b_j>0$, $m=H+1$ and form the Hermitian Toeplitz matrix $T$ indexed by $0,\ldots,H$, with entries $T_{jk}=s_{j-k}$, where $s_0=B$ and $s_{-k}=\overline{s_k}$ for positive $k$. We claim that $T$ has at most $N$ positive eigenvalues.

Identify vectors with polynomials of degree at most $H$, using the coefficient inner product, equivalently normalized integration on the unit circle. Write

$$
R(w)=\prod_{j=1}^N (1-z_jw),\qquad
f(w)=\sum_{j=1}^N\frac{b_j}{1-z_jw}.
$$

The Taylor coefficients of $f$ at zero are $s_k$. For every polynomial $P$ of degree at most $H$ divisible by $R$, the product $fP$ is a polynomial. Comparing coefficients gives

$$
P^*TP=2\Re\langle P,fP\rangle-B\|P\|_2^2
=\int_{|w|=1}(2\Re f(w)-B)|P(w)|^2\,d\mu(w),
$$

where $\mu$ is normalized arc length, and the finitely many possible poles can be omitted. This uses only polynomial coefficient identities, not convergence of the Taylor series on the unit circle. For $|w|=1$ away from those poles,

$$
2\Re\frac1{1-z_jw}-1=\frac{1-|z_j|^2}{|1-z_jw|^2}\le0.
$$

Thus the form is nonpositive on a subspace of dimension $m-N$, proving the claim. The positive eigenvalues have sum at least $\operatorname{tr} T=mB$, so Cauchy–Schwarz gives

$$
\frac{m^2 B^2}{N}
\le \operatorname{tr}(T^2)
=mB^2+2\sum_{k=1}^H(m-k)|s_k|^2
\le mB^2+m(m-1)\max_{1\le k\le H}|s_k|^2 .
$$

Consequently

$$
\max_{1\le k\le H}|s_k|
\ \ge\ B\sqrt{\frac{H+1-N}{NH}}
\ \ge\ \|b\|_2\sqrt{\frac{H+1-N}{NH}}. \tag{1}
$$

## 2. Positive cancellation on a circle with a small bulge

Choose $0<r\le\min(\eta,1/2,1/(32e(A+1)))$ and set

$$
\Omega=\{z:|z|<1\}\cup\{z:|z-1|<r\},\qquad S=\partial\Omega.
$$

Every $z\in S$ satisfies $1\le|z|\le1+r$, and those points with $|z|>1$ satisfy $|z-1|=r$. Both $0$ and $1$ are interior to $\Omega$.

There is a positive finite atomic measure $\mu_H$ supported on $S$, of mass $C=12/r$, with at most $2H+1$ atoms, such that

$$
1+\int_S z^k\,d\mu_H(z)=0\qquad(1\le k\le H). \tag{2}
$$

To see this, identify $v(z)=(z,\ldots,z^H)$ with a vector in $\mathbb R^{2H}$. For any real linear functional $L$ put $h(z)=L(v(z))$ and $M=\max_S h$. The harmonic function $M-h$ is nonnegative on $\Omega$ and has value $M$ at $0$. Harnack's inequality in the unit disk, at $a=1-r/2$, gives

$$
(M-h)(a)\le(4/r-1)M .
$$

In the disk of center $1$ and radius $r$, the same inequality gives $(M-h)(1)\le3(M-h)(a)$. Hence $-h(1)\le C M$. Since this holds for every $L$, separation shows $-v(1)\in C\operatorname{conv}v(S)$. Carathéodory's theorem now gives (2).

The desired heavy atom is the separate unit mass at $1$ in (2). The remaining task is to reduce the number of atoms from $O(H)$ to at most $N-1$, while controlling all $H$ moments. The two parts of the boundary require different arguments.

## 3. Compressing the off-circle part

Write $\mu_H=\mu_{\rm out}+\mu_{\rm circ}$ according as $|z|>1$ or $|z|=1$. Put $L=\lfloor N/8\rfloor$. Apply Carathéodory's theorem to $((z-1)^j)_{j=1}^L$ on the finite support of $\mu_{\rm out}$, normalizing by its mass if nonzero. We obtain a positive measure $\nu_{\rm out}$ on at most $2L+1$ of the original points, of the same mass and matching all these moments. An empty part needs no atoms.

For $1\le k\le H$ the binomial expansion of $z^k$ about 1, truncated after degree $L$, has error at most

$$
\sum_{j=L+1}^{k}\binom{k}{j}r^j
\ \le\ \sum_{j>L}\left(\frac{eHr}{L+1}\right)^j
\ \le\ \sum_{j>L}4^{-j}.
$$

Here $H\le (A+1)N$ and $L+1>N/8$. Thus all moment errors from replacing $\mu_{\rm out}$ by $\nu_{\rm out}$ are $O(C4^{-L})$, even though individual powers can be exponentially large.

## 4. Compressing the circle part

We use the following standard consequence of Spencer's discrepancy theorem [4]. If $D\ge s$, $V$ is a real $D\times s$ matrix with entries in $[-1,1]$ and $x\in[0,\infty)^s$, then there is a vector $q$ of nonnegative integers, each coordinate rounded up or down from $x$, such that

$$
\|V(q-x)\|_\infty\le C_0\sqrt D \tag{3}
$$

for an absolute constant $C_0$. Indeed, Spencer's theorem, padding with zero columns, gives a signing of any subset of the columns with signed sum of sup norm at most $C_0\sqrt D$. For a dyadic vector of denominator $2^j$, sign the columns with odd numerators and add or subtract $2^{-j}$ on those coordinates. Repeat with successively smaller denominators until the vector is integral. Each move stays between the original floor and ceiling, and the total error is bounded by the geometric series $\sum_{j\ge1}2^{-j}C_0\sqrt D$. Approximation by dyadics and the finite set of possible roundings give the general case.

Let $D=2H+1$. For the at most $D$ atoms of $\mu_{\rm circ}$ write $\zeta_j$ for their positions and $a_j$ for their masses. Take as columns of $V$ the vectors

$$
(1,\Re\zeta_j,\Im\zeta_j,\ldots,\Re\zeta_j^H,\Im\zeta_j^H).
$$

All entries lie in $[-1,1]$. Apply (3) with $x_j=a_j/\tau$, $\tau=8C/N$. The first row ensures

$$
\sum_j q_j\le N/8+C_0\sqrt D\le N/4
$$

for sufficiently large $N$ depending on $A$. The measure $\nu_{\rm circ}$ with masses $\tau q_j$ therefore has at most $N/4$ nonzero atoms, and all its complex moment errors through degree $H$ are bounded by $\sqrt2 C_0\tau\sqrt D=O_{A,\eta}(N^{-1/2})$.

The total number of nonzero atoms in $\delta_1+\nu_{\rm out}+\nu_{\rm circ}$ is at most $1+(2L+1)+N/4\le N$ for large $N$. Pad with zero weights if necessary. Its coefficient norm is at least one, its total mass is bounded, and by (2)–(3) its moments of orders $1,\ldots,H$ are uniformly $O_{A,\eta}(N^{-1/2})$. This proves the matching upper bound and the counterexample. The finitely many smaller $N$ are covered by enlarging the implicit constant and using a single nonzero weight at $1$. $\square$

**An elementary alternative for the negative answer alone.** Instead of (3), take $\lfloor N/4\rfloor$ independent samples from the normalized circle part and rescale their empirical measure to the original mass. Hoeffding's inequality for real and imaginary parts and a union bound over $H$ orders give simultaneous error $O_{A,\eta}(\sqrt{\log N/N})$ with positive probability. This already disproves the proposed constant bound; the discrepancy step removes the logarithm.

## References and scope

1. H. L. Montgomery, [Ten Lectures on the Interface Between Analytic Number Theory and Harmonic Analysis](https://public.websites.umich.edu/hlm/ten.html), CBMS 84, AMS, 1994, Appendix, Problem 14, p. 197.
2. H. L. Montgomery and U. M. A. Vorhauer, [Some Unsolved Problems in Harmonic Analysis as found in Analytic Number Theory](https://www.prometheus-us.com/asi/analysis2000/papers/montgomery_problems.pdf#page=2), Problem 6.
3. S. M. Gonek, [A note on Turán's method](https://www.sas.rochester.edu/mth/people/faculty/gonek-steve/assets/pdf/turanmthd.pdf), *Michigan Math. J.* **28** (1981), 83–87.
4. J. Spencer, [Six standard deviations suffice](https://www.jstor.org/stable/2000257), *Trans. Amer. Math. Soc.* **289** (1985), 679–706.

The example uses variable positive weights and radii on both the unit circle and the protruding arc. It does not contradict the unit-circle theorem or settle any unweighted pure power-sum problem. In particular, [J. Andersson's work](https://arxiv.org/abs/0706.4131) addresses the distinct Problem 13 in Montgomery's appendix.
