# Stanley's inversion coefficients near maximum: exact saddle and a Gumbel cutoff

Checked preparation, 19 December 2026. A companion to the compact quadratic-interior and linear low-inversion results for [Stanley's Foatafest 2000 coefficient question, slide 16](https://math.mit.edu/~rstan/transparencies/foata.pdf#page=16). This treats the previously separate near-maximum regime, not intermediate low inversions.

Let \(D_n=\binom n2,\ c_{n,k}=[z^k]I_n(z)\) in Stanley's rooted-forest convention, \(r=D_n-k\), and
\[
 B_{n,r}=[t^r] (1+t+\cdots+t^{n-1})^n,\qquad
 A_{n,r}=\binom{n+r-1}{n-1}.
\]
Thus \(B_{n,r}\) and \(A_{n,r}\) count bounded and unrestricted weak compositions. For \(r=0,\ldots,n-1\) the coefficient equals \(A_{n,r}\) exactly. Along every sequence \(0\le r=o(n^2)\),
\[
 c_{n,D_n-r}\sim B_{n,r}.                                                   \tag{1}
\]
If also \(r\to\infty\), take the unique \(q=q_{n,r}\in(0,1)\) matching the mean \(r/n\) in
\[
 \Pr_q(Y=j)=q^j/Z_n(q),\quad 0\le j<n,\quad Z_n(q)=\frac{1-q^n}{1-q}.
\]
Then with \(\sigma_{n,r}^2=\operatorname{Var}_q Y\),
\[
 \boxed{\quad c_{n,D_n-r}\sim \frac{Z_n(q)^n q^{-r}}{\sqrt{2\pi n\,\sigma_{n,r}^2}}.\quad} \tag{2}
\]
The finite saddle, not an uncorrected limiting tilt, gives the equivalent even deep in the truncation regime. Put \(q_0=r/(r+n)\) when \(r>0\). Throughout \(r\to\infty,\ r=o(n^2)\),
\[
 \log\frac{c_{n,D_n-r}}{A_{n,r}}
   =-n q_0^n(1+o(1))+o(1).                                                 \tag{3}
\]
In particular, when \(n^2/r-\log n\to x\in[-\infty,\infty]\), the ratio tends to \(\exp(-e^{-x})\), with the corresponding \(0,1\) limits. On the side \(n^2/r-\log n\to-\infty\), (3) also gives an equivalent for the logarithmic loss.

## 1. Conditional ballot with a varying geometric scale

By the [Kreweras equidistribution in Stanley's convention, p. 1](https://math.mit.edu/~apost/papers/GeneralizedParking.pdf#page=1), the required coefficient is the number of preference vectors \((y_i)_{i=1}^n\) of sum \(r\) in \(\{0,\ldots,n-1\}^n\) that satisfy the parking inequalities \(C_\ell:=\#\{i:y_i<\ell\}\ge\ell\) for \(1\le\ell\le n\). If the \(\ell\)-th sorted preference is \(\ge\ell\), the total sum is at least \(\ell(n-\ell+1)\ge n\). Thus every unrestricted composition of \(r<n\) qualifies.

Now assume \(r\to\infty,\ r=o(n^2)\). The mean at \(q=0\) is zero, at \(q=1\) it is \((n-1)/2\), and it increases strictly with \(\log q\) by strict positivity of the variance. The stated saddle exists for all sufficiently large \(n\). Write \(s=q/(1-q)\) and \(v=q/(1-q)^2\) for the untruncated geometric mean and variance. Necessarily \(n(1-q)\to\infty\): if bounded along a subsequence, every probability on \(\{0,\ldots,n-1\}\) there is of order \(1/n\), contradicting the sublinear mean. For any truncation length \(L\ge n/2\), the first two log-normalizer derivatives are
\[
 E Y_L=s-\frac{Lq^L}{1-q^L},\qquad
 \operatorname{Var}Y_L=v-\frac{L^2q^L}{(1-q^L)^2},                           \tag{4}
\]
for the normalized \(q^j,\ 0\le j<L\) law, before any shift of its support. The relative errors are \(O(L(1-q)q^{L-1})\) and \(O((L(1-q))^2q^{L-1})\), respectively, hence \(o(1)\) uniformly for \(L\ge n/2\). In particular \(s\sim r/n\) and \(\sigma_{n,r}^2\sim v\). The third centered absolute moment is \(O(s(1+s)^2)\), since the normalizing lost geometric mass is \(o(1)\) and the raw third moment of an untruncated geometric has that bound.

We need a uniform local bound on sums of \(m\ge n/4\) iid such variables when \(L\ge n/2\), shifts allowed. If \(q\le1/2\), the masses at 0 and 1 are at least \(1/2\) and \(q/2\), so symmetrizing the characteristic function \(\phi\) gives \(1-|\phi(t)|^2\ge c q t^2\) on \([-\pi,\pi]\). Then \(v\asymp q\) and \(nq\asymp r\to\infty\). If \(q\ge1/2\), the law has a fixed positive uniform-mixture weight on the first \(J=\lceil(1-q)^{-1}\rceil\) integers, since \(J=o(n)\) and \(q^{J-1}\) is uniformly bounded below. For a uniform law there,
\[
 1-|\phi_{\rm unif}(t)|\ge c\min(J^2t^2,1),\qquad |t|\le\pi .
\]
For \(J|t|\le\pi\) use the second moment of the difference of two uniforms and \(1-\cos x\gtrsim x^2\) on \([-\pi,\pi]\). For \(\pi\le J|t|\le 2\pi\) the geometric-sum denominator \(J|\sin(t/2)|\ge J\sin(\pi/(2J))\ge\sqrt2\); beyond that it is at least \(J|t|/\pi\). Thus the mixture has the indicated bound with a smaller constant; now \(J^2\asymp v\). Fourier integration shows that every atom of the \(m\)-sum has mass \(O((nv)^{-1/2})\); the bound follows in the second case by integrating \(\exp[-cm\min(J^2t^2,1)]\), with \(J=o(n)\). For \(L=n,m=n\), the exact centered mass at \(r\) is equivalent to \((2\pi n\sigma_{n,r}^2)^{-1/2}\): rescale by \(\sigma_{n,r}\sqrt n\) and expand the centered characteristic function at order 2, using \(s(1+s)^2/(\sqrt n v^{3/2})=O((nq)^{-1/2})\to0\), and use the same outer bounds for domination. These estimates also hold for the untruncated geometric when its mean is \(r/n\), by the identical proofs.

Let \(Y_1,\ldots,Y_n\) have the matched truncated law and \(\sum_iY_i=S\). For \(\ell\le n/2\), the mass below \(\ell\) is concave as a function of its integer endpoint, since the masses decrease. The mass below \(\lfloor n/2\rfloor\) tends to 1, so \(EC_\ell\ge (2-o(1))\ell\). For each fixed \(\ell\) this mean tends to infinity since \(n(1-q)\to\infty\). Binomial Chernoff bounds give \(\Pr(C_\ell<\ell)\le e^{-c\ell}\), with convergence to zero at each fixed \(\ell\). On the failure event reveal precisely the labels and values of the samples below \(\ell\). There remain at least \(n/2\) independent truncated geometric variables on a shifted interval of length \(n-\ell\ge n/2\). The preceding local upper bound and the central lower bound for \(\Pr(S=r)\) show that conditioning on \(S=r\) increases the probability of this failure by at most a constant factor. The summable bound therefore makes the conditional probability of any early-side failure tend to zero.

For a late cut let \(h=n-\ell\le n/2\). The count \(D_h\) in the top \(h\) bins has mean at most \(\varepsilon_n h\) with \(\varepsilon_n=n\Pr(Y=\lfloor n/2\rfloor)\to0\) from \(n(1-q)\to\infty\). Failure requires \(D_h>h\), with probability at most \((e\varepsilon_n)^h\). If \(h<D_h\le3n/4\), reveal precisely the top-bin samples and apply the same maximum-atom comparison to the remaining at least \(n/4\) samples on the lower interval of length \(n-h\ge n/2\). If \(D_h>3n/4\), its exponentially small bound is still negligible after division by \(\Pr(S=r)\), whose reciprocal is \(O(n^{3/2})\). Sum over the at most \(n\) late cuts. Thus \(\Pr(\mathsf P\mid S=r)\to1\), with no loss depending on where \(r=o(n^2)\) lies. This proves (1), and the centered mass of \(S\) gives (2) because all bounded compositions of that sum have the same weight. Bounded \(r\), including zero, is already covered by the exact small-deficit formula.

## 2. Comparing the bounded and unrestricted saddles

Let \(x_0=\log q_0\) be the unrestricted saddle and \(x_1=\log q\) the bounded one. Set \(\mu=r/n\) and \(v_0=q_0/(1-q_0)^2\). For \(x<0\), the two real saddle actions per summand are
\[
 P(x)=-\log(1-e^x)-\mu x,\qquad P_T(x)=P(x)+\log(1-e^{nx}).
\]
At \(x_0\), \(P'(x_0)=0\), \(P_T'(x_0)=-n q_0^n/(1-q_0^n)<0\). Put \(z_0=q_0^n\). Because \(n(1-q_0)\to\infty\),
\[
 n^2 z_0/v_0=n^2(1-q_0)^2q_0^{n-1}=o(1).
\]
On \(x_0\le x\le x_0+2n z_0/v_0\), one has \(e^{nx}=z_0(1+o(1))\), \(P''(x)=v_0(1+o(1))\) (the perturbation of \(1-q_0\) is relative \(o(1)\)), and the magnitude of the correction \(n^2 e^{nx}/(1-e^{nx})^2\) is \(o(v_0)\). This interval remains strictly in \(x<0\). Hence \(P_T''(x)=v_0(1+o(1))\), and \(P_T'\) crosses zero in that interval. Taylor's estimate gives
\[
 \begin{split}
 n(P_T(x_1)-P(x_0))
 &= n\log(1-z_0)+O(n^3 z_0^2/v_0)\\
 &=-n z_0(1+o(1)).
 \end{split}
\]
The two saddle variances have ratio tending to 1. Dividing the two local equivalents for the bounded and unrestricted sums, and using (1), yields (3).

If \(n^2/r=\log n+O(1)\), then \(\log(nq_0^n)=\log n-n\log(1+n/r)=\log n-n^2/r+o(1)\). For divergence to either side the same conclusion about \(\lambda_n=nq_0^n\) tending to \(0\) or \(\infty\) follows by monotonicity in \(r\), comparing against each fixed finite \(x\) in the critical family. This yields the stated limits. In the critical regime this cutoff is also the elementary Poisson extreme law for unrestricted weak compositions: the \(j\)-th factorial moment of the number of coordinates at least \(n\) is \((n)_j A_{n,r-jn}/A_{n,r}\), tending to \(e^{-jx}\) for each fixed \(j\). The new transfer is that the entire parking ballot, beyond this hard cap, is asymptotically invisible under the exact-sum conditioning.

## 3. Prior scope

Classical weak-composition/spacing maxima, such as the continuous random-division analogues in [Holst, 1980](https://doi.org/10.2307/3213031), are not a novelty claim. [Stepanov's 1970 connectedness equivalent](https://doi.org/10.1137/1115004), via the Mallows–Riordan identity, already supplies the unconditioned tilted parking probability including diverging positive tilt; it does not supply the exact-sum survival used in (1). The companion quadratic-interior theorem has nontrivial left/right ballot factors when \(r/n^2\) stays in a compact subset of \((0,1/2)\); its constants tend to 1 at the upper-inversion boundary, but that compact theorem alone does not justify the present moving endpoint. Focused searches on the near-maximal tree-inversion coefficients, parking exact-sum tails, and the truncation crossover did not locate the present equivalents. We do not assert all-range asymptotics.
