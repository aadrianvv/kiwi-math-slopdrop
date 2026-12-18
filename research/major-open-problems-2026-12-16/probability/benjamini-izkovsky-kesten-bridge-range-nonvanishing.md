# Nonvanishing and the sharp subsequential mean for the range of Markov bridges

**Research manuscript; independently checked within the project.** [Benjamini–Izkovsky–Kesten (2007), Open Problem 2, p. 8](https://arxiv.org/pdf/math/0605050#page=8) asks whether a transient walk on a Cayley graph or a simple walk on a vertex-transitive graph can have bridge range \(R_n/n\to0\) in probability. In the paper's stated symmetric setting [(1.5)–(1.6), p. 3](https://arxiv.org/pdf/math/0605050#page=3), the answer is **no**. In fact, in the common-first-return setting described below, the exact limsup of the bridge mean is the spectral-edge escape probability. There is a deterministic subsequence of admissible lengths attaining it in probability. No two-sided full-sequence limit is claimed. If the wording is instead read to permit nonsymmetric transient walks on recurrent Cayley graphs, the answer is **yes**: a biased nearest-neighbor walk on \(\mathbb Z\), when conditioned on return, is the simple symmetric bridge.

BIK's exact short-loop deletion identity [(2.22)](https://arxiv.org/pdf/math/0605050#page=17) is the starting point; their Theorems 1–3 give prior upper or two-sided laws under additional hypotheses. The known critical-transience theorem is [Woess (2000), Theorem 7.8](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=96), with the group predecessor credited there to Guivarc'h. The coefficient lower bound has a short proof using [Denisov–Foss–Korshunov (2008), Theorem 2](https://arxiv.org/pdf/math/0701920#page=2) on tails of randomly stopped sums; section 2 below gives a self-contained power-series proof. The new step is recognizing the logarithmic bridge-range coefficient and using the heavy-tail lower-limit principle at the spectral edge. [Tang (2021), Remark 5.9](https://arxiv.org/pdf/2106.03174v1#page=18) discusses a general two-sided law conditional on an additional middle-return estimate; that is neither used nor asserted here. Targeted searches did not locate the unconditional sharp subsequential law.

## 1. Exact expectation identity and statement

Let \(P\) be an irreducible countable-state Markov kernel with the same first-return law at every state. Start at a fixed \(o\), let \(u_n=P^n(o,o)\), let \(f_r\) be the first-return probabilities, and set
\[
 U(z)=\sum_{n\ge0}u_nz^n,\qquad
 F(z)=\sum_{r\ge1}f_rz^r,\qquad
 A(z)=\log U(z)=\sum_{k\ge1}F(z)^k/k .
\]
Here \(U=1/(1-F)\) by renewal at \(o\); the power series for \(A\) has nonnegative coefficients. Write \(\rho\in[1,\infty)\) for the radius of \(U\), \(E_n=\{X_n=o\}\), and \(R_n=|\{X_0,\ldots,X_{n-1}\}|\). Then
\[
 \limsup_{\substack{n\to\infty\\ u_n>0}}
       \mathbb E_o(R_n/n\mid E_n)=1-F(\rho)=\frac1{U(\rho)}
 \tag{1}
\]
with \(1/\infty=0\), and there is a deterministic subsequence \(n_j\) with \(u_{n_j}>0\) on which \(R_{n_j}/n_j\to1/U(\rho)\) in bridge probability. In particular \(R_n/n\to0\) in bridge probability along the full admissible sequence if and only if \(U(\rho)=\infty\).

For each \(i\le n-1\), the indicator that \(i\) is the last visit to its vertex in the range equals one minus the sum of indicators of first return to \(X_i\) at time \(i+r\), \(1\le r\le n-1-i\). For any such \(i,r\), multiply that return event by \(1_{E_n}\). Its probability is \(f_r u_{n-r}\): sum over \(X_i=x\) and delete the closed first-return segment at \(x\), leaving \(P^i P^{n-i-r}\). Therefore
\[
 \mathbb E_o[R_n;E_n]=nu_n-\sum_{r=1}^{n-1}(n-r)f_ru_{n-r}
   =[z^n]\,zU'(z)(1-F(z))=n[z^n]A(z).
 \tag{2}
\]
If \(u_n=0\), then \([z^n]A=0\), either by (2) or from the nonnegative expansion \(U=e^A\). Thus periodic gaps present no issue in any coefficient comparison.

## 2. A nonnegative-series coefficient principle

**Lemma.** Suppose \(A(z)=\sum_{n\ge1}a_nz^n\) has nonnegative coefficients and radius of convergence \(1\), with \(A(1)<\infty\). Write \(U=e^A=\sum_{n\ge0}u_nz^n\). Then
\[
 \limsup_{n\to\infty:u_n>0} a_n/u_n\ \ge\ 1/U(1).
 \tag{3}
\]

*Self-contained proof.* If not, fix \(0<c<1/U(1)\) with \(a_n\le c u_n\) for all \(n\ge N\), including the zero coefficients. Let \(p\) be the degree-\(<N\) Taylor truncation of \(A-cU\) at zero. The remainder \(A-cU-p\) has nonpositive coefficients, so
\[
 (A-cU)^{(k)}(r)\le p^{(k)}(r)\qquad (0\le r<1,\ k\ge1).
 \tag{4}
\]
Put \(b_k(r)=A^{(k)}(r)/k!\) and \(H_k(b_1,\ldots,b_{k-1})=[t^k]\big(\exp(\sum_{j=1}^{k-1}b_jt^j)-1-\sum_{j=1}^{k-1}b_jt^j\big)\); it is a polynomial with nonnegative coefficients. Taylor-expanding \(e^{A(r+t)}\) through order \(k\), (4) gives
\[
 (1-cU(r))b_k(r)\le cU(r) H_k(b_1(r),\ldots,b_{k-1}(r))+p^{(k)}(r)/k!.
 \tag{5}
\]
Since \(1-cU(r)\ge1-cU(1)>0\) and every polynomial derivative on the right is bounded on \([0,1]\), induction from \(k=1\) shows \(b_k(1):=\lim_{r\uparrow1}b_k(r)<\infty\) for every \(k\). For \(k\ge N\) the polynomial derivative vanishes, leaving
\[
 b_k(1)\le C H_k(b_1(1),\ldots,b_{k-1}(1)),\qquad C=cU(1)/(1-cU(1)).
\]
Consider the analytic solution near \(t=0\), \(Y(0)=0\), of
\[
 Y(t)=\sum_{k=1}^{N-1}b_k(1)t^k+C(e^{Y(t)}-1-Y(t)).
\]
It exists by the analytic implicit function theorem (the derivative of the left minus the right in \(Y\) is \(1\) at zero). Its Taylor coefficients are recursively nonnegative and dominate \(b_k(1)\): for each order the nonlinear term depends only on smaller orders, and for \(k<N\) the displayed polynomial supplies the desired coefficient. Hence \(\sum_{k\ge1}b_k(1)t^k<\infty\) for small \(t>0\). But \(b_k(1)=\sum_{n\ge k}\binom nk a_n\) by monotone convergence. The binomial formula and Tonelli now give \(\sum_n a_n(1+t)^n<\infty\), contradicting the radius \(1\). This proves (3).

*Alternative proof from prior work.* The normalized generating function \(U(z)/U(1)=\exp(A(z)-A(1))\) is compound Poisson, with rate \(A(1)>0\) and jump masses \(a_n/A(1)\). Its jump law is heavy-tailed: the generating function has radius \(1\). Theorem 2 of Denisov–Foss–Korshunov gives \(\liminf_{m\to\infty}\left(\sum_{n>m}u_n\right)/\left(\sum_{n>m}a_n\right)=U(1)\), after inserting the mass normalizations. This is a **tail** theorem; it gives the required coefficient one-sided limsup because a strict eventual inequality \(a_n\le c u_n\) with \(c<1/U(1)\) carries over to the sums. It does not give local asymptotics of the ratio along every length.

## 3. Conclusion and precise original scope

If \(U(\rho)<\infty\), apply the lemma to \(A(\rho z)\) and \(U(\rho z)\). The series for \(A\) has radius exactly \(\rho\): for positive \(z<\rho\) the renewal identity gives \(F(z)<1\), hence convergence of \(A\), while a larger radius of \(A\) would give a larger radius of \(e^A=U\). Thus (2)–(3) give the lower bound in (1); normalization by \(\rho^n\) does not change coefficient ratios. The spectral-edge upper bound of the companion [Spectral-edge upper bounds for the range of Markov bridges](benjamini-izkovsky-kesten-bridge-range-upper.md) gives, for each \(\varepsilon>0\), exponentially vanishing probability of \(R_n/n>1-F(\rho)+\varepsilon\). Since \(0\le R_n/n\le1\), this yields the opposite bound on the limsup of its mean. If \(U(\rho)=\infty\), monotone limits in the renewal identity give \(F(\rho)=1\), and the same upper bound gives convergence to zero already.

For \(a=1/U(\rho)>0\), select admissible \(n_j\) with means tending to \(a\). The upper tail and boundedness imply \(\mathbb E((R_{n_j}/n_j-a)_+\mid E_{n_j})\to0\). Subtracting the means then gives \(\mathbb E((a-R_{n_j}/n_j)_+\mid E_{n_j})\to0\), proving the asserted convergence in probability along this subsequence. In particular **any** full-sequence limit in bridge probability must be \(a\), since it has this deterministic subsequential limit.

Finally, Woess's Theorem 7.8 states that critical recurrence of a quasi-transitive \((X,P)\) implies recurrence of simple random walk on \(X\), with no unimodularity assumption. For original simple random walks on vertex-transitive graphs this rules out \(U(\rho)=\infty\) whenever the given walk is transient. In the original symmetric Cayley case, the given weights on the finitely many generator types are strictly positive; their conductances and those of simple random walk on the same Cayley graph are comparable above and below. Hence simple recurrence implies weighted recurrence by Dirichlet energy comparison (also [Woess, Proposition 3.20](https://math.bme.hu/~gabor/oktatas/SztoM/Woess.RWonInfinGrGp.pdf#page=47)). This supplies the same critical transience under the original transient-walk hypothesis. If one drops symmetry, take on \(\mathbb Z\) right-jump probability \(p\ne 1/2\), \(0<p<1\). Every returning \(2n\)-step path has probability \(p^n(1-p)^n\), so its conditional bridge law is symmetric and the normalized range tends to zero; the walk itself is transient. This example is outside (1.5).
