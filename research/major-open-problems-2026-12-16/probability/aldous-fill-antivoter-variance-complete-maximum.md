# The complete graph uniquely maximizes stationary antivoter variance

**Theorem.** Let \(G\) be any connected simple \(r\)-regular graph on \(n\ge2\) vertices. In the stationary antivoter model, let \(S=\sum_i \eta_i\), where each \(\eta_i\) is \(\pm1\). Then
\[
   \operatorname{Var}S\ \le\ \frac{n(n-2)}{2n-3},
\]
with equality precisely when \(G=K_n\). In fact the deficit is at least
\[
      \frac{n(n-1)(n-1-r)}{r(2n-3)^2}.                         \tag{1}
\]
This answers the unnumbered open question immediately after Proposition 14.22 in [Aldous–Fill, §14.4.1](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html), chapter dated March 10, 1994; the neighbouring numbered Problem 14.25 concerns a normal approximation and is different. Aldous–Fill already give the complete-graph value and the universal bound \(n/2\). Here the comparison holds for every stationary law, without any irreducibility assumption on the spin process itself.

## 1. Stationary hitting-time transform at fixed entrance mass

Let \(P\) be a finite irreducible reversible transition matrix with stationary law \(\pi\), let \(D\) be a nonempty proper subset, and let \(T\) be its hitting time including zero. Put
\[
 a=\pi(D),\qquad
 h(x)=P(x,D)\ \ (x\notin D),\qquad
 b=\mathbb E_{\pi|D^c}h.
\]
Let \(L\) be zero with probability \(a\) and geometric on \(1,2,\dots\) with parameter \(b\) otherwise. For every real \(z\in[-1,1)\), with \(0^0=1\), one has
\[
  \mathbb E_\pi z^T\ \le\ \mathbb E z^L
       =a+(1-a)\frac{z b}{1-z(1-b)}.                            \tag{2}
\]
For \(z\ne0\), equality holds exactly when \(h\) is constant on \(D^c\). The gap obeys
\[
 \mathbb E z^L-\mathbb E_\pi z^T
 \ \ge\ \frac{(1-a)(1-z) z^2\operatorname{Var}_{\pi|D^c}h}
              {(1+|z|)\,[1-z(1-b)]^2}.                        \tag{3}
\]

For the variational proof, set \(f(x)=\mathbb E_x z^T\). Then \(f=1\) on \(D\) and \((I-zP)f=0\) on \(D^c\), by the first step. Reversibility gives \(I-zP\succeq0\) in \(L^2(\pi)\); for every competing function \(g=1\) on \(D\),
\[
 \langle g,(I-zP)g\rangle_\pi
  =\langle f,(I-zP)f\rangle_\pi+\langle g-f,(I-zP)(g-f)\rangle_\pi.
\]
The cross term is zero by the boundary equation. Furthermore
\[
 \langle f,(I-zP)f\rangle_\pi
   =\langle 1,(I-zP)f\rangle_\pi=(1-z)\,\mathbb E_\pi z^T.
\]
Use a trial function taking the constant \(c\) off \(D\). Write \(q=(1-a)b\) for the stationary one-step flow into (or out of) \(D\). Its energy is
\[
 (1-z)a+zq-2zq\,c+\bigl((1-z)(1-a)+zq\bigr)c^2 .
\]
The quadratic coefficient is positive because \(0<b\le1\) and \(z\in[-1,1)\). Its minimizing \(c\) is \(zb/[1-z(1-b)]\), which gives (2). In particular this is also the answer for the two-state reversible chain obtained by lumping \(D,D^c\) in the mean, whether or not they were actually lumpable. If equality holds, \(g-f\) has zero quadratic form and hence lies in the kernel of \(I-zP\), so \((I-zP)g=0\) on the complement. There the equation is \((1-z)c-z(1-c)h(x)=0\); for \(z\ne0\), \(c\ne1\), so \(h\) is constant. Conversely, constant entrance gives a geometric law off \(D\).

For (3), let \(Q=P|_{D^c\times D^c}\), with \(L^2(\pi|D^c)\) inner product. It is self-adjoint, with spectral radius less than one (from every state outside the target there is a uniformly positive probability of hitting it within a common finite number of steps). Write \(\mu\) for its spectral probability measure at the unit vector \(1\). The stationary-conditional survival sequence is \(\langle1,Q^k1\rangle=\int\lambda^k\,d\mu\), and
\[
 \mathbb E[z^T\mid X_0\notin D]
   =1-(1-z)\int \frac{1}{1-z\lambda}\,d\mu.
\]
The mean \(m=\int\lambda\,d\mu=1-b\), and the variance equals \(\operatorname{Var}_{\pi|D^c}h\), since \(Q1=1-h\). Subtract the geometric answer and use the exact identity
\[
 \frac{1}{1-z\lambda}
 -\frac{1}{1-zm}
 -\frac{z(\lambda-m)}{(1-zm)^2}
   =\frac{z^2(\lambda-m)^2}{(1-zm)^2(1-z\lambda)}.
\]
Integrating and using \(1-z\lambda\le1+|z|\) proves (3). These are comparisons of transforms, not stochastic domination, and the killed spectral representation is standard; the use of negative discounts includes the parity needed below.

## 2. Application to the antivoter problem

For a reversible walk matrix \(P\) on the graph, write \(C_{ij}=\mathbb E\eta_i\eta_j\). At stationarity, the off-diagonal product generator gives
\[
 C_{ij}
   =-\tfrac12\sum_k(P_{ik}C_{kj}+P_{jk}C_{ik}) \quad (i\ne j),
 \qquad C_{ii}=1.
\]
This is exactly the first-step equation for \(\mathbb E_{i,j}(-1)^T\), where the two-coordinate chain moves a uniformly selected coordinate at each step according to \(P\) and \(T\) is the first visit to the diagonal. The solution is unique: the pair chain is irreducible, hence its killed matrix on the off-diagonal has spectral radius below one. This is also Aldous–Fill's stated parity duality. The spin generator applied to the weighted magnetization \(\sum_i\pi_i\eta_i\) is minus twice that magnetization, so its stationary mean is zero; in the regular case this gives \(\mathbb E S=0\). Consequently \(\operatorname{Var}S/n^2=\mathbb E_{\pi\otimes\pi}(-1)^T\) for the regular graph.

In the regular graph the diagonal has stationary mass \(a=1/n\). For \(i\ne j\) the one-step meeting chance is \(h(i,j)=P_{ij}\), namely \(1/r\) on adjacent ordered pairs and zero otherwise. Its conditional mean is \(b=1/(n-1)\), independent of \(r\), and its conditional variance is
\[
 \operatorname{Var}h=\frac1{r(n-1)}-\frac1{(n-1)^2}
   =\frac{n-1-r}{r(n-1)^2}.
\]
Apply (2) and (3) at \(z=-1\), multiplying by \(n^2\). The transformed geometric comparison equals \(n(n-2)/(2n-3)\), giving the theorem and (1). Equality in (2) holds if and only if \(h(i,j)\) is constant off the diagonal, which here is equivalent to \(G=K_n\). The degenerate \(n=2\) case is \(K_2\), variance zero, also directly included.

The same calculation gives a weighted statement: for any finite irreducible reversible loopless \(P\) with stationary law \(\pi\), the variance of \(\sum_i\pi_i\eta_i\) is at most
\[
        a(1-2a)/(2-3a),\qquad a=\sum_i\pi_i^2 .
\]
Here the meeting chain's diagonal flow out equals \(a\), so \(b=a/(1-a)\). Verbatim equality criterion (2) requires \(P_{ij}+P_{ji}\) constant for \(i\ne j\). In the loopless reversible case this also forces \(\pi\) uniform: reversibility gives \(P_{ij}=k\pi_j/(\pi_i+\pi_j)\), and the function \(\sum_j\pi_j/(t+\pi_j)\) is strictly decreasing in \(t>0\); applying row sums at each \(t=\pi_i\) gives the same value \(1/k+1/2\). Thus equality again means the uniform complete walk.

**Priority check.** The author's §14.4.1 explicitly poses the maximum question after proving the weaker \(n/2\) upper bound. Searches for the exact antivoter extremum, complete-graph variance comparison, and related later work (including Rinott–Rotar and translated Poisson / Stein approximation) did not locate an earlier exact general bound. Targeted direct code searches of Kiwi and solved-conjectures found no overlap. Do not confuse this with the classical killed spectral representation, isoperimetric optimization of ordinary hitting times, or the neighbouring normal approximation question.
