# Exact solvability criterion for Voros–Avila phase quantization

**Research manuscript, 17 December 2026. The proof passed an independent adversarial audit; literature priority remains provisional.**

Fix \(0<\alpha<\pi\), write \(\beta=\pi-\alpha\), and define
\[
  \psi(v)=\arg(1-e^{-i\alpha}v)\quad (v\ge0),\qquad \psi(0)=0.
\]
Use the continuous branch with range \([0,\beta)\). For positive sequences \(X=(X_i)_{i\ge1}\) with \(\sum_i X_i^{-1}<\infty\), put
\[
     A_X(r)=\sum_{j\ge1}\psi(r/X_j),\qquad r\ge0 .
\]
This is continuous, strictly increasing and maps \([0,\infty)\) onto itself. The target sequence \(Q=(Q_i)\) is indexed by the same labels; it need not be increasing. Let \(L>\beta\) and assume \(Q_i=Li+O(1)\).

**Theorem.** A positive reciprocal-summable sequence \(X\) satisfies
\[
                          A_X(X_i)=Q_i\qquad(i\ge1)          \tag{Q}
\]
if and only if
\[
                  \sum_{i\in S} Q_i>\frac{\beta}{2}|S|^2
             \quad\text{for every nonempty finite }S
                     \subset\{1,2,\ldots\}.                \tag{G}
\]
For increasing targets it is enough to check all initial intervals; in any case only finitely many subset sizes need testing, and within a size only the smallest possible target sum matters. The solution, if it exists, is unique up to common positive dilation. Its counting function and its individual labels satisfy
\[
  N_X(r)=C r^\rho+O(1),\qquad
  X_i=(i/C)^{1/\rho}+O(i^{1/\rho-1}),\qquad C>0,               \tag{A}
\]
where \(\rho\in(0,1)\) is the unique solution of
\[
                  I(\rho)=L,\qquad
                  I(v)=\frac{\pi\sin(\beta v)}{\sin(\pi v)},
                  \quad I(0)=\beta .                        \tag{I}
\]
No tail growth condition is assumed on a solution. If \(L<\beta\) and \(Q_i=Li+O(1)\), no solution exists, by applying (G) to large prefixes. The critical slope \(L=\beta\) is treated for existence in the [critical-slope companion](voros-avila-critical-slope.md).

**Prior and exact distinction.** In [A. Avila, *Convergence of an exact quantization scheme* (2003 preprint, Comm. Math. Phys. 249 (2004), 305–318)](https://arxiv.org/abs/math/0306218), [author PDF](https://webusers.imj-prg.fr/~artur.avila/exactquantization.pdf), use Avila's \(\theta=\beta\) and normalized targets \(Q_i^{\mathrm{Av}}=Q_i/\pi\), so the case \(L=\pi\) is his operator \(T_{\theta,Q^{\mathrm{Av}}}\). His sufficient initial gate (2.2) is the pointwise condition \(Q_i^{\mathrm{Av}}>(i-\tfrac12)\theta/\pi\); (2.3) records a strict prefix necessary condition and explicitly leaves room for a weaker sufficient condition. His Theorem 2.1 gives existence and uniqueness within the specified leading power class and further convergence results. The new conclusions here are that the subset (prefix for ordered targets) inequalities themselves are necessary **and sufficient**, and every solution in the natural domain automatically has the matching power-law tail. These are fixed-point results, not extensions of Avila's iterative rate and stability conclusions outside his spaces. Both existence and the automatic tail here also apply to arbitrary \(L>\beta\). The cubic special angle companion on the Sibuya–Cameron entire equation is distinct: that proof has to derive the exact quantized phase from the entire equation.

For an explicit distinction from the old sufficient gate, take \(\beta=\pi/2\), \(L=\pi\), normalized \(Q_1/\pi=.4\), \(Q_2/\pi=.7\), \(Q_k/\pi=k\) for \(k\ge3\). All subset inequalities hold (the smallest pair sum is \(1.1>1\), and later prefixes are more than sufficient), but \(Q_2/\pi=.7<.75=(2-\tfrac12)\beta/\pi\). Thus the criterion is not simply a restatement of the published sufficient assumptions.

## 1. Phase algebra and the necessary cut condition

We have
\[
 \psi'(v)=\frac{\sin\alpha}{1-2v\cos\alpha+v^2}>0,
 \qquad
 \psi(v)+\psi(1/v)=\beta\quad(v>0).
\tag{1}
\]
The second equality follows by differentiating the sum and testing \(v=1\), where the phase is \(\beta/2\). The initial slope in the first identity makes \(A_X(r)\) finite and locally uniformly convergent; its limit as \(r\to\infty\) is infinite, since every summand tends to \(\beta>0\). For a finite subset \(S\), each unordered internal pair contributes \(\beta\) to \(\sum_{i\in S} A_X(X_i)\), each diagonal term contributes \(\beta/2\), and all terms from indices outside \(S\) are positive. This proves (G). It also shows \(Q_i>0\). Writing \(|Q_i-Li|\le B\), any size-\(m\) subset has sum at least \(Lm(m+1)/2-Bm\); hence at \(L>\beta\) large sizes do not need testing. For a fixed size, a minimum is attained because \(Q_i\to\infty\).

## 2. A finite packet with strict slack

Suppose \(m\ge1\) and given \(Q_1,\ldots,Q_m\) satisfy (G) for their nonempty subsets. We can choose \(\epsilon>0\) so all these strict inequalities persist after subtracting \(\epsilon\) from each target. Choose a cap \(c\) such that
\[
    q_i=\min\{Q_i-\epsilon,c\},\qquad
    \sum_{i=1}^{m} q_i=\beta m^2/2.
\tag{2}
\]
This is possible by continuity of the sum in \(c\), since the original uncapped sum after subtraction is strictly above the desired one. In increasing order of the \(Q_i\), the prefix sums of \(q_i\) strictly exceed \(\beta k^2/2\) for \(1\le k<m\). For prefixes before the cap starts this is the initial subset inequality. After the cap it follows from the linear interpolation between the last uncapped prefix and the endpoint \((m,\beta m^2/2)\), since the parabola is strictly convex; if all entries are capped, start with \((0,0)\). Equalities at the cap cause no difficulty since their contribution is identical under either convention. Thus every nonempty proper subset has sum strictly above its parabola bound.

There exist real \(x_1,\ldots,x_m\) for which the finite phase vector is exactly \(q\):
\[
        \sum_{j=1}^m \psi(e^{x_i-x_j})=q_i .
\tag{3}
\]
For \(m=1\) this holds with \(x_1=0\). In general, put
\[
 h(t)=\int_0^t\bigl[\psi(e^u)-\beta/2\bigr]\,du .
\]
By (1), this is even and strictly convex, and differs from \((\beta/2)|t|\) by a bounded amount, using the exponential tail of \(\psi(e^u)-\beta\) at \(+\infty\). On \(\sum_i x_i=0\), minimize
\[
        \sum_{i<j} h(x_i-x_j)-\sum_i(q_i-m\beta/2)x_i .
\tag{4}
\]
To see coercivity, sort the \(x_i\); for \(1\le k<m\) let \(S_k\) be the indices of its smallest \(k\) coordinates and \(\Delta_k\) the gap to the next coordinate. After replacing \(h(t)\) by \((\beta/2)|t|\), the expression in (4) is exactly
\[
          \sum_{k=1}^{m-1}\bigl(q(S_k)-\beta k^2/2\bigr)\Delta_k .
\tag{5}
\]
Indeed the pair term contributes \((\beta/2)k(m-k)\Delta_k\) per gap, and the negative linear term contributes \([q(S_k)-m\beta k/2]\Delta_k\) since the linear coefficients sum to zero. All coefficients in (5) are bounded below strictly over the finitely many proper nonempty subsets; the range \(\sum_k\Delta_k\) tends to infinity along unbounded sequences in the hyperplane. This proves coercivity of (4). It is strictly convex on that hyperplane because pair differences distinguish points modulo common translations. At its minimizer the gradient is zero: its normal component is zero by translation invariance (the linear coefficients sum to zero), as is its tangential component by optimality. Its coordinate equations are precisely (3).

## 3. Global sub- and supersolutions

The phase has \(-d\psi(1/t)/dt=k(t)\), where \(k(t)=\sin\alpha/(1-2t\cos\alpha+t^2)\). The Mellin integral \(\int_0^\infty t^v k(t)\,dt=I(v)\) follows by partial fractions and Euler's beta integral for \(-1<v<0\), then by \(t\mapsto1/t\) for \(0<v<1\). This integral is even, strictly convex and diverges as \(v\uparrow1\), so with \(L>\beta=I(0)\) it defines the unique \(\rho\in(0,1)\) asserted above.

Write \(P_j=j^{1/\rho}\) for the comparison sequence. The function \(g(t)=\psi(t^{-1/\rho})\) is decreasing, has limit \(\beta\) at zero, and integral \(L\), since integrating \(\int_{t^{1/\rho}}^\infty k(y)\,dy\) over \(t>0\) gives \(\int_0^\infty y^\rho k(y)\,dy=I(\rho)\). Comparing the right and left Riemann sums gives
\[
                  Lk-\beta\le A_P(P_k)\le Lk .
\tag{6}
\]
For a large integer \(D\) the sequence \(Y_i=P_{i+D}\), deleting the first \(D\) terms, satisfies \(A_Y(Y_i)\ge L(i+D)-\beta-\beta D\ge Q_i\) for every \(i\). This is a supersolution.

Choose a large integer \(m\) such that \(m(L-\beta)\ge B\), and use the finite packet of §2 on the first \(m\) targets. Define \(Z_{m+k}=P_k\) for \(k\ge1\), and \(Z_i=\eta e^{x_i}\) for \(i\le m\). For the later coordinates, any contributions from the first \(m\) terms total at most \(\beta m\), so \(A_Z(Z_{m+k})\le Lk+\beta m\le Q_{m+k}\). For each early coordinate the other early points contribute exactly \(q_i<Q_i\). Its whole tail contribution tends to zero as \(\eta\downarrow0\), by the initial linear bound on \(\psi\) and \(\sum P_k^{-1}<\infty\). Thus \(\eta\) can be chosen to give \(A_Z(Z_i)\le Q_i\) everywhere. This is a subsolution. Scale \(Y\) by a common large enough constant to put \(Z\le Y\) coordinatewise (the ratios of their explicit tails tend to one); common dilations preserve all diagonal phase values.

For any sequence \(W\) in the order interval \(Z\le W\le Y\), define \(T(W)_i=A_W^{-1}(Q_i)\); all targets are positive and the reciprocal sum of \(W\) is bounded by that of \(Z\). This operator is coordinatewise order preserving since increasing any \(W_j\) decreases \(A_W\). The two phase inequalities give \(Z\le T(Z)\) and \(T(Y)\le Y\). Iteration from \(Z\) is therefore increasing and bounded by \(Y\), hence converges coordinatewise to a positive sequence \(X\) with reciprocal-summability. In \(A_{T^n Z}((T^{n+1}Z)_i)=Q_i\), passage to the limit follows from \((T^{n+1}Z)_i\le Y_i\), all denominators at least \(Z_j\), and convergence of \(\sum_j\psi(Y_i/Z_j)\). This yields (Q), proving sufficiency without using Avila's original existence theorem.

## 4. Every fixed point has the leading tail; dilation is the only freedom

For an arbitrary fixed point in the full reciprocal-summable domain (without any ordering assumption), \(X_i\le r\) exactly when \(Q_i\le A_X(r)\). Thus \(|N_X(r)-A_X(r)/L|\le 1+B/L\) for all \(r\), by comparing the labels \(i\) with \((A_X(r)\pm B)/L\). The same Stieltjes/Tonelli integration gives \(A_X(r)=\int_0^\infty N_X(rt)k(t)\,dt\). Put \(F(s)=e^{-\rho s}N_X(e^s)\), \(R(s)=e^{-\rho s}[N_X(e^s)-A_X(e^s)/L]\) and define
\[
       K(u)=L^{-1}e^{(1+\rho)u} k(e^u),\qquad
       P F(s)=\int F(s+u)K(u)\,du.
\]
Then \(F=PF+R\) and \(K\) is a positive probability density on the whole line. Its moment at \(b\) is \(I(\rho+b)/L\) when \(|\rho+b|<1\), infinite otherwise. The only real harmonic exponents are \(0,-2\rho\). The moment of \(K\) at \(-\rho\) is \(\beta/L<1\). We have \(|R(s)|\le D_0 e^{-\rho s}\) globally, with \(D_0=1+B/L\); at \(-\infty\) we improve to \(O(e^{(1-\rho)s})\), since \(N_X(e^s)=0\) eventually and \(A_X(e^s)=O(e^s)\).

Let \(S_n\), \(S_0=0\), have independent increments with density \(K\). From an arbitrary start, the expected visit count in any unit interval is at most \(\sum_{n\ge0}\Pr(S_n\le1)\le e^\rho/(1-\beta/L)\), by first entrance and the moment at \(-\rho\). The summable unit-interval envelope of \(R\) therefore makes \(G(s)=\sum_{n\ge0}\mathbb E R(s+S_n)\) bounded and absolutely convergent, with \(G=R+PG\). Its pointwise absolute bound is \(D_0e^{-\rho s}/(1-\beta/L)\). Now \(H=F-G+\|G\|_\infty\) is nonnegative, locally integrable and \(PH=H\). By [Deny's convolution theorem, Thm. 3 and §6](https://numdam.org/item/SBCD_1959-1960__4__A5_0.pdf), applied to the positive Radon measure \(H(s)\,ds\) and the reflected law \(K\), it must be a nonnegative linear combination of \(1,e^{-2\rho s}\). The representation holds pointwise by absolute continuity of the kernel and \(PH=H\). Boundedness at \(-\infty\) (there \(F=0\) and \(G\) is bounded) excludes the exponential term. Hence \(F=C+G\). The constant \(C\) is positive, since otherwise the count would be bounded at \(+\infty\). The pointwise bound on \(G\) gives (A), using \(A_X(X_i)/L=Q_i/L=i+O(1)\) in the final extraction of the label asymptotic.

Finally let \(X,\widetilde X\) be two solutions for the same \(Q\). Scale one so \(X_i/\widetilde X_i\to1\), by (A). If their log differences do not all vanish, exchange the sequences if necessary so the supremum of the log differences is positive; it is attained at a finite index \(k\). Then \(X_k/X_j\ge\widetilde X_k/\widetilde X_j\) for all \(j\), with at least one strict inequality because these log differences tend to zero. The strictly increasing phase kernel implies \(A_X(X_k)>A_{\widetilde X}(\widetilde X_k)\), contradicting their common target \(Q_k\). This proves uniqueness up to dilation.

## Literature boundary

The cited equation (2.3) already gives the necessity of the prefix test, and Avila proves weak strict comparison in the matched tail class. Novelty to check is the constructive sufficiency of the cut inequalities for arbitrary target sequences and the automatic tail result for all fixed points, not positivity, scaling equivariance, or convergence conditional on leading spectral asymptotics. Targeted searches for later exact quantization fixed-point classifications and the necessary-and-sufficient prefix condition found no exact overlap, literature priority remains provisional.
