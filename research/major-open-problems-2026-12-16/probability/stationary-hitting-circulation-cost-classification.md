# Exactly which stationary hitting-time costs always improve under circulation?

**Setting.** A finite irreducible Markov chain has positive stationary distribution \(\pi\). Its reversible part \(Q\) is self-adjoint in \(L^2(\pi)\), and a circulation \(K\) is skew-adjoint there and satisfies \(K\mathbf1=0\). Consider transition matrices or generators \(Q+\theta K\) for \(-1\le\theta\le1\) when they are valid and irreducible. Start at \(\pi\) and hit any nonempty proper target \(A\), with hitting time \(T_\theta\) including time zero. We say a cost is **universal** when \(\mathbb E_\pi f(T_\theta)\) never increases as \(|\theta|\) increases, in every such family and for every such target.

The completion, limiting arguments and moment characterizations below have been independently checked.

**Prior.** [Huang–Mao (2017)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-some-mixing-times-for-nonreversible-finite-markov-chains/CDAFF2D0FD19E5AF3BC4EF585F128819) and [Huang–Mao (2018)](https://doi.org/10.1016/j.jmaa.2018.08.036) already solve Aldous–Fill 9.22 and give the expected-time and positive-discount Laplace comparisons (see [slides pp. 21–23](https://math0.bnu.edu.cn/probab/Workshop2018/Lectures/July%2016-afternoon/6-Huang.pdf#page=21)). The skew-resolvent identity below is also classical. The new claim here is an exact characterization, including necessity over actual finite chains, not the known positive-discount comparison.

**Theorem A (continuous time).** Let \(f\in C^1([0,\infty))\) and suppose that for every \(\eta>0\), \(|f'(t)|\le C_\eta e^{\eta t}\). Then \(f\) is universal if and only if \(f'\) is completely monotone on \((0,\infty)\), equivalently \(f\) is a constant plus a Bernstein function. In particular known Laplace tests and their nonnegative mixtures exhaust the universal class under this regularity assumption.

**Theorem B (discrete time).** Let \(f:\mathbb Z_{\ge0}\to\mathbb R\) have subexponential increments, that is, for every \(R>1\), \(|f(n+1)-f(n)|\le C_R R^n\). Then \(f\) is universal if and only if there is a finite positive measure \(\sigma\) on \([-1,1]\) such that
\[
 f(n+3)-f(n+2)=\int_{[-1,1]}r^n\,\sigma(dr)\qquad(n\ge0).
 \tag{1}
\]
The two initial differences \(f(1)-f(0)\) and \(f(2)-f(1)\) are unrestricted. Thus discrete tests can include negative discounts. For example, greater circulation can never increase \(\mathbb P_\pi(T_\theta\text{ is odd})\), even though this is not a monotone test of time.

## 1. Killed resolvents and sufficiency

Conjugate by \(\operatorname{diag}(\sqrt\pi)\), so the reversible and circulation parts become symmetric and skew-symmetric real matrices, respectively. On \(B=A^c\), the starting/ending vector for stationary survival is \(w=(\sqrt{\pi_i})_{i\in B}\). Subscripts \(B\) mean principal submatrices of the conjugated matrices. For any positive definite symmetric \(S\) and skew \(K_0\),
\[
 \operatorname{Sym}(S-\theta K_0)^{-1}
 = S^{-1/2}\big(I+\theta^2 (S^{-1/2}K_0S^{-1/2})^*
                                   (S^{-1/2}K_0S^{-1/2})\big)^{-1}S^{-1/2}.
 \tag{2}
\]
To see this, average the two inverse signs after conjugating by \(S^{-1/2}\). The symmetric part decreases in positive-semidefinite order with \(|\theta|\). This is, e.g., [Duncan–Lelièvre–Pavliotis, Lemma 3](https://doi.org/10.1007/s10955-016-1491-2).

In continuous time \(F_\theta(t)=\mathbb P_\pi(T_\theta>t)=w^T e^{t(Q_B+\theta K_B)}w\), and its Laplace integral at discount \(r\ge0\) is the corresponding quadratic form with \(S=rI-Q_B\), \(K_0=K_B\). The matrix \(S\) is positive definite even at \(r=0\), since a zero value of the Dirichlet form after extension by zero on the target would force a constant function on the full irreducible reversible chain. Formula (2) recovers the known comparison of these Laplace integrals. By integration of \(f'\) against \(F_\theta(t)\), and the [Bernstein–Widder representation](https://doi.org/10.1515/9781400876457-005) of a completely monotone function as a positive Laplace mixture, Theorem A's stated condition suffices. Exponential hitting tails for each finite irreducible chain ensure integrability; the representation measure is finite since \(f'\) is continuous at zero.

In discrete time \(F_\theta(n)=w^T(Q_B+\theta K_B)^n w=\mathbb P_\pi(T_\theta>n)\). For every \(-1\le r\le1\), its (possibly signed-discount) sum is
\[
 \sum_{n\ge0}r^n F_\theta(n)= w^T(I-r Q_B-\theta r K_B)^{-1}w .
\]
The series is absolutely convergent at both endpoints: each finite irreducible chain hits \(A\) in some fixed block of steps with probability bounded below from every state, and the same assertion gives spectral radius \(<1\) for the corresponding killed kernel. In particular \(I-r Q_B\) is symmetric positive definite. Consequently (2) gives the comparison for all these \(r\), including negative \(r\). The terms \(F_\theta(0)\), \(F_\theta(1)\) do not depend on \(\theta\); therefore for two ordered amplitudes the survival difference \(h(n)\) has
\[
 \sum_{n\ge2}r^{n-2}h(n)\ge0,\quad -1\le r\le1
\]
by dividing by \(r^2\) and taking continuity at zero. Integrate in (1), and use
\(\mathbb E f(T)=f(0)+\sum_{n\ge0}(f(n+1)-f(n))F_\theta(n)\).
All sums and the integration may be interchanged by the subexponential growth assumption or the total absolute sum of the tails. This proves sufficiency in Theorem B. For \(f(n)=\mathbf1_{\{n\text{ odd}\}}\), the representing measure in (1) is \(\delta_{-1}\), proving the example.

## 2. Completion of killed blocks to genuine stationary chains

We will vary killed blocks on an arbitrary finite set \(B\) and use only a one-point target \(\{\ast\}\). Fix any vector \(w\) on \(B\) with positive coordinates and \(\|w\|^2<1/2\); set \(\omega=\sqrt{1-\|w\|^2}>0\). The full stationary distribution will have square-root vector \((w,\omega)\). On \(B\) choose a real skew matrix \(K_0\) and a symmetric zero-diagonal matrix \(J\) satisfying \(J_{ij}>|(K_0)_{ij}|\) for \(i\ne j\). The reversible killed block in conjugated coordinates is \(H_\epsilon=-D+\epsilon J\) in continuous time, where \(D=\operatorname{diag}(d_i)\), \(d_i>0\). In discrete time it is \(H_\epsilon=D+\epsilon J\), where \(0\le d_i<1\). The circulation block is \(\epsilon K_0\).

In continuous time, complete the reversible matrix by off-diagonal target column \(r=-H_\epsilon w/\omega\), its transpose as the row, and target diagonal \(-r^Tw/\omega\). In discrete time use \(r=(w-H_\epsilon w)/\omega\), its transpose as the row, and target diagonal \(1-r^T w/\omega\). This gives a symmetric matrix mapping \((w,\omega)\) to zero or to itself, respectively. Every coordinate of \(r\) is positive for sufficiently small \(\epsilon>0\). In discrete time at \(\epsilon=0\), \(r^Tw/\omega\le\|w\|^2/\omega^2<1\), so the target diagonal stays positive. Complete \(\epsilon K_0\) by target column \(k=-\epsilon K_0 w/\omega\), row \(-k^T\), and diagonal zero. The full skew matrix annihilates \((w,\omega)\) because \(w^TK_0w=0\). For any fixed \(w\), all allowed amplitudes \(|\theta|\le1\) keep the target rates strictly positive at sufficiently small \(\epsilon\), and the same is true of off-diagonal entries inside \(B\) by choice of \(J\). Conjugating back by the positive diagonal with entries \((w,\omega)\) yields genuine generators or stochastic matrices with the stated stationary distribution. In all applications below, \(\epsilon\to0\) is taken **before** any coordinate of \(w\) is sent to zero.

## 3. Continuous-time necessity

Suppose \(f\) is universal. For the families of Section 2 let \(h_\epsilon(t)\) be the stationary survival at \(\theta=0\) minus the survival at \(\theta=1\). The same scalar survival is even in \(\theta\), by adjoint symmetry. Duhamel expansion to second order proves that \(\epsilon^{-2}h_\epsilon(t)\to h_*(t)\), where
\[
 h_*(t)= -\!\int_{a+b+c=t;\,a,b,c\ge0}
       w^T e^{-aD}K_0e^{-bD}K_0e^{-cD}w\,da\,dc .
\]
For justification, the semigroup \(e^{t(H_\epsilon+\theta\epsilon K_0)}\) has norm at most \(e^{-\gamma t}\) uniformly in \(|\theta|\le1\) for small \(\epsilon\), where \(\gamma=\min_i d_i/2\). This follows by differentiating its squared vector norm, since the skew part has zero real quadratic form and \(H_\epsilon\le-\gamma I\). Two differentiations in \(\theta\) introduce \(\epsilon^2\) times a simplex integral bounded by \(C t^2 e^{-\gamma t}\); the first derivative at zero vanishes. Taylor's integral formula thus gives the same majorant for \(\epsilon^{-2}h_\epsilon\), and convergence follows from the second derivative integrand limit. Since \(|f'(t)|\le C_\eta e^{\eta t}\) with \(\eta<\gamma\), universality implies \(\int_0^\infty f'(t)h_*(t)\,dt\ge0\).

The Laplace transform of \(h_*\) at \(r\ge0\) is
\[
 \left\langle K_0(D+rI)^{-1}w,\,
             (D+rI)^{-1}K_0(D+rI)^{-1}w\right\rangle .
 \tag{3}
\]
Choose a hub \(0\in B\) and positive leaf weights \(w_i\), \(i\ge1\), with \(\sum_{i\ge1}w_i^2<1/2\), and let \(K_0\) be a star between hub and leaves with \((K_0)_{0i}=a_i/w_i\) for arbitrary real \(a_i\). Put \(g(t)=\sum_{i\ge1}a_i e^{-d_i t}\). The hub contributes \((r+d_0)^{-1}(\sum a_i/(r+d_i))^2\) to (3). The leaves contribute \(w_0^2(r+d_0)^{-2}\sum (a_i/w_i)^2/(r+d_i)\); each is a finite convolution of decaying exponentials and vanishes in the weighted integral as \(w_0\downarrow0\). Therefore
\[
 \int_0^\infty f'(t)\big(e^{-d_0\cdot}*g*g\big)(t)\,dt\ge0 .
\]
Multiply by \(d_0\) and take \(d_0\to\infty\), using \(d_0 e^{-d_0 u}\) as a one-sided approximate identity. Interchanging integrals and taking limits is justified by \(|f'(x+y+u)|\le C_\eta e^{\eta(x+y+u)}\) with \(\eta<\min_{i\ge1}d_i\), and the uniformly bounded integrals of \(e^{\eta u}\) against \(d_0 e^{-d_0 u}du\) for \(d_0\ge2\eta+1\) (or substituting \(v=d_0u\) and applying dominated convergence). We obtain
\[
 \int_0^\infty\!\int_0^\infty f'(x+y)g(x)g(y)\,dx\,dy\ge0
 \tag{4}
\]
for every finite real sum of decaying exponentials.

For fixed \(\eta>0\), the bilinear form in (4) is continuous on \(L^1(e^{\eta x}dx)\). Exponential polynomials are dense there: the isometry \(g(x)\mapsto z^{-\eta-1}g(-\log z)\), \(z=e^{-x}\), maps this weighted space to \(L^1(0,1)\) and sends the exponentials \(e^{-(\eta+1+j)x}\) to \(z^j\). By density of polynomials, (4) holds for all weighted \(L^1\) functions. Approximate a finite signed weighted sum of point masses at \(x_i>0\) by real sums of narrow normalized interval densities, to deduce that the matrix \([f'(x_i+x_j)]\) is positive semidefinite. Continuity extends to \(x_i\ge0\).

The exponential convexity theorem of [Bernstein–Widder, Widder 1941, Ch. VI, Theorem 21](https://doi.org/10.1515/9781400876457-007) now gives \(f'(t)=\int_{\mathbb R}e^{-rt}\,\nu(dr)\) with finite positive \(\nu\). (If the local form of the representation gives only a finite tilted measure, Fatou as \(t\downarrow0\) gives \(\nu(\mathbb R)\le f'(0)<\infty\). The normalization of the kernel using \(x+y\) instead of \((x+y)/2\) only rescales the arguments.) The subexponential bound rules out any mass on \((-\infty,0)\), since mass on \((-\infty,-a]\) would force growth at least \(e^{at}\). Thus the representation is a positive one-sided Laplace transform, as asserted in Theorem A.

## 4. Discrete-time necessity

Use the discrete families of Section 2. In \(H_\epsilon=D+\epsilon J\), the subblock has uniformly bounded norm strictly below one, as does \(H_\epsilon+\theta\epsilon K_0\) for small \(\epsilon\), since \(D\) does. In the stationary survival at time \(n\), the first derivative in \(\theta\) again vanishes at zero by adjoint symmetry; a second derivative has at most \(n(n-1)\) product terms of norm at most \(\epsilon^2\|K_0\|^2\rho^{n-2}\) for a fixed \(\rho<1\). Hence normalized survival loss is dominated by \(C n(n-1)\rho^{n-2}\) for \(n\ge2\), and is zero for \(n=0,1\). The subexponential increments allow termwise limits against this bound. The leading generating function is the quadratic form obtained by replacing \(D+rI\) in (3) by \(I-zD\) and multiplying by \(z^2\); this follows by expanding the two marked \(K_0\) occurrences with \(a+b+c=n-2\). Explicitly it is \(z^2\langle K_0(I-zD)^{-1}w,(I-zD)^{-1}K_0(I-zD)^{-1}w\rangle\).

Choose the same star and send hub weight to zero after the perturbation limit, taking \(d_0=0\), allowed for a killed discrete diagonal. Put \(g(j)=\sum_{i\ge1}a_i d_i^j\), with arbitrary \(a_i\) and \(0<d_i<1\). The hub term of the generating function is \(z^2(\sum_i a_i/(1-z d_i))^2\), so necessity yields
\[
 \sum_{i,j\ge0} [f(i+j+3)-f(i+j+2)]\,g(i)g(j)\ge0 .
 \tag{5}
\]
As in continuous time, the remaining terms vanish proportionally to \(w_0^2\) against the test, from finite convolutions of geometric sequences.

For \(R>1\), the bilinear form in (5) is continuous on \(\ell^1(R^n)\). The span of \(g(n)=q^n\), \(0<q<1/R\), is dense there. In fact its \(\ell^1(R^n)\)-valued extension in \(q\) is analytic near zero, and differences of nonnegative arguments tending to zero give the successive derivatives \(j!\delta_j\) in the closure; \(\delta_0\) itself is the limit as \(q\downarrow0\). Finitely supported sequences are dense. Thus (5) gives positivity of every truncation of the Hankel matrix for the sequence \(m_n=f(n+3)-f(n+2)\). The [Hamburger moment theorem, e.g. Schmüdgen, The Moment Problem, Thm. 3.8](https://link.springer.com/book/10.1007/978-3-319-64546-9) gives a finite positive representing measure on \(\mathbb R\). It is supported on \([-1,1]\) because the even moments satisfy the subexponential bound: positive mass on \(\{|r|\ge1+a\}\) would imply \(m_{2n}\ge c(1+a)^{2n}\), a contradiction for \(R<1+a\). This proves (1).

## Scope

The necessity arguments need only infinitesimal skew perturbations with fixed symmetric part and fixed stationary law, in each individual finite chain. The dimension is free, the target can always be one vertex, and sufficiency covers arbitrary nonempty proper targets. Related sharpness fixtures give four-state counterexamples at the first possible horizon and for any real \(p>1\) moment; see the companion note. We found prior comparison across positive discounts and means (as credited) but no universal test-function characterization or its killed-star necessity argument in searches covering the cited papers, related finite-chain work, and later results.