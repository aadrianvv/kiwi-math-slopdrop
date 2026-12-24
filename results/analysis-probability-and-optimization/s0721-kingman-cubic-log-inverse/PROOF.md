# A cubic-logarithmic bound in Kingman's inverse-norm problem

## 1. Main result and exact relation to prior work

Use the induced \(\ell^1\) norm for a matrix acting on row vectors. If \(Q\) is any bounded \(Q\)-matrix on a finite or countable state space (its off-diagonal entries are nonnegative and row sums are nonpositive), then for every \(a>0\),
\[
 \boxed{\quad a\|Q\|\le 64\mathrm e\,\bigl(2+\log_2 \|\mathrm e^{-aQ}\|\bigr)^3.\quad}
\tag{1}
\]
In particular the exact \(K(M)\) of [Kingman, *Spectra of positive matrices and the Markov group conjecture*, §3, (3.1)–(3.5)](https://api.newton.ac.uk/website/v0/events/preprints/NI06031#page=6) is \(O((1+\log M)^3)\), uniformly over the state count and allowing killing. There is no claim that the cubic logarithm is optimal.

More generally, let \(S\) be any strongly continuous contraction semigroup on **real** \(\ell^1\) with generator \(B\). If \(\|S(a)x\|\ge c\|x\|\) for every \(x\) with some \(a>0\) and \(0<c\le1\), then \(B\) is bounded and \(a\|B\|\le64\mathrm e(2+\log_2(1/c))^3\). For Markov \(S\), the same assertion holds when the lower bound is imposed only on the zero-mass subspace. Positive matrices have the same induced real and complex \(\ell^1\) norms in the arguments for (1), so either field may be used there. We do not infer the real-contraction assertion for arbitrary complex generators or complex Hilbert spaces.

The qualitative Kendall Markov group conjecture and the finite-bound question are already resolved. [Glück, *On the decoupled Markov group conjecture*, Theorem 1.3](https://doi.org/10.1112/blms.12416) gave dimension-free finite bounds without an explicit function. [Kmita–Lizama, arXiv:2612.11188, §6 Corollary 6.1](https://arxiv.org/html/2612.11188v1#S6) gave the explicit upper \(M^2/2\) for conservative generators. [Gregosiewicz, arXiv:2612.21502, §7 Corollary 7.5 and §8 Corollary 8.8](https://arxiv.org/html/2612.21502v1#S7.SS5) gave the stronger conservative bound \(M^2/\mathrm e\) and the general \(2M^2/\mathrm e\) bound, as well as the stable-recovery conclusions used here. His sharp small-\(M\) conservative logarithmic bound \(2\log M\) for \(M\le\mathrm e\) should still be used on that range. His Corollary 9.3 rules out \(O(\log M)\) even among finite irreducible chains; we do not assert a new negative logarithmic example. The new issue is the large-\(M\) quantitative improvement, not a second answer to Kendall or Huijsmans–de Pagter.

## 2. An all-order Poisson estimate

Let \(P\) be an operator on any real or complex Banach space with \(\sup_{n\ge0}\|P^n\|\le C\), \(C\ge1\), and put \(A=P-I\), \(\alpha=\|A\|\). Poisson uniformization gives
\[
 \mathrm e^{tA}=\sum_{n\ge0}p_t(n)P^n,\qquad
 p_t(n)=\mathrm e^{-t}t^n/n!,\qquad t>0,
\]
with local normal convergence for complex \(t\) and hence termwise differentiation. Define \(H_k(n;t)=p_t^{(k)}(n)/p_t(n)\), where differentiation is in \(t\). For \(N\) Poisson of mean \(t\),
\[
 \mathbb E\!\left[\left(\sum_{k\ge0}H_k(N;t)\frac{z^k}{k!}\right)
                  \left(\sum_{\ell\ge0}H_\ell(N;t)\frac{w^\ell}{\ell!}\right)\right]
 =\mathbb E[e^{-z-w}(1+z/t)^N(1+w/t)^N]
 = e^{zw/t}.
\]
The sums and expectation are analytic near \(z=w=0\) by the Poisson exponential moment or by the displayed closed form and local domination. Comparing the coefficient of \(z^k w^k\) gives \(\mathbb E[H_k(N;t)^2]=k! t^{-k}\), the elementary Charlier orthogonality identity. By Cauchy–Schwarz, for every integer \(k\ge1\),
\[
 \|A^k\mathrm e^{tA}\|
 \le C\sum_n |p_t^{(k)}(n)|
 \le C\sqrt{k!}\,t^{-k/2}.
\tag{2}
\]
The \(k=1\) variance step is precisely the Poisson calculation in Kmita–Lizama §6. Related first-order time regularity for power-bounded operators is studied by [Dungey (2008)](https://doi.org/10.1112/plms/pdm058). Here the explicit dependence on the derivative order is the relevant input.

## 3. A matching order-sensitive lower estimate for the powers

For \(k\ge2\), take unit \(x\) and a norm-one functional with \(\operatorname{Re}\varphi(Ax)=\beta>0\) arbitrarily close to \(\alpha\) (unnecessary if \(A=0\)). Set \(f(s)=\operatorname{Re}\varphi(\mathrm e^{sA}x)\). Uniformization gives \(|f(s)|\le C\) and \(|f^{(k)}(s)|\le C\|A^k\|\) for all \(s\ge0\). Its degree-\((k-1)\) Taylor polynomial \(p\) at zero therefore satisfies
\[
 \|p\|_{[0,L]}\le C+C\|A^k\|L^k/k!,\qquad p'(0)=\beta.
\]
After rescaling the classical Markov polynomial inequality on \([-1,1]\), we get
\[
 \beta\le \frac{2(k-1)^2}{L}\bigl(C+C\|A^k\|L^k/k!\bigr).
\]
Choose \(L=4C(k-1)^2/\beta\); then the second summand in parentheses must be at least \(C\), giving, by \(\beta\uparrow\alpha\),
\[
 \|A^k\|\ge k!\left(\frac{\alpha}{4C(k-1)^2}\right)^k.
\tag{3}
\]

If \(D\ge1\) is such that \(\|A^k\|\le D\|A^k\mathrm e^{tA}\|\) for all \(k\ge2\), combine (2)–(3):
\[
 D\ge \frac{\sqrt{k!}}{C}
  \left(\frac{\alpha\sqrt t}{4C(k-1)^2}\right)^k
 \ge \frac1C\left(\frac{\alpha\sqrt t}{4\sqrt{\mathrm e}\,C\, k^{3/2}}\right)^k .
\]
Take \(k=\max(2,\lfloor\log_2(CD)\rfloor+1)\), for which \((CD)^{1/k}\le 2\) and \(k\le2+\log_2(CD)\). Thus
\[
 \boxed{\quad t\|P-I\|^2\le64\mathrm e\, C^2
              \bigl(2+\log_2(CD)\bigr)^3.\quad}
\tag{4}
\]
For every power-bounded \(P\) we may take \(D=\|\mathrm e^{t(I-P)}\|\). This number is at least one: \(1=\|I\|\le D^j\|\mathrm e^{jt(P-I)}\|\le D^j C\) for all \(j\). The argument uses only the forward derivative estimate and the inverse on the ranges of \(A^k\), not surjectivity of any assumed recovery restriction.

## 4. Specialization and exact range

For a bounded real generator \(B\) of a contraction semigroup on \(\ell^1\), norm expansion at zero applied separately to each point-mass row gives
\[
 b_{ii}+\sum_{j\ne i}|b_{ij}|\le0.
\]
In detail, \(e_i \mathrm e^{hB}=e_i+h e_iB+O_{\ell^1}(h^2)\); for small \(h>0\) the coefficient \(1+h b_{ii}\) is positive. Read the right-hand derivative of its row norm at zero. Thus, if \(\lambda=\|B\|>0\), the matrix \(P=I+B/\lambda\) has nonnegative diagonal and absolute row sums at most one. It is a contraction, without requiring positivity of the off-diagonal entries. Apply (4) with \(C=1\), \(t=a\lambda\), and \(\|P-I\|=1\). For an assumed lower bound \(c\) on the whole \(\ell^1\) take \(D=1/c\) after applying it to \(A^k x\). For a Markov generator, mass conservation gives \(A^k x\in\ell^1_0\) for \(k\ge1\), so the same argument uses precisely the zero-mass restriction. A zero generator is immediate. Initial boundedness under these hypotheses follows respectively from Gregosiewicz [Theorem 8.1 and Theorem 1.1](https://arxiv.org/html/2612.21502v1), not from an unproved interchange with an unbounded power.

For any bounded \(Q\)-matrix in Kingman's original sense, \(I+Q/\|Q\|\) is substochastic if \(\|Q\|>0\). It is a positive contraction and the same argument, with \(D=\|\mathrm e^{-aQ}\|\), applies directly, without extending the state space or conditioning on the surviving mass. This proves (1) in full original scope. Positivity is not needed in (2)–(4); the ability to normalize to a contraction on the space of interest replaces it.

A targeted priority search encountered the explicit quadratic bounds above and standard fixed-order forward estimates, not a matching prior polylogarithmic inverse-norm theorem. In particular, inequalities (1) and (4) do not assert the sharp order of Kingman's \(K(M)\).
