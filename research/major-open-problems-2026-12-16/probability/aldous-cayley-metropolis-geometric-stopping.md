# A decreasing bound for Metropolis chains with a geometrically stopped target

Research draft, 18 December 2026. Motivated by the questions in [David Aldous, *Metropolis on Cayley graphs*, March 2009](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html). The proposal is the simple random walk \(P\) of a finite Cayley graph. At parameter \(0<p<1\), the target \(\mu_p\) is the law of that walk from the identity after an independent geometric number \(L\) of steps, \(\mathbb P(L=j)=p(1-p)^j\); at \(p=0\), Aldous takes the uniform target. We use the usual relaxation time, reciprocal of the nonabsolute gap \(1-\lambda_2\) (equivalently the continuous-time rate-one version). The printed (ii) and third question both refer to \(\tau(\infty)\), although the page defines only \(0\le p<1\). We distinguish the uniform baseline \(\tau(0)\) and the concentrated endpoint \(p\uparrow1\) below.

**Theorem.** Put \(a=1-p\). For every finite connected undirected simple \(d\)-regular graph, every starting point for its target, and \(0<p<1\), the Metropolis chain has
\[
\tau(p)\ \le\ \frac{d+a}{(1-\sqrt a)^2}.
\tag{1}
\]
For every odd prime \(d\) there is an explicit \(d\)-regular Cayley graph with
\[
\tau(0)=(1-d^{-1/2})^{-1},\qquad
\tau(p)\ \ge\ \frac{d-a}{1+a/[p(1+a)]}.
\tag{2}
\]
In particular for **each fixed** \(p\in(0,1)\), this geometric concentration can increase relaxation times linearly in the degree even when the original gaps tend to \(1\). The linear degree dependence in (1) is necessary at every fixed \(p\). The biaffine example independently illustrates failure of the monotonicity and uniform-comparison assertions; these negative answers are prior, not claimed here. Formula (1) supplies a bound decreasing in \(p\) of the kind asked about in the final question. Section 3 treats fixed laziness and the alternative interpretation of the printed endpoint.

**Priority and scope.** [Alper Ferudun, 9 October 2026, AMR-096-0008](https://eulersolve.org/papers/amr-096-0008/) already answers items (i) and (ii) negatively, under both natural interpretations of the undefined endpoint. The known complete-graph formula he cites already implies fixed-parameter linear growth with uniform-target gaps tending to one. The new claim here is the explicit decreasing upper bound (1) for item (iii), valid for every connected regular graph. The biaffine lower construction and endpoint examples are included as independent illustrations only, not as first answers or a first sharp fixed-parameter order. The obstruction uses the classical biaffine incidence graph, not a new expander or new spectral estimate; its elementary realization and spectral calculation are included (cf. [Araujo-Pardo–Leemans, *Discrete Mathematics* 345 (2022), incidence graph of the biaffine plane](https://doi.org/10.1016/j.disc.2022.112991)).

## 1. A degree-linear upper bound

Write \(o\) for the target's start. The resolvent identity is
\[
\mu_p=p\delta_o+a\mu_p P.
\]
In particular, whenever \(x\sim y\), both \(\mu_p(y)\ge a\mu_p(x)/d\) and its reversal hold. The Metropolis Dirichlet form and this inequality give
\[
\begin{split}
\mathcal E_M(f,f)&=\frac1d\sum_{\{x,y\}\in E}\min(\mu_p(x),\mu_p(y))(f(x)-f(y))^2,\\
D&=\mathbb E[(f(X_{L+1})-f(X_L))^2]\\
&=\frac1d\sum_{\{x,y\}\in E}(\mu_p(x)+\mu_p(y))(f(x)-f(y))^2
\ \le\ (1+d/a)\mathcal E_M(f,f).
\end{split}
\tag{3}
\]
Here \(X\) is the proposal walk started at \(o\), independent of \(L\). To remove the possible extra factor from the length of a long geometric path, telescope *backward from \(L\)* and apply the \(L^2\) triangle inequality. For each \(k\ge1\) the \(k\)-th increment is set to zero on \(L<k\); its squared \(L^2\) norm is exactly \(a^k D\) by summing the geometric weights after shifting \(L\) down by \(k\). The summability of these \(L^2\) norms justifies the infinite telescope. Hence
\[
\operatorname{Var}_{\mu_p}(f)\ \le\ \mathbb E[(f(X_L)-f(o))^2]
\ \le\ D\left(\sum_{k\ge1}a^{k/2}\right)^2
=\frac{a}{(1-\sqrt a)^2}D.
\]
Together with (3) and the variational characterization of the gap this proves (1).

## 2. An explicit Cayley family with the matching fixed-parameter order

Let \(d\) run through the odd primes, and write \(G=\mathbb F_d^2\rtimes\{0,1\}\) with multiplication \((x,\epsilon)(y,\eta)=(x+(-1)^\epsilon y,\epsilon+\eta\bmod2)\). Take the \(d\) generators \(((u,u^2),1)\), \(u\in\mathbb F_d\). They are distinct involutions and the graph is bipartite by its last coordinate. Biaffine coordinates are obtained by treating \((x_1,x_2,0)\) as the line \(z=-2x_1 t+x_2+x_1^2\), and \((y_1,y_2,1)\) as the point \((y_1,y_2-y_1^2)\). This gives its incidence description with all nonvertical lines.

For the unrestricted walk on \(G\), Fourier transform on the additive plane. At frequency \((r,s)\) the two parity sectors give the Hermitian \(2\times2\) matrix with zero diagonal and off-diagonal entries conjugate to each other, one equal to
\[
F_{r,s}=d^{-1}\sum_{u\in\mathbb F_d} \exp(2\pi i(ru+su^2)/d).
\]
Their eigenvalues are \(\pm|F_{r,s}|\). In the trivial frequency these are \(1,-1\); if \(s=0,r\ne0\) both are zero. For \(s\ne0\), squaring the unnormalized sum and writing \(u=v+h\) gives an inner sum in \(v\) which is zero unless \(2sh=0\). Thus \(|F_{r,s}|=d^{-1/2}\). The eigenvalue \(1\) is simple, so the graph is connected, and the uniform-target gap is exactly \(1-d^{-1/2}\).

Set \(o=(0,0,0)\). On the parity-zero sheet, the two-step matrix \(A=P^2|_{\epsilon=0}\) has diagonal \(1/d\), and every off-diagonal entry is at most \(1/d^2\): a nonzero difference \((u-v,u^2-v^2)\) determines its two parabola points uniquely since \(u-v\ne0\) in that case. For every \(z\ne o\) on that sheet, the Markov recursion consequently gives
\[
A^m(o,z)\le d^{-1}A^{m-1}(o,z)+d^{-2}
\quad\Rightarrow\quad
A^m(o,z)\le [d(d-1)]^{-1}\qquad(m\ge1).
\]
Thus summing only the positive even-time contribution in the geometric law yields
\[
\mu_p(z)\le\frac{p a^2}{(1-a^2)d(d-1)}
=\frac{a^2}{(1+a)d(d-1)}.
\tag{4}
\]
A neighbor \(y\) of \(o\) has \(\mu_p(y)\ge pa/d\) from the one-step term. All its neighbors other than \(o\) are on the parity-zero sheet, so (4) bounds their acceptance and gives
\[
M(y,G\setminus\{y\})\ \le\ \frac1d+\frac{d-1}{d}\frac{a}{p(1+a)(d-1)}
=\frac{1+a/[p(1+a)]}{d}.
\tag{5}
\]
Also \(\mu_p(y)\le a/d\): the \(j=0\) term is zero, and \(\sup_x P^j(o,x)\le1/d\) for all \(j\ge1\) by double stochasticity. Use the singleton test function \(1_{\{y\}}\). The ratio of its Dirichlet form to its variance is \(M(y,G\setminus\{y\})/(1-\mu_p(y))\), so (5) proves (2). At \(p=0\), the limit of the Abel resolvent on a finite connected graph is the uniform measure, also for bipartite graphs. The Metropolis transitions and their real eigenvalues vary continuously there. Thus the counterexample also gives two strictly positive parameters at which relaxation increases, if the monotonicity is read only on \(0<p<1\).

## 3. Endpoint and laziness conventions

If \(\tau(\infty)\) in the printed comparison literally means an undefined parameter, we claim no literal interpretation. The natural uniform-target reading was disproved above; the alternative concentrated-endpoint reading is also false. For any cycle with \(m\ge4\), (1) implies \(\limsup_{p\uparrow1}\tau(p)\le2\). A neighbor \(y\) of the root has \(\mu_p(y)=a/2+O(a^2)\); its nonroot neighbor is at distance two and has mass \(O(a^2)\). Its Metropolis escape rate therefore tends to \(1/2\), and the singleton lower bound gives \(\tau(1^-)=2\). Since the uniform walk on cycles has \(\tau(0)=(1-\cos(2\pi/m))^{-1}\) and \(\tau(p)\) is continuous at zero, no universal comparison with the concentrated endpoint can hold either.

One may simply lazify both Metropolis chains afterward, multiplying times by \(2\). If instead laziness is required in the proposal *before* forming the target, the lazy proposal \((I+P)/2\) stopped at parameter \(p\) has the same target as \(P\) stopped at \(p'=2p/(1+p)\), by the resolvent identity. Its Metropolis kernel is \((I+M_{p'})/2\). This gives the identical fixed-parameter conclusions and the reparametrized bound (1), without a periodicity convention.