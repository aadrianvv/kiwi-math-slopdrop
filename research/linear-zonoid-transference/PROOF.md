# Linear lattice transference for zonoids and their polars

**Research draft.** The main ingredients are a direct Dirichlet energy estimate in Lewis position and a coupling on the dual torus that upgrades Fourier concentration to character separation. This also gives a sharp positive-definite separation bound for $\ell_\infty^n$. Concentration, interpolation and covering in the stated classes follow already from the work discussed below; we are not claiming new solutions of those questions. All implied constants are absolute.

## 1. Statements and scope

For origin-symmetric convex bodies $U,V\subset\mathbb R^n$ with interior, use the following three quantities from [Banaszczyk, *Discrete Comput. Geom.* **13** (1995), 217–231](https://doi.org/10.1007/BF02574039):
$$
\begin{aligned}
\operatorname{kh}(U,V)
 &=\sup_{L,\ a\notin L} d_U(a,L)
 \inf_{0\ne v\in L^*}
 \frac{\|v\|_V}{d(\langle v,a\rangle,\mathbb Z)},\\
\operatorname{lh}(U,V)&=\sup_L \mu(L,U)\lambda_1(L^*,V),\\
\operatorname{mh}(U,V)&=\sup_{L,\ i=1,\ldots,n}
 \lambda_i(L,U)\lambda_{n+1-i}(L^*,V).
\end{aligned}
$$
Here $L$ ranges over full lattices, $L^*$ is the integral dual, $d_U$ denotes distance in the gauge of $U$, $\mu$ the covering radius, $\lambda_i$ the successive minima and a zero denominator gives infinity. Write $\operatorname{ph}(U,V)$ for the maximum over the three quantities in **both** orders. Write $B_p=B_p^n$ and $K^\circ$ for the Euclidean polar.

**Theorem.**

1. If $K$ is a full-dimensional centered zonoid (a Hausdorff limit of finite sums of centered segments), then
   $$
   \operatorname{ph}(K,K^\circ)\le C n.
   $$
   This applies without any restriction on the number, lengths or directions of the generators, and without any rationality assumption. In particular a lattice-free translate of a zonoid or of its polar has lattice width at most $2Cn$.
2. If $1\le p,q\le\infty$ and $\min(p,q)\le2$, then
   $$
   \operatorname{ph}(B_p,B_q)\le C n^{1/p+1/q}.
   $$
   In particular all conjugate pairs have a **uniform** linear bound, including the cube and cross-polytope.
3. In the terminology of [Banaszczyk–Stegliński, *Studia Math.* **237** (2017), 57–69](https://doi.org/10.4064/sm8559-10-2016), one has
   $$
   \operatorname{ps}(\ell_p^n)\asymp\sqrt n
   \qquad(2\le p\le\infty)
   $$
   uniformly.

The first two bounds have the right order for each of the three quantities, including each individual complementary pair of minima. Indeed, Banaszczyk's 1995 Remark 3.10 gives a lattice with $\lambda_1(L,U)\lambda_1(L^*,V)\ge(|U||V|)^{-1/n}$. Use $\mu(L,U)\ge\lambda_1(L,U)/2$, $\operatorname{kh}\ge 2\operatorname{lh}$, the Blaschke–Santaló inequality $|K||K^\circ|\le |B_2|^2$, and $|B_p|^{1/n}\le C n^{-1/p}$ (by $B_p\subset n^{1-1/p}B_1$).

**Prior work and division of claims.** [Olevskii–Ulanovskii (2010), §6, item 4](https://doi.org/10.1016/j.crma.2010.06.007) proposed that for every centrally symmetric body $S$ about zero, separation by $CnS^\circ$ suffices for Paley–Wiener interpolation with spectrum $S$. In [*On multi-dimensional sampling and interpolation*, §5.7, Question 1](https://arxiv.org/pdf/1304.0648#page=24) they asked for the underlying Fourier concentration for $(S,CnS^\circ)$. Section 4 gives a direct proof for zonoids and their polars, hence also the corresponding interpolation assertion by their Theorem 5.2. Their Fourier normalization changes only the absolute constant.

The **mixed-norm Fourier concentration in Section 3 is already theirs**: see [2010, Theorems 3 and 3*](https://doi.org/10.1016/j.crma.2010.06.007) for interpolation and [Example 5.2, Lemma 5.1, Theorem 5.3 and Corollary 5.2 in their longer paper](https://arxiv.org/pdf/1304.0648#page=22) for concentration. In particular the covering component of part 2 follows already by applying their interpolation result to lattices, using their Proposition 3.3(ii). We include the product test for clarity, not as a novelty claim. Section 2 supplies a direct route to the stronger character-separation statement and all complementary minima; the same coupling yields part 3. The zonoid construction does not depend on a bound on the number of generators.

There is also an alternative deduction of zonoid concentration by combining the cube example with [Reis–Rothvoss, *Linear-size $\ell_1$ sparsifiers*](https://arxiv.org/abs/2606.28147v2). At constant distortion their theorem reduces a zonotope to one with $m=O(n)$ generators, hence up to isomorphism to $Z=P_E[-1,1]^m$ for an $n$-plane $E$. For the compactly supported cube product $f$ in Section 3, $\widehat f$ has squared mass at least $0.99$ on $CmB_1^m$. Partially Fourier transforming in $E^\perp$ at a frequency $\eta$ gives a function on $E$ supported in $Z$ with Fourier transform $\widehat f(\xi+\eta)$, $\xi\in E$. By Fubini some nonzero such slice has at least the same fraction of its mass in $(CmB_1^m-\eta)\cap E$. Translate that section by the negative of one of its points, modulating the function: the translated section lies in $2Cm(B_1^m\cap E)=2Cm Z^\circ$. Constant distortions and limits only change the absolute factor. Thus zonoid concentration, interpolation and the covering component of part 1 likewise follow from existing results with a short reduction. Our direct argument instead proves a Dirichlet energy bound in the given Lewis position with no sparsification theorem: a unit $L^2$ function supported in the zonotope has squared gradient integral at most $Cn$.

For comparison, [Banaszczyk 1995, p. 229](https://link.springer.com/content/pdf/10.1007/BF02574039.pdf#page=13), Propositions 3.3, 3.5, 3.6 and Corollary 3.4, gave factors $\sqrt{pq}$ for finite mixed exponents, $\sqrt{p\log n}$ for $(p,\infty)$, and $\sqrt{\log n}$ uniformly for polar pairs. Fixed $1<p<\infty$ already had linear polar transference. Part 3 removes the $\sqrt{\log n}$ loss at infinity and the $\sqrt p$ dependence for $p>2$ in Banaszczyk–Stegliński, Theorem 3.4(ii)–(iii). No claim is made here for arbitrary convex bodies.

## 2. Conditional Fourier coupling

Use $e(t)=\exp(2\pi i t)$ and $\widehat f(\xi)=\int e(-\langle x,\xi\rangle)f(x)\,dx$. Suppose $f$ has unit $L^2$ norm, vanishes off $U$, and
$$
\int_{\mathbb R^n\setminus V} |\widehat f|^2\le 1/100.
\tag{1}
$$
Then $\operatorname{ph}(U,V)\le 24$.

To see this, suppose $d_U(a,L)>2$. Draw $\xi$ with density $|\widehat f|^2$. For every $x\in L$,
$$
\mathbb E\,e(\langle \xi,a+x\rangle)=0
$$
by Plancherel, since $f$ and its translate by $a+x$ have disjoint supports up to null sets. Thus
$$
\mathbb E\big[e(\langle \xi,a\rangle)\mid \xi\bmod L^*\big]=0
\quad\text{almost surely}.
\tag{2}
$$
Indeed the pushforward to $\mathbb R^n/L^*$ of the measure $e(\langle \xi,a\rangle)|\widehat f(\xi)|^2d\xi$ has all Fourier coefficients zero and so vanishes, by density of trigonometric polynomials.

Take a conditionally independent copy $\xi'$ given the same coset. Equivalently, for a coset with representative $t$ in a fundamental domain, the conditional law assigns weights proportional to $|\widehat f(t+v)|^2$ at $t+v$, $v\in L^*$, wherever the weight sum is positive and finite. Then
$$
w=\xi-\xi'\in L^*,\qquad
\mathbb E\,e(\langle w,a\rangle)=0.
\tag{3}
$$
With probability at least $0.98$, $w\in 2V$. Hence some $w\in L^*\cap 2V$ has $d(\langle w,a\rangle,\mathbb Z)>1/6$: otherwise the real part in (3) has expectation at least $0.98/2-0.02$. Scaling $(a,L)$ to $(ta,tL)$ with $t>2/d_U(a,L)$ gives a vector $v=tw\in L^*$ with ratio at most $12t$; let $t$ decrease to its threshold. This gives $\operatorname{kh}(U,V)\le24$.

For the other orientation put $g=\mathbf1_V\widehat f$. Since $\|g\|_2^2\ge0.99$ and $\|\widehat g-f(-\,\cdot)\|_2\le 1/10$, its normalization has squared Fourier tail at most $1/99$ off $U$. The argument still works with $0.98$ replaced by $1-2/99$, giving $\operatorname{kh}(V,U)\le24$.

Finally $\operatorname{mh}(U,V)\le\operatorname{kh}(U,V)$. Indeed let $s=\lambda_{n+1-i}(L^*,V)$, and take the orthogonal complement $E$ of all $v\in L^*$ with $\|v\|_V<s$. Then $\dim E\ge i$. For $a\in E$ all dual vectors with nonintegral phase have norm at least $s$, so $d_U(a,L)\le\operatorname{kh}(U,V)/(2s)$. For every $r$ strictly larger than this bound the translates $x+r\,\mathrm{int}(U)$ for $x\in L$ cover $E$. The nonempty intersections with $E$ have connected intersection graph, by connectedness of $E$. Their centers therefore lie in one translate of the span of $L\cap 2rU$. This translate has bounded distance from every point of $E$, so its dimension is at least $i$. Let $r$ decrease to the bound. The covering assertion already follows from $2\operatorname{lh}\le\operatorname{kh}$.

This proves the claim. We will use $\operatorname{ph}(aU,bV)=(ab)^{-1}\operatorname{ph}(U,V)$ for $a,b>0$, monotonicity in both bodies and invariance under $(U,V)\mapsto(TU,T^{-t}V)$, all immediate from the definitions.

## 3. Cubes, mixed norms and positive-definite separation

Fix a real even smooth function $h$ supported in $[-1,1]$ with $\int h^2=1$. The function $f(x)=\prod_{j=1}^n h(x_j)$ is supported in $B_\infty$, and $\xi$ above has mean zero and covariance $cI$, $c=\|h'\|_2^2/(4\pi^2)$. Consequently (1) holds for $V=C\sqrt n\,B_2$ by Markov's inequality. This gives
$$
\operatorname{ph}(B_\infty,B_2)\le C'\sqrt n.
$$
For $q\le2$ use $n^{-1/p}B_\infty\subset B_p$ and $n^{1/2-1/q}B_2\subset B_q$. This proves part 2.

For part 3 recall the definition. For a closed additive subgroup $H$ and $a\notin H$, $\operatorname{pd}_p(a,H)$ is three times the supremum of radii $r$ for which a continuous positive-definite function $\varphi$ exists with $\varphi|_H=1$, $\operatorname{Re}\varphi(a)\le1/6$ and $\operatorname{Re}\varphi\ge 5/6$ on $rB_p$. Then $\operatorname{ps}(\ell_p^n)$ is the supremum of $d_p(a,H)/\operatorname{pd}_p(a,H)$.

Whenever $d_\infty(a,H)>2$, (2) and (3) remain valid with $L$ replaced by $H$ and $L^*$ by its annihilator $H^*$. Here is a direct justification without any compact quotient assumption. Choose a countable dense subset $(x_j)$ of $H$ and condition on $(e(\langle \xi,x_j\rangle))_{j\ge1}$, valued in the countable product of circles. Each finite monomial in these phases and their conjugates corresponds to some $x\in H$, so the same vanishing follows by Stone–Weierstrass. Draw the conditionally independent copy using regular conditional probabilities on these standard Borel spaces. Equality of all phases implies $w\in H^*$ by continuity.

For the product $f$ above,
$$
\mathbb E\,\langle x,w\rangle^2\le 2c\|x\|_2^2
$$
by conditioning. Thus $\varphi(x)=\mathbb E\,e(\langle x,w\rangle)$ is a continuous positive-definite function equal to one on $H$, zero at $a$ and with real part at least $1-4\pi^2c\|x\|_2^2$. For $p\ge2$ this gives $\operatorname{pd}_p(a,H)\ge c' n^{1/p-1/2}$ whenever $d_p(a,H)>2n^{1/p}$, since this last inequality implies $d_\infty(a,H)>2$. Both distances scale linearly upon dilating $(a,H)$; hence the ratio is $O(\sqrt n)$. The matching lower bound is Banaszczyk–Stegliński, Theorem 3.1.

## 4. A low-energy function inside a zonotope

Consider first a full-dimensional zonotope $K=\sum_{i=1}^m[-v_i,v_i]$, $v_i\ne0$. By a simultaneous change of coordinates we can arrange
$$
v_i=c_i u_i,\qquad c_i>0,\quad |u_i|=1,\qquad
\sum_i c_i u_i u_i^t=I .
\tag{4}
$$
Here $|\cdot|$ denotes Euclidean length. For completeness, minimize $\sum_i|Tv_i|$ over positive-definite symmetric $T$ of determinant one. A minimum exists since the vectors span and the sum bounds a positive multiple of $\|T\|_{\mathrm{op}}$, and it is also a minimum over determinant-one maps by polar decomposition. Vary on the left by $\exp(tA)$ for symmetric trace-free $A$. Differentiation gives (4) up to a scalar, removed by a common dilation. This is the usual Lewis normalization.

In this position $\sum c_i=n$ and
$$
\|\xi\|_{K^\circ}=\sum_i c_i|\langle \xi,u_i\rangle|\le\sqrt n\,|\xi|.
\tag{5}
$$
We will exhibit $f\in H^1(\mathbb R^n)$ with $\|f\|_2=1$, supported in $K$, and $\int|\nabla f|^2\le Cn$. By Plancherel and Markov, this implies (1) for $U=K$ and $V=C'\sqrt n\, B_2\subset C'nK^\circ$, proving part 1 for zonotopes.

For a standard Gaussian $Y$ let
$$
F(y)=\sum_i c_i\tanh(\langle u_i,y\rangle)u_i,\quad X=F(Y),\qquad
M=DF(y)=\sum_i c_i s_i u_i u_i^t,\quad
s_i=\operatorname{sech}^2(\langle u_i,y\rangle).
$$
The matrix $M$ is everywhere positive definite, so $F$ is locally invertible and injective by strict monotonicity. Hence $X$ has a Lebesgue density $\rho$ supported in $K$, extended by zero outside its image. Put $N=M^{-1}$.

For every $b>0$, applying Jensen to $t^{-b}$ in each eigenvector of $M$ and using (4) gives
$$
\operatorname{tr} N^b\le\sum_i c_i s_i^{-b}.
\tag{6}
$$
In particular its Gaussian expectation is at most $C_b n$. Also
$$
\partial_j N=-\sum_i c_i s'_i (u_i)_j (Nu_i)(Nu_i)^t,
$$
where $s'_i$ is the one-variable derivative of $\operatorname{sech}^2$ at $\langle u_i,y\rangle$. The map $(a_i)\mapsto\sum_i\sqrt{c_i}a_i u_i$ has operator norm one by (4); apply it entry by entry to the matrices $\sqrt{c_i}s'_i(Nu_i)(Nu_i)^t$. Since $|s'_i|\le2$,
$$
\sum_j \|\partial_j N\|_{\rm HS}^2\le 4\sum_i c_i |Nu_i|^4
\le 4\sum_i c_i u_i^t N^4 u_i=4\operatorname{tr} N^4.
\tag{7}
$$

For the $k$th column $b_k=Ne_k$ put
$$
D_k(y)=y\cdot b_k-\operatorname{div} b_k.
$$
Gaussian integration by parts gives, for all $\psi\in C_c^\infty(\mathbb R^n)$,
$$
\mathbb E\,(\partial_k\psi)(X)
=\mathbb E\,b_k(Y)\cdot\nabla_y(\psi\circ F)(Y)
=\mathbb E\,\psi(X)D_k(Y).
\tag{8}
$$
For any such column $b$ and $D=y\cdot b-\operatorname{div} b$, a second integration by parts yields
$$
\mathbb E\,D^2=\mathbb E\, b\cdot\nabla D
=\mathbb E\,|b|^2+\sum_{i,j}\mathbb E\,(\partial_j b_i)(\partial_i b_j)
\le\mathbb E\big[|b|^2+\|\nabla b\|_{\rm HS}^2\big].
$$
Indeed differentiate $D$, then integrate the terms $y_j\partial_i b_j-\partial_j\partial_i b_j$ against $b_i$. There is no issue at infinity: $M\succeq\operatorname{sech}^2(|y|)I$, and $N$ and its first two derivatives grow at most exponentially for each fixed finite frame. Summing and using (6)–(7) gives $\mathbb E|D(Y)|^2\le Cn$.

Finally put $q(x)=\mathbb E[D(Y)\mid X=x]$. Equation (8) is the global distributional identity $\nabla\rho=-\rho q$, with $\int\rho |q|^2\le Cn$. In particular $\rho\in W^{1,1}$. Apply the Sobolev chain rule to $f_\epsilon=\sqrt{\rho+\epsilon}-\sqrt\epsilon$ to get
$$
\int|\nabla f_\epsilon|^2
=\frac14\int\frac{\rho^2 |q|^2}{\rho+\epsilon}
\le Cn/4.
$$
Since $f_\epsilon\to\sqrt\rho$ in $L^2$ by domination, weak compactness gives the required $f=\sqrt\rho$. In particular the estimate holds across the entire boundary of the support.

For a general full-dimensional centered zonoid, take converging centered zonotopes $K_j$, full-dimensional for large $j$. We have $(1-o(1))K\subset K_j\subset(1+o(1))K$ by the uniform inradius, with corresponding reversed polar inclusions. Monotonicity and homogeneity pass the bound to the limit. For a lattice-free translate of $tK$, use $\mu(L,K)\ge t$ and lattice width $2t\lambda_1(L^*,K^\circ)$, and likewise in the opposite orientation. $\square$
