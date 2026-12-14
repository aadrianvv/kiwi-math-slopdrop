# Anisotropic Ornstein noninequalities without a parity restriction

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r242.md)

## 1. Statement

Let $A\subset\mathbb N_0^d$ be finite, and suppose

$$
\lambda\cdot\alpha=h>0 \quad(\alpha\in A),\qquad \lambda_i>0 .
$$

Write $J_A f=(\partial^\alpha f)_{\alpha\in A}$ for the indicated jet of a map with values in a finite-dimensional real vector space $X$, and $E=X^A$. All coefficient and target spaces are finite dimensional.

**Theorem.** For constant-coefficient operators $T_j f=B_j J_A f$, with linear $B_j:E\to Y_j$ and normed outputs, the inequality

$$
\|T_1 f\|_{L^1(\mathbb R^d)}\le C\sum_{j=2}^m\|T_j f\|_{L^1(\mathbb R^d)}
\qquad(f\in C_c^\infty(\mathbb R^d;X))
\tag{1}
$$

holds if and only if

$$
|B_1 z|\le C\sum_{j=2}^m|B_j z|\qquad(z\in E).
\tag{2}
$$

Thus $B_1$ factors linearly through $(B_2,\ldots,B_m)$, with norm at most $C$ on the image of the joint map in the sum norm. In particular for scalar operators $T_1$ is a linear combination of the others. Complex-linear maps with complex tests are included by realification: the factor on the complex image is automatically complex linear.

This is the assertion of [Kazaniecki, Stolyarov and Wojciechowski (KSW), *Anisotropic Ornstein noninequalities*, Conjecture 1, p. 352](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=4), without the common parity hypothesis of their Theorem 2. See also their [2015 preprint, p. 1](https://arxiv.org/pdf/1505.05416#page=1). We use the KSW Bellman approach and adapt the subcone induction of [Kirchheim and Kristensen (KK), Lemma 3.2 and Proposition 3.3](https://arxiv.org/pdf/1505.04654#page=10). KK's Theorems 1.3 and 5.1 already treat vector-valued and nonlinear versions of the ordinary fixed-order result.

[Kazaniecki and Wojciechowski, Theorems 2.1 and 2.3](https://ems.press/content/serial-article-files/47547#page=3), also obtain quantitative noninequalities without a common parity assumption for monomial lists satisfying additional geometric or modular conditions. The assertion here is qualitative for arbitrary lists and linear combinations on the pattern.

The issue with mixed orders is that sines and cosines generally occur together in the jet of one real plane wave. Its range need not be a line. The key is to retain the resulting **circle averages on successive quotients**. One line of convexity at a time suffices; one does not need a spanning set of such lines before passing to the first quotient. The proof uses the polynomial-symbol structure of these circles rather than the paper’s separate abstract Conjecture 15. The appendix shows that this proposed shortcut is false.

## 2. A circle lemma

Let $Z$ be a finite-dimensional real space and $L_\alpha:X\to Z$ be linear maps with

$$
Z=\sum_{\alpha\in A}\operatorname{im} L_\alpha.
$$

For $\xi\in\mathbb Z^d\setminus\{0\}$ and $a\in X$ put

$$
W_{\xi,a}(\theta)=\sum_{\alpha\in A}
 (2\pi)^{|\alpha|}\xi^\alpha L_\alpha a\,
 \cos(\theta+\pi|\alpha|/2).
$$

Suppose $F:Z\to\mathbb R$ is Lipschitz, positively one-homogeneous and satisfies

$$
F(z)\le \mathbb E_\theta F(z+W_{\xi,a}(\theta))
\qquad(z\in Z,\ \xi\ne0,\ a\in X),
\tag{3}
$$

where $\theta$ is uniform on the circle. **Then $F$ has a linear minorant.** In particular if $F$ is even then $F\ge0$. This lemma only requires distinct multiindices, not their common weighted order.

Induct on $\dim Z$, with the zero-dimensional assertion immediate. When $Z\ne0$, fix $a$ for which at least one $L_\alpha a$ is nonzero. Choose positive integers $b_i$ separating all the numbers $b\cdot\alpha$, for instance successive powers of a base exceeding all entries of the multiindices. Let $\beta$ uniquely maximize $b\cdot\alpha$ among the nonzero terms. In (3) take $\xi_i=n^{b_i}$ and replace $a$ by $t n^{-b\cdot\beta}a$ for any $t\in\mathbb R$. As $n\to\infty$ the waves converge uniformly, up to a fixed phase shift, to $t u\cos\theta$ with $u=(2\pi)^{|\beta|}L_\beta a\ne0$. Thus for every $z,t$,

$$
F(z)\le\mathbb E_\theta F(z+t u\cos\theta).
$$

It follows that $F$ is convex on every full line parallel to $u$: mollify on that line, which preserves the inequality, expand the smooth inequality at $t=0$ (the quadratic term is $t^2/4$ times the second derivative), and let the mollification radius decrease to zero.

For every $v\in Z$, the function

$$
s\longmapsto F(u+sv)=s F(s^{-1}u+v),\qquad s>0,
$$

is convex by the perspective of $r\mapsto F(ru+v)$. Indeed for $s=\sum_i q_i s_i$ a convex combination of positive $s_i$, the weights $q_i s_i/s$ average $1/s_i$ to $1/s$. By continuity convexity extends to $s=0$. Hence

$$
H(v)=\lim_{s\downarrow0}\frac{F(u+sv)-F(u)}s
\le\lim_{s\to\infty}\frac{F(u+sv)-F(u)}s=F(v).
\tag{4}
$$

The first limit is finite by Lipschitz continuity. The same bound on differences shows $H$ is Lipschitz, and $H$ is positively one-homogeneous. For $c\in\mathbb R$, factoring out $1+sc>0$ for small $s>0$ gives

$$
H(v+cu)=H(v)+cF(u).
\tag{5}
$$

Most importantly, $H$ itself satisfies (3). Apply (3) at $u+sv$ with input $sa$, subtract $F(u)$, divide by $s>0$ and let $s\downarrow0$. The integrand after subtraction and division is bounded in absolute value by $\operatorname{Lip}(F)|v+W_{\xi,a}(\theta)|$.

Choose a linear $\ell$ on $Z$ with $\ell(u)=F(u)$. By (5), $H-\ell$ descends to a Lipschitz positively one-homogeneous function on $Z/\mathbb Ru$, with quotient map $Q$. Since the waves have zero mean, the descended function satisfies (3) with the maps $QL_\alpha$. Their images still span this quotient. If the quotient is nonzero, at least one projected coefficient survives, so the very same leading-monomial argument is available there; no pair of distinct surviving terms has the same exponent in the chosen grading. By induction the descended function has a linear minorant $m$. Now $F\ge H\ge\ell+mQ$, as desired.

## 3. From tests to circles

We prove a slightly more general statement. Let $V:E\to\mathbb R$ be Lipschitz and positively one-homogeneous, and suppose

$$
\int_{\mathbb R^d} V(J_A f)\,dx\ge0
\qquad(f\in C_c^\infty(\mathbb R^d;X)).
\tag{6}
$$

Then $V$ has a linear minorant. To obtain (2) take the even function $V(z)=C\sum_{j\ge2}|B_j z|-|B_1 z|$; the reverse implication is immediate by integration.

First (6) holds on the unit torus with normalized Haar measure for all smooth periodic tests. Multiply such a test $f$ by $\eta(x/R)$ for a nonzero nonnegative smooth compactly supported cutoff $\eta$. On a set of volume $O(R^d)$ containing the support, the resulting jet equals $\eta(x/R)J_A f+O(R^{-1})$ uniformly. Divide by $R^d$ and use homogeneity, Lipschitz continuity and periodic averaging. The limit is $\int\eta$ times the required torus integral.

Following KSW's Bellman construction, put

$$
F(z)=\inf_{g\in C^\infty(\mathbb T^d;X)}
\int_{\mathbb T^d} V(z+J_Ag(x))\,dx .
$$

We have $F(0)=0$ by the torus inequality. Consequently $F$ is finite, is Lipschitz with constant at most that of $V$, is positively one-homogeneous and satisfies $F\le V$. We claim that for every smooth periodic $w$,

$$
F(z)\le\int_{\mathbb T^d}F(z+J_Aw(x))\,dx.
\tag{7}
$$

Here are details of the localization, also allowing nonintegral positive weights. Write $q=z+J_A w$ and partition the torus into finitely many boxes of oscillation of $q$ at most $\delta$. Pick one value $q_i$ per box and a smooth periodic $g_i$ attaining the defining infimum for $F(q_i)$ to within $\delta$. Choose smooth cutoffs $0\le\chi_i\le1$ supported in the interiors of the boxes, equal to one except in strips of arbitrarily small total measure. For $N\to\infty$ put $n_j=\lfloor N^{\lambda_j}\rfloor$, $n x=(n_jx_j)_j$, and use the smooth test

$$
w(x)+N^{-h}\sum_i \chi_i(x)g_i(n x)
$$

in the formula for $F(z)$. With the cutoffs fixed, the resulting argument of $V$ is

$$
q(x)+\sum_i \chi_i(x)(J_Ag_i)(n x)+o(1)
$$

uniformly. Indeed $N^{-h}n^\alpha\to1$ and every derivative falling on a cutoff instead of $g_i$ costs at least a factor $O(N^{-\min_j\lambda_j})$. Haar averages of continuous functions of $(x,n x)$ converge to product averages in $(x,y)$, first on characters since all $n_j\to\infty$, then by approximation.

On each core the inner $y$-average is at most $F(q(x))+(1+2\operatorname{Lip}(V))\delta$. On the boundary strips the difference from $F(q(x))$ is bounded independently of their width once the $g_i$ are fixed. Thus let the strip measures tend to zero after the high-frequency limit, and then let $\delta\downarrow0$. This proves (7).

Take $w(x)=a\cos(2\pi\xi\cdot x)$ in (7). With $L_\alpha:X\to E$ the coordinate embeddings, its jet has exactly the law of $W_{\xi,a}$. The circle lemma gives a linear minorant for $F$ and hence for $V$. This proves the theorem.

## 4. Variable coefficients and nonlinear integrands

The following weighted analogue of [KK, Theorem 5.1](https://arxiv.org/pdf/1505.04654#page=19) also follows. Let $V(x,z)$ be a Carathéodory integrand on $\mathbb R^d\times E$, even and positively one-homogeneous in $z$, with $|V(x,z)|\le a(x)|z|$, $a\in L^1_{\rm loc}$. Then

$$
\int V(x,J_A f(x))\,dx\ge0\quad\text{for every test }f
\quad\Longleftrightarrow\quad
V(x,z)\ge0\quad\text{for a.e. }x\text{ and all }z.
$$

First, for $x$-independent continuous even integrands, Lipschitz continuity can be dropped: approximate on the unit sphere uniformly from above by even Lipschitz functions, e.g. by taking the supremum of $V(y)-k|z-y|$ over unit $y$ for unit $z$ and letting $k\to\infty$. Positively homogeneous extensions are globally Lipschitz (split into radial and angular differences). They satisfy (6), so each is nonnegative, giving the claim by passage to the limit.

For variable $V$, fix a test $g$ and let $D_r=\operatorname{diag}(r^{\lambda_i})$. Test with $r^h g(D_r^{-1}(x-b))$, divide by $\det D_r$, and average in $b$ with any smooth nonnegative compactly supported weight $\psi$. Changing variables gives

$$
0\le \iint\psi(x-D_r y)\,V(x,J_Ag(y))\,dy\,dx.
$$

Let $r\downarrow0$ by dominated convergence. Thus $\int V(x,J_Ag(y))\,dy\ge0$ for a.e. $x$. A countable dense family of tests on increasing compact boxes suffices, using uniform convergence of the indicated jets on a common compact support and continuity in $z$ at each good $x$. Hence for a.e. $x$ the frozen integrand satisfies (6) for all tests. The constant-integrand case finishes the proof. In particular (1) with locally integrable coefficient maps is equivalent to (2) pointwise almost everywhere with the same $C$.

## Appendix. A counterexample to the proposed separate-subharmonicity shortcut

[Kazaniecki–Stolyarov–Wojciechowski, *Anisotropic Ornstein noninequalities*, Conjecture 15, p. 362](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=14) asks whether an absolutely 1-homogeneous Lipschitz function on $\mathbb R^{2d}$ must be nonnegative if it is subharmonic in each paired plane $(x_j,x_{j+d})$, with the other variables fixed.

**Theorem.** No, already for $d=2$. There is such a counterexample which is smooth off the origin and has strictly positive Laplacian in both paired planes there. For $d>2$, using only $(x_1,x_2,x_{d+1},x_{d+2})$ disproves nonnegativity too; the other paired Laplacians vanish.

Let $\eta=1/20$, and put
$$
T x=(x_1+x_2,\ x_3+x_4,\ \eta x_4,\ \eta x_2),\qquad
G(y)=|y|-2y_3^2/|y|\quad(y\ne0),\qquad G(0)=0.
$$
Our counterexample is $F(x)=G(Tx)$. The map $T$ is invertible. Thus $F$ is smooth off the origin, is absolutely 1-homogeneous, and is Lipschitz; boundedness of the gradient of $G$ on the unit sphere gives the global Lipschitz bound by integrating along line segments (split at the origin if necessary). Moreover $F(T^{-1}e_3)=-1$.

Here is the subharmonicity check. For $y\ne0$ write $r=|y|$, $u=y/r$, $t=u_3^2$, and $P=I-uu^\top$. Radial differentiation gives $D^2G(y)u=0$. Differentiation on $u^\perp$ gives, as an identity on the whole space,
$$
H:=rD^2G(y)=(1+2t)P-4(Pe_3)(Pe_3)^\top.
$$
Indeed, for $w\perp u$, the second derivative of $y_3^2/|y|$ in direction $w$ is $(2w_3^2-t|w|^2)/r$. In particular $\|H\|_{\mathrm{op}}\le3$, since the tangential eigenvalues are $1+2t$ and $-3+6t$ (the latter direction is absent when $Pe_3=0$).

Taking the trace on the first paired plane amounts to summing $H[e_1,e_1]+H[e_2,e_2]$. If $s=u_1^2+u_2^2\le1-t$, this trace is
$$
(1+2t)(2-s)-4ts
\ \ge\ 1-t+6t^2
\ \ge\ 23/24 .
$$
For the second paired plane, the directions are $e_1+\eta e_4$ and $e_2+\eta e_3$. The scaled trace differs from the first by at most $6(2\eta+\eta^2)=123/200<23/24$. Both paired Laplacians are therefore strictly positive at every nonzero $x$. A slice that contains the origin is subharmonic on the punctured plane and is continuous and locally bounded above at the missing point, so the standard removable singularity theorem for subharmonic functions extends it across that point. All other slices are everywhere smooth. This proves the theorem.

The source discusses why **ordinary** subharmonicity alone need not force the desired sign. Here a single Lipschitz function satisfies both **separate** plane inequalities. The affirmative proof of the paper's Conjecture 1 above is not in conflict: the polynomial-symbol circles used there allow a one-dimensional degeneration on successive quotients; arbitrary separate subharmonicity does not.
