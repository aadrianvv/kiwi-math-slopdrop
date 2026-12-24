# Limit shape and exact logarithmic count of lattice zonotopes in an arbitrary convex body

Let \(d\ge2\), let \(K\subset\mathbb R^d\) be any compact convex body with nonempty interior, and let \(\mathcal Z(K,n)\) be the collection of convex zonotopes contained in \(K\) whose vertices are in \(n^{-1}\mathbb Z^d\). Write \(s_n=n^{d/(d+1)}\). No symmetry, boundary regularity, or polyhedral assumption is made about \(K\).

**Theorem.** There is a unique limit shape \(K_*=x_*+Z_*\subset K\) such that for every \(\delta>0\) the uniform zonotope \(P_n\in\mathcal Z(K,n)\) satisfies
\[
 \mathbb P\{d_H(P_n,K_*)>\delta\}\le \exp(-c_{K,d,\delta}s_n)
\]
for all sufficiently large \(n\), with \(c_{K,d,\delta}>0\). Moreover
\[
 \lim_{n\to\infty}s_n^{-1}\log|\mathcal Z(K,n)|=\inf_{\mu\text{ balanced}}\Phi_K(\mu),
 \qquad
 \Phi_K(\mu)=\int_{\mathbb S^{d-1}}h_K(u)\,d\mu(u)
     +C_d\int_{\mathbb S^{d-1}}g_\mu(v)^{-d}\,d\sigma(v),                       \tag{1}
\]
where \(d\sigma\) is ordinary surface area, \(C_d=\Gamma(d)\zeta(d+1)/(2\zeta(d))\), a balanced measure is a finite nonnegative Borel measure with \(\int u\,d\mu(u)=0\), and
\[
 c_u(v)=|u\cdot v|/2,\qquad g_\mu(v)=\int c_u(v)\,d\mu(u).
\]
The integral is \(+\infty\) when it diverges. A minimizer \(\mu_*\) exists, with positive \(g_*\equiv g_{\mu_*}\) on the sphere, and
\[
 h_{Z_*}(u)=d C_d\int_{\mathbb S^{d-1}}c_u(v)g_*(v)^{-(d+1)}\,d\sigma(v).
                                                                            \tag{2}
\]
There is exactly one \(x_*\) with \(x_*+Z_*\subset K\). The norm \(g_*\) is unique, although uniqueness of the dual measure is not asserted. The theorem remains the same if one counts only full-dimensional lattice zonotopes.

This answers **Question 2** of [Bárány–Bureaux–Lund, *Convex cones, integral zonotopes, limit shape*, Adv. Math. 331 (2018), §6, pp. 17–19 of the author version](https://arxiv.org/pdf/1610.06400#page=17). They prove the endpoint-cone theorem and answer this container question when \(d=2\) or \(K\) is a cube. We use their primitive-generator Gibbs framework, replacing the fixed endpoint by a balanced angular dual measure and handling the center of the containing body explicitly. [Buffière–Marchal's fluctuation theorem](https://arxiv.org/abs/2303.18045) treats the fixed-endpoint cone model (and a separate planar polygon model); [Buffière's thesis](https://scbd-sto.univ-paris13.fr/internet/edgalilee_th_2023_buffiere.pdf#page=127) discusses hypercube enumeration and the broader question before specifying the endpoint setting. Targeted searches found no exact arbitrary-container theorem. **Question 1, for general lattice polytopes, is not addressed.**

## 1. The center and optimal dual

Fix \(x_0+rB^d\subset K\), \(r>0\). For every balanced \(\mu\),
\(\int h_K\,d\mu\ge r\,\mu(\mathbb S^{d-1})\). A constant positive multiple of surface area is a balanced finite-value competitor. A minimizing sequence of measures has bounded mass and a weakly convergent subsequence; the limit remains balanced. The linear term is continuous and Fatou's lemma applies to the inverse powers, proving attainment. If \(g_\mu(v_0)=0\), its Lipschitz bound gives \(g_\mu(v)\le C|v-v_0|\) on a spherical neighborhood. Then the integral of \(g_\mu^{-d}\) is infinite (the sphere has dimension \(d-1\)). In particular \(g_*>0\) and \(\operatorname{supp}\mu_*\) spans \(\mathbb R^d\). All minimizers have the same \(g_*\) by strict convexity of \(t^{-d}\) and continuity of \(g_\mu\).

Equation (2) is the support function of a centered zonoid, an integral of centered line-segment support functions against a positive finite even density. This zonoid has nonempty interior, since that density is bounded below by a positive constant. Denote \(f=h_K-h_{Z_*}\). Adding \(t\eta\), where \(\eta\ge0\) is balanced and \(t\ge0\), and differentiating at \(t=0\), gives \(\int f\,d\eta\ge0\). Differentiation is justified by the positive minimum of \(g_*\) on the sphere. Taking the two-sided scaling \((1+t)\mu_*\) gives \(\int f\,d\mu_*=0\).

There exists \(x_*\) satisfying \(x_*\cdot u\le f(u)\) for every unit \(u\). Otherwise, include the coordinate directions to restrict \(x\) to a compact box; by the finite intersection property a finite subsystem of inequalities is already infeasible. (If even this box is empty, the coordinate subsystem suffices.) Finite-dimensional Farkas' lemma gives a nonnegative finite measure \(\eta\) on these finitely many normals with \(\int u\,d\eta=0\) and \(\int f\,d\eta<0\), impossible. The inequalities are exactly \(x_*+Z_*\subset K\).

For any feasible \(x\) at this same \(Z_*\), the continuous nonnegative function \(f(u)-x\cdot u\) integrates to zero against \(\mu_*\), and vanishes on its support. Since the support spans, \(x=x_*\). In fact \(0\) is in the interior of \(\operatorname{conv}(\operatorname{supp}\mu_*)\): a separating closed hemisphere would, by balance, force the support into its equator, contradicting spanning. Thus there is \(b>0\) such that
\(\max_{u\in\operatorname{supp}\mu_*} y\cdot u\ge b|y|\) for every \(y\). If \(x+Z\subset K\) and \(Z\) is centered, then on all the active normals in the support,
\[
 (x-x_*)\cdot u\le h_{Z_*}(u)-h_Z(u)\le d_H(Z,Z_*).
\]
Consequently \(|x-x_*|\le b^{-1}d_H(Z,Z_*)\). The active budgets also give
\(\int h_K\,d\mu_*=\int h_{Z_*}\,d\mu_*\), which equals \(d C_d\int g_*^{-d}\,d\sigma\) by Fubini.

## 2. Primitive generators and the partition function

Choose one vector of each pair \(\{\pm v\}\) of nonzero primitive integer vectors; call the chosen set \(\mathcal P\). The centered part of a lattice zonotope is uniquely of the form
\[
 Z_\omega=\sum_{v\in\mathcal P}\frac{\omega_v}{2n}[-v,v],\qquad
 \omega_v\in\mathbb Z_{\ge0},\quad\omega\text{ finitely supported}.             \tag{3}
\]
To see integrality and uniqueness directly, merge all parallel summand segments. For each remaining direction \(v\), a functional orthogonal to it but to no other summand direction has a segment as its exposed face, with exactly the merged displacement vector. Since it is an edge of a lattice polytope, its displacement is \(\omega_v v/n\), with a positive integer \(\omega_v\) by primitivity. Conversely every edge direction arises this way, and (3) recovers the body up to translation. This includes lower-dimensional cases, with a point represented by empty generators.

Let \(a_\omega=(2n)^{-1}\sum_v\omega_v v\). The center \(x\) of a lattice translate of (3) may take exactly the values in the coset \(a_\omega+n^{-1}\mathbb Z^d\): the translated positive-endpoint sum \(\sum_v[0,\omega_v v/n]\) has \(0\) as a vertex, by choosing an exposing functional negative on all representatives. For this last argument the representatives can, and here do, come from a fixed open linear halfspace whose boundary contains no nonzero integer vector (choose a normal with \(\mathbb Q\)-independent coordinates). Thus there are \(O_K(n^d)\) allowable translates of any fixed \(\omega\) in \(K\), by assigning that vertex, and every point in \(\mathbb R^d\) is within \(\sqrt d/(2n)\) of an allowable center coset \(a_\omega+n^{-1}\mathbb Z^d\) before the container constraint is imposed.

Take \(\beta=n^{-1/(d+1)}\), so \(n\beta=\beta^{-d}=s_n\). For any continuous positive homogeneous even \(g\), positive off the origin, define
\[
 \mathcal Q_\beta(g)=\prod_{v\in\mathcal P}(1-e^{-\beta g(v)})^{-1},
 \qquad
 B(g)=C_d\int_{\mathbb S^{d-1}}g(v)^{-d}\,d\sigma(v).
\]
The product converges for \(\beta>0\) and
\[
 \lim_{\beta\downarrow0}\beta^d\log\mathcal Q_\beta(g)=B(g).                   \tag{4}
\]
Here are details of the primitive Riemann sum. Put \(M(t)=\sum_{z\in\mathbb Z^d\setminus0}e^{-tg(z)}\). Since \(g(z)\ge a|z|\) for some \(a>0\), lattice shell counting gives \(M(t)\le C t^{-d}\) for all \(t>0\) (with exponential decay for \(t\ge1\)); Riemann sums with controlled exponential tails give \(t^d M(t)\to\int_{\mathbb R^d}e^{-g(x)}dx\). The sum over all signed primitive \(v\) is \(\sum_{j\ge1}\mathfrak m(j)M(jt)\), where \(\mathfrak m\) is the Möbius function, by grouping lattice multiples and absolutely convergent inversion. Expand the logarithm into \(\sum_{\ell\ge1}e^{-\ell\beta g(v)}/\ell\). Evenness gives one half of the signed sum. The bound on \(M\) dominates the \(j,\ell\) sums after multiplication by \(\beta^d\) by a constant times \(j^{-d}\ell^{-(d+1)}\), summable since \(d\ge2\). The limits yield the factor \(\zeta(d+1)/(2\zeta(d))\). Polar integration of \(\int e^{-g(x)}dx\) gives \(\Gamma(d)\int g(v)^{-d}d\sigma(v)\), proving (4).

## 3. Canonical concentration

Under the law \(\mathbb P_g\), take independent geometric \(\omega_v\) with
\(\mathbb P_g(\omega_v=j)=(1-e^{-\beta g(v)})e^{-j\beta g(v)}\), \(j\ge0\). There are a.s. finitely many occupied directions by summability. When \(g=g_\mu\), the probability of a given multiset is exactly
\[
 \mathcal Q_\beta(g)^{-1}\exp\left(-s_n\int h_{Z_\omega}\,d\mu\right).          \tag{5}
\]
For any fixed unit direction \(u\) and sufficiently small real \(\theta\),
\[
 \mathbb E_g \exp(s_n\theta h_{Z_\omega}(u))
   =\mathcal Q_\beta(g-\theta c_u)/\mathcal Q_\beta(g).
\]
Both homogeneous rates in this ratio are positive off the origin. By (4), the limiting logarithmic mgf on scale \(s_n\) is \(B(g-\theta c_u)-B(g)\), differentiable at zero with derivative \(dC_d\int c_u g^{-(d+1)}d\sigma\). Chernoff with a small fixed positive or negative \(\theta\) yields exponential concentration of \(h_{Z_\omega}(u)\) around this derivative at every fixed tolerance. These derivatives constitute the support function of the centered zonoid \(Z_g\) defined as in (2) with \(g\) in place of \(g_*\).

This upgrades to \(d_H(Z_\omega,Z_g)\) exponential concentration: first use the \(d\) coordinate directions and evenness to have a fixed radius bound for \(Z_\omega\), then use a fixed sufficiently fine finite net of sphere directions. On that radius event all support functions have a common Lipschitz bound, giving the uniform support norm from finitely many evaluations. Thus for every fixed \(\eta>0\),
\[
 \mathbb P_g\{d_H(Z_\omega,Z_g)>\eta\}\le e^{-c(g,\eta)s_n}                  \tag{6}
\]
for all sufficiently large \(n\).

## 4. Uniform count and limit shape inside \(K\)

For any feasible center and vector \(\omega\), balance gives \(\int h_{Z_\omega}\,d\mu_*\le\int h_K\,d\mu_*\). By (5), the number of feasible multisets is at most \(\mathcal Q_\beta(g_*)\exp(s_n\int h_K\,d\mu_*)\). The polynomial multiplicity of translations and (4) imply the upper logarithmic bound \(\Phi_K(\mu_*)\).

For the lower bound choose \(0<\varepsilon<1\), take \(\mu_\varepsilon=(1-\varepsilon)^{-1/(d+1)}\mu_*\) and \(g_\varepsilon=g_{\mu_\varepsilon}\). Its canonical zonoid is \(Z_\varepsilon=(1-\varepsilon)Z_*\) by (2). Let \(x_\varepsilon=(1-\varepsilon)x_*+\varepsilon x_0\). The containment \(x_\varepsilon+Z_\varepsilon+\varepsilon rB^d\subset K\) follows by convexity. For any \(\eta<\varepsilon r/2\), every \(\omega\) with \(d_H(Z_\omega,Z_\varepsilon)\le\eta\) can be placed in \(K\) for all sufficiently large \(n\) by rounding \(x_\varepsilon\) to a nearest point of the correct center coset in (3), with error at most \(\sqrt d/(2n)\). For small enough \(\eta\) the good zonotopes are full-dimensional as well. The placement chooses one distinct zonotope for each good multiset. Use (5), \(\int h_{Z_\omega}\,d\mu_\varepsilon\ge\int h_{Z_\varepsilon}\,d\mu_\varepsilon-\eta\|\mu_\varepsilon\|\), and (6). This gives
\[
 \liminf_n s_n^{-1}\log|\mathcal Z(K,n)|
  \ge B(g_\varepsilon)+\int h_{Z_\varepsilon}\,d\mu_\varepsilon
                       -\eta\|\mu_\varepsilon\|.
\]
Let \(\eta\downarrow0\), then \(\varepsilon\downarrow0\), and use the active budgets from §1. The result is \(\Phi_K(\mu_*)\), proving (1).

The same counting upper bound applied only to \(d_H(Z_\omega,Z_*)>\eta\) has the additional factor in (6) for \(g_*\). Dividing by the matching logarithmic lower estimate makes its uniform probability exponentially small. The center estimate in §1 then gives the asserted exponential concentration around \(K_*=x_*+Z_*\), including translations.

## 5. Geometric variational form and normalization check

Equivalently the growth constant in (1) is
\[
 \max_{x+Z_\nu\subset K}\ 
 \frac{d+1}{d}(dC_d)^{1/(d+1)}
       \int_{\mathbb S^{d-1}}\rho(v)^{d/(d+1)}\,d\sigma(v),                   \tag{7}
\]
where \(\nu=\rho\,d\sigma+\nu_{\rm sing}\) ranges over finite even nonnegative measures and
\(h_{Z_\nu}(u)=\int c_u(v)\,d\nu(v)\). To prove this, the pointwise Legendre inequality
\[
 \frac{d+1}{d}(dC_d)^{1/(d+1)}a^{d/(d+1)}
     \le g_* a + C_d g_*^{-d} \qquad(a\ge0)
\]
has equality precisely at \(a=d C_d g_*^{-d-1}\). Integrating and using
\(\int g_*\,d\nu=\int h_{Z_\nu}\,d\mu_*\le\int h_K\,d\mu_*\) gives (7); a nonzero singular part incurs strict inequality since \(g_*>0\). Hence (2) and its unique center give the unique maximizer even if singular generators are allowed.

In particular, the shape is affine equivariant. Under an invertible linear map \(T\) a generator direction \(v\) moves to \(Tv/|Tv|\), with weight multiplied by \(|Tv|\). The direction-map area Jacobian is \(|\det T|/|Tv|^d\), so the integral in (7) is multiplied by \(|\det T|^{1/(d+1)}\); singular parts remain singular. Translations change only the center. For the cube \([-1,1]^d\) take \(\mu\) supported equally on the \(2d\) facet normals, so \(g(v)\) is a multiple of \(\|v\|_1\), and choose its scale to make (2) have coordinate supports 1. This certificate has active balanced spanning normals and satisfies the first-order optimum inequalities, so it recovers the already known cube shape. In the notation of Bárány–Bureaux–Lund Theorem 6.2, the answer is \(h_{Z_*}(u)=\tfrac12\int_{tB_1^d}|x\cdot u|\,dx\), with \(t^{d+1}=(d+1)!2^{1-d}\), using \(\int_{B_1^d}|x_1|dx=2^d/(d+1)!\).
