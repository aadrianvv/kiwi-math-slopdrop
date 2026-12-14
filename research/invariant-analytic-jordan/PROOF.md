# A non-injective analytic invariant Jordan curve is algebraic except for Lattès maps

Research draft.

**Theorem.** Let $f$ be a rational map of degree at least two and let $C$ be a nonsingular real-analytic Jordan curve on the Riemann sphere. Assume
$$
 f(C)=C,\qquad f|_C\ \text{is not injective}.
$$
Then $f$ is a Lattès map or $C$ is algebraic (it lies on a real algebraic curve).

This addresses [Eremenko's Question 3](https://www.math.purdue.edu/~eremenko/dvi/invariant.pdf#page=2) with invariance taken to mean **onto itself**. We impose no repelling-point, Julia-set, critical-point or parabolic-point hypotheses. We do not address irrational-rotation homeomorphisms. The equality $f(C)=C$ is important; the argument does not apply to proper forward images.

The question of analytic invariant curves goes back to Fatou. In [Eremenko, Fund. Math. 219 (2012), Theorem 1 and Corollary, p. 264](https://www.impan.pl/shop/en/publication/transaction/download/product/88356#page=2), the hypothesis of a repelling periodic point is supplemented by **either** (a) an exclusion of critical or neutral rational fixed points, **or** (b) containment in the Julia set. His examples also explain the Lattès exception. We use his idea of a non-injective real Poincaré parametrization and a descent to a non-hyperbolic surface. The changes are to admit a parabolic parametrization, force repetition using the topology of all fixed-point gaps (including the degree-zero case), and perform descent by joint image germs. [Sun, arXiv:2611.26184](https://arxiv.org/abs/2611.26184), studies curves arising from rational semiconjugacies, not the removal of the hypotheses above.

## 1. Two parametrizations

Write $R=f^n$, $n\ge1$. Let $p$ be fixed by $R$ on $C$, and suppose that **on one side** near $p$, $R$ moves points away from $p$ into that same side. Take a local holomorphic coordinate $x$ straightening $C$, with $p=0$ and chosen side $x>0$. Thus $R$ has a real germ with $R(x)>x$ there. There is a nonconstant meromorphic function $F$ in the plane and a real affine map $T$ such that
$$
 F\circ T=R\circ F,\qquad F(\mathbb R)\subset C.                    \tag{1}
$$
In addition:

* If $R'(0)=\lambda>1$, use $T(t)=\lambda t$. The ordinary Poincaré function is univalent near zero and parametrizes the chosen side for small $t>0$. Indeed the real local linearizer gives the germ, which extends by (1) using inverse dilations.
* If $R'(0)=1$, use $T(t)=t+1$. A repelling Fatou parametrization is univalent on a leftward cone containing the far negative ray, and parametrizes the chosen side as $t\to-\infty$ there.

Here and below the local parametrizations are mapped back to the sphere. For both cases the inverse iterates under $T$ of any two finite points eventually belong to a common region of univalence of $F$.

Here are construction details for the second case to ensure the real and univalence conventions. Write $R(x)=x+c x^{m+1}+\cdots$, $m\ge1$, $c>0$. In $u=1/(mc x^m)$ with the positive branch, the local inverse of $R$ acts on a sufficiently far right half-plane as
$$
 A(u)=u+1+\sum_{j\ge1}a_j u^{-j/m}
$$
with convergent real expansion and $\Re A(u)>\Re u+1/2$. Choose
$$
 B(u)=u+\sum_{j=1}^{m-1} b_j u^{1-j/m}+b_m\log u
$$
so $E=B\circ A-B-1=O(|u|^{-1-1/m})$. Indeed the coefficient of $u^{-j/m}$ is adjusted successively by $(1-j/m)b_j$ for $j<m$, then by $b_m$. The function
$$
 W=B+\sum_{\ell\ge0}E\circ A^\ell
$$
satisfies $W\circ A=W+1$ and is real on the real axis. The sum correcting $B$ is $O((\Re u)^{-1/m})$ by comparison with the corresponding series of positive real powers. By Cauchy's estimate $W'=1+o(1)$ uniformly as $\Re u\to+\infty$, so $W$ is univalent on a far right half-plane. Its image includes a truncated cone $\Re v>V,\ |\Im v|<\Re v$, by $W(u)=u+o(|u|)$ and Rouché on $|u-v|=\Re v/2$. Use
$$
 x(t)=(mc W^{-1}(-t))^{-1/m}
$$
on the opposite cone. This gives (1) where $t,t+1$ belong to that cone; shifting left and applying iterates of $R$ gives the required meromorphic extension. Real points remain on $C$.

## 2. Repetition on the real line

We show that for some iterate and side the parametrization in §1 is not injective on $\mathbb R$. Assume otherwise.

First, $f|_C$ has a periodic point. A circle map without one must have degree one, by the intermediate value theorem applied to a lift minus the identity. In a regular analytic circle parametrization all critical points are non-flat and isolated. In degree one non-injectivity forces a turning point, and [Malta, On Denjoy's theorem for endomorphisms, Theorem B, p. 260](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F76C6C64A8A8BB63E8BB3AB8F6874280/S0143385700003436a.pdf/div-class-title-on-denjoy-s-theorem-for-endomorphisms-div.pdf#page=2) gives periodic points.

For **any** $R=f^n$ with a fixed point on $C$ there are finitely many such points. Call the complementary open arcs gaps. If one endpoint moves points into a gap away from itself locally, as in §1, then $R$ maps this gap increasingly homeomorphically onto itself. Indeed the chosen real half-line $(0,\infty)$ in the dilation case or the full real line in the translation case traces an injective arc from that endpoint. By (1) the map acts increasingly and bijectively on this arc with no fixed point. Its far end exists by circular order and is fixed by continuity. Hence the whole gap is traced. This argument also allows coinciding endpoints.

Orient $C=\mathbb R/\mathbb Z$ and write a gap as $(a,b)$ in a lift. Normalize the lift $H$ of $R|_C$ by $H(a)=a$. The function $H(x)-x$ misses the integers on the gap, so $H(b)-b$ is $-1,0$ or $1$.

* If this number is $0$, then either the left or the right endpoint has the outgoing side just considered, according to the sign on the gap. Thus the gap is mapped homeomorphically onto itself, and we call it regular.
* If this number is $1$, the left endpoint has an outgoing side, so this gap too would be mapped increasingly onto itself, contradicting $H(b)=b+1$.
* Otherwise call the gap exceptional.

Summing gives
$$
 \deg(R|_C)=1-\#\{\text{exceptional gaps}\}.                       \tag{2}
$$
Take $R$ an even iterate fixing a periodic point, with nonnegative derivative at that point (twice a multiple of the period suffices). Its circle degree is nonnegative. If there is no exceptional gap it is a homeomorphism, impossible since $f|_C$ is not injective. Thus its degree is zero, with exactly one exceptional gap.

**The exceptional gap forces a two-cycle.** Put this gap at $(0,l)$, $0<l\le1$. There $x-1<H(x)<x$, with $H(0)=0$, $H(l)=l-1$. Put $m=\min_{[0,l]} H$, $M=\max_{[0,l]} H$, so $-1<m\le0\le M<l$. The rest of the circle maps onto itself, so the gap must cover itself modulo one. This requires $M\ge m+1$, since otherwise there are uncovered points of $(0,l)$ between $M$ and $m+1$. At a minimum and a maximum we therefore have
$$
 0<x_-<m+1\le M<x_+<l.
$$
The two closed intervals $[0,x_-]$ and $[x_+,l]$ each map over the other, by the endpoint values of the lift. If $l=1$ the two end points represent the same fixed point. In that case first trim the intervals to $[\varepsilon,x_-]$, $[x_+,1-\varepsilon]$: the same covering follows from $H(\varepsilon)>-\varepsilon$, $H(1-\varepsilon)<\varepsilon$ for small positive $\varepsilon$, since at the unique fixed point the derivative is nonnegative. Thus we have disjoint closed intervals covering each other. More explicitly, use the two real branches $H+1$ from the left to the right and $H$ from the right to the left; in each interval one can restrict to a closed subinterval mapping onto the opposite interval by taking successive endpoint crossings. The intermediate value theorem for the return gives an exact two-cycle in the gap. The two disjoint covering intervals preclude a fixed point of $R$ for this two-cycle.

Consequently, replacing $R$ by $R^2$ if necessary, we may assume it has at least two fixed points and still has degree zero. The preceding argument again gives an exact two-cycle. Now apply (2) to $R^2$. The complement $J$ of its single exceptional open gap is a nontrivial closed arc containing every fixed point of $R^2$. On $J$, $R^2$ is a homeomorphism onto $J$ preserving every regular gap. In fact $R(J)=J$: $R$ is injective on $J$, permutes the fixed points of $R^2$, and sends each regular gap onto a gap of $R^2$. For the last assertion, an interior point cannot map to a fixed point of $R^2$, by commutation and injectivity on $J$. Moreover the image gap is again regular, since $R^2$ on it is conjugate to $R^2$ on the original gap. This proves $R(J)\subset J$ and $R^2(J)=J$ gives equality. But a homeomorphism of an interval with two or more fixed points is increasing, so cannot have that two-cycle. This contradiction proves the required repetition.

## 3. Descent by image germs

Fix $R,F,T$ with this repetition. For any meromorphic function $b$ write $b^*(z)=\overline{b(\bar z)}$. Consider
$$
 P=(F,F^*):\mathbb C\longrightarrow\widehat{\mathbb C}^2,\qquad
 P\circ T=(R,R^*)\circ P .
$$
Identify parameters if the **point and irreducible image germ** traced by $P$ there coincide. We record why the quotient is a Riemann surface $S$. Locally in source and target coordinates the map can be written $(t^k,\sum_{j\ge1}a_j t^j)$. After dividing the exponents by their common divisor $b$ (of $k$ and all $j$ with $a_j\ne0$), the resulting map in the parameter $t^b$ is one-to-one in a small disk: compare the finitely many rotations fixing its first coordinate, none of the nontrivial ones preserving the entire second series. This gives a primitive disk parametrization of the local image. Two primitive parametrizations of the same germ differ by a biholomorphic reparametrization, since the change and its inverse are holomorphic on a punctured neighborhood and extend across the center by removability.

Thus in the quotient topology the projection $G:\mathbb C\to S$ is open: each sufficiently small disk about a representative covers a neighborhood in the primitive disk, and representatives of the same germ yield the same primitive disk locally. Distinct germs through the same point have representatives meeting only at that point after shrinking, by isolated intersection of distinct irreducible curve germs, so the quotient is Hausdorff. It is second-countable by openness. The primitive disk charts now give the complex structure; $G$ is locally a power map. In particular $P=(h,h_2)\circ G$ for holomorphic sphere-valued maps on $S$. The surface is non-hyperbolic by uniformization and Liouville's theorem applied to a lift of $G$.

The map $G$ is not injective. Indeed at every real parameter the image germ of $P$ is the local graph of $z\mapsto\bar z$ on $C$ analytically continued in $z$ (in local charts). This follows by straightening $C$ and the identity theorem, also at critical parameters. Hence the real repetition gives equality in $S$.

The map $T$ descends to a surjective holomorphic endomorphism $g$ of $S$, since the finite ambient map $(R,R^*)$ takes equal germs to equal germs. Holomorphy follows from the local power charts: a holomorphic map constant on the fibers of $t\mapsto t^b$ factors holomorphically through it. In particular
$$
 G\circ T=g\circ G,\qquad h\circ g=R\circ h.                        \tag{3}
$$
The endomorphism $g$ is not injective: otherwise any equality of $G$-values would persist under all inverse iterates of $T$, contradicting the common univalence in §1.

Also $g$ has valence at most $(\deg R)^2$. For a target point of $S$ whose two projected coordinates avoid the corresponding critical values, its image germ has at most $(\deg R)^2$ inverse germs under $(R,R^*)$, each accounting for at most one point of $S$ by the equivalence used. These targets are dense, so the bound holds for distinct preimages of every point by openness.

## 4. Algebraicity or Lattès

If $S$ is compact then $h,h_2$ are algebraically dependent. Otherwise $S$ is conformally $\mathbb C$ or $\mathbb C^*$, and $g$ extends across the missing points to a rational map of degree at least two by the valence bound, Picard's theorem and non-injectivity. Its missing points are exceptional for the rational map: their full backward orbits stay among the missing points. If both $h,h_2$ extend rationally, we again have algebraic dependence. In fact either both extend or neither does, since conjugation of the parameter induces an anticonformal involution of $S$ interchanging their conjugates, which in these two models extends to the sphere.

Algebraic dependence gives a nonzero polynomial vanishing on $(z,\bar z)$ for $z$ in an arc of $C$ by (1), hence on $C$ by real analyticity, using projective charts if necessary. Taking a real or imaginary part in real coordinates gives the asserted real algebraic containment.

In the remaining case apply [Buff–Epstein, From local to global analytic conjugacies, Theorem 2](https://www.math.univ-toulouse.fr/~buff/Preprints/Conjugacy/Conjugacy.pdf#page=3), a theorem credited there to Eremenko. In (3), $g$ and $R$ are rational of degree at least two, and $h$ restricted to the complement of the exceptional set of $g$ is a non-rational analytic semiconjugacy. Thus $R=f^n$ is an integral Lattès map.

For completeness this implies $f$ itself is Lattès. Let $\pi:\mathbb C\to\widehat{\mathbb C}$ be the crystallographic quotient for $R$, with $v(x)$ the common local degree over $x$. Writing $e_b$ for local degree, the affine lift gives $v(Rx)=e_R(x)v(x)$. By commutation,
$$
 \rho(x)=\frac{v(fx)}{e_f(x)v(x)}\quad\text{satisfies}\quad \rho(Rx)=\rho(x).
$$
It is one except on a finite set. No nonempty finite set can be completely invariant under $R$: on such a set $R$ would permute points of full local degree, impossible by the relation for $v$. Thus $\rho=1$ everywhere. Consequently $f\circ\pi$ lifts through $\pi$ to an entire map $L$. Indeed off the discrete preimages of the branch values this is the usual covering lift: a small loop about each deleted point maps to a loop of multiplicity $v$ at the corresponding branch value, with trivial monodromy, and these loops generate the fundamental group. The lifts extend over the deleted points by the local power models (or by first passing through the compact torus quotient). For each period of the translation lattice, translating the argument of $L$ changes $L$ by a deck isometry. Thus $|L'|$ is periodic and bounded, so $L$ is affine. The deck changes for periods must then be translations, and $L$ descends to the torus, giving the required Lattès representation.
