# The sharp leakage scale in Totik's quantitative Gauss–Lucas theorem

Research draft, 18 December 2026. This determines the geometric order of the exact finite-degree leakage threshold, not its leading constant.

For a compact convex set \(K\subset\mathbb C\simeq\mathbb R^2\) of positive diameter \(D\), write \(K_\varepsilon=\{z:\operatorname{dist}(z,K)<\varepsilon\}\). Let \(h_K(\nu)=\max_{x\in K}\langle \nu,x\rangle\) for a unit normal \(\nu\). Define the cap width
\[
 W_K(\varepsilon)=
 \max\big\{|y_1-y_2|:\ y_1,y_2\in K,\ |\nu|=1,\ 
 \langle \nu,y_1\rangle=\langle \nu,y_2\rangle
 \ge h_K(\nu)-\varepsilon\big\},
\]
the maximum length of a chord parallel to a supporting line and no more than \(\varepsilon\) below it. The maximum exists by compactness. For each nonconstant polynomial \(P\) of degree \(N\), let \(k_K(P)\) be the number of its zeros in \(K\), with multiplicities. Put
\[
 b_K(\varepsilon)=\inf\left\{
 \frac{N-k_K(P)}{N}:\ 
 \#\{P'=0\text{ in }K_\varepsilon\}< k_K(P)-1
 \right\}
\]
(with the infimum of an empty collection read as \(1\)).

**Theorem.** For every such \(K\), including segments, and every \(0<\varepsilon\le 2^{-15}D\),
\[
 2^{-16}\frac{\varepsilon^2}{W_K(\varepsilon)^2}
 \ \le\ b_K(\varepsilon)\ \le\
 128\frac{\varepsilon^2}{W_K(\varepsilon)^2}.
 \tag{1}
\]
One may require distinct roots of \(P\) in the upper bound. The same inequalities hold in the equivalent formulation using a closed \(K_\varepsilon\), because all lower-bound contours stay strictly within distance \(\varepsilon\), and the upper-bound failures are strict.

In particular the quadratic order is sharp whenever \(K\) contains a nondegenerate segment in its boundary support line. For a disk of radius \(R\), \(W_K(\varepsilon)^2=4\varepsilon(2R-\varepsilon)\) for \(0<\varepsilon<R\), so the threshold instead has linear order \(\varepsilon/R\). The theorem distinguishes all intermediate geometries through the actual cap width, without any differentiability or curvature hypothesis.

**Prior work and exact scope.** [Richards, arXiv:1706.05410](https://arxiv.org/abs/1706.05410) posed the original fixed-\(\varepsilon\) existence conjecture, [Richards–Steinerberger (2019), §1](https://arxiv.org/pdf/1810.03050#page=2) proved it up to a logarithmic loss and mentioned Totik's solution in a footnote, and [Totik, *Ark. Mat.* 60 (2022), 195–212, Theorems 1–2](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2022/0060/0001/ARKIV-2022-0060-0001-a009.pdf#page=2) proved the conjecture and gave the general exact-count scale bounds \(c\varepsilon^2/D^2\) and \(C_K\varepsilon\) on the permissible fraction of exterior roots. Totik also used a three-location polynomial in the segment case with the exterior location fixed and obtained a linear upper bound there [p. 210](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2022/0060/0001/ARKIV-2022-0060-0001-a009.pdf#page=16). We use his small-component lemma and contour comparison, replace their diameter-based margin by a cap-geometric one, and place the exterior pole at distance comparable to \(\varepsilon\), not fixed. This answers the scale gap for the threshold requiring the exact \(k_K(P)-1\) count. It makes no claim about optimal constants or Totik's separate relaxed \((1+o(1))k_K(P)\) criterion.

## 1. A geometric description of the support margin

For unit \(\nu\), \(x\in K\) with \(\langle\nu,x\rangle=h_K(\nu)\), and \(y\in K\), write \(d=\langle\nu,x-y\rangle\) and \(t=|\operatorname{proj}_{\nu^\perp}(y-x)|\). Set \(L=\max t^2/(\varepsilon+d)\) over these choices. We claim
\[
 D/8\le L\le 16 W_K(\varepsilon)^2/\varepsilon,
 \qquad W_K(\varepsilon)^2\le 8\varepsilon L .
 \tag{2}
\]
Take a diameter pair and a unit \(\nu\) perpendicular to their difference. Their tangential coordinates differ by \(D\), so at least one has \(t\ge D/2\) from any \(\nu\)-support point; also \(d\le D\), giving \(L\ge D/8\) for \(\varepsilon\le D\). Likewise, for a maximal width chord at depth at most \(\varepsilon\), one endpoint has \(t\ge W_K(\varepsilon)/2\), proving the last inequality.

For the remaining inequality choose any support pair with \(t>0\), use coordinates \((s,v)\) with \(x=(0,0)\) and \(K\subset\{v\le0\}\) so \(y=(t,-d)\). On the whole horizontal projection of \(K\) let \(f(s)=-\max\{v:(s,v)\in K\}\), a convex function. On \([0,t]\) it satisfies \(f(0)=0\), \(0\le f\le d\). On \([0,t/2]\) its right derivative at zero is nonnegative and finite, and its left derivative at \(t/2\) is at most \(2d/t\). Partition this interval into \(J=\max(1,\lceil\sqrt{d/\varepsilon}\rceil)\) equal intervals. On some interval \([a,b]\) the derivative spread \(f'_-(b)-f'_+(a)\) is at most \(2d/(tJ)\), by monotonicity (jumps at partition points only improve the sum bound).

The secant slope \(q=(f(b)-f(a))/(b-a)\) lies between those derivatives. The convex function \(f(s)-qs\) attains its global minimum on the horizontal projection at some \(s_0\in[a,b]\): the subdifferential brackets \(q\) there, including either endpoint. Consequently the line parallel to the chord from \((a,-f(a))\) to \((b,-f(b))\) and touching \((s_0,-f(s_0))\) supports \(K\). Both chord endpoints have the same perpendicular depth below it, at most
\[
 [f'_-(b)-f'_+(a)] (b-a)\le d/J^2\le\varepsilon.
\]
Indeed the vertical gap is this difference of \(f(s)-qs\), and the perpendicular gap is no greater. This chord has length at least \(t/(2J)\). Since \(J^2\le4(1+d/\varepsilon)\), this gives \(W_K(\varepsilon)^2\ge \varepsilon t^2/[16(\varepsilon+d)]\). Taking the maximum proves (2). In particular \(W_K(\varepsilon)^2\ge \varepsilon D/128\).

## 2. Lower bound: a contour clear of large exterior Cauchy field

Write \(P=P_iP_o\), with \(n\) interior-group roots (all roots in \(K\)), and \(m=N-n\) exterior roots, counted with multiplicity. Trivial cases \(m=0\) or \(n\le1\) follow from Gauss–Lucas or the count itself. Denote the logarithmic derivatives \(F_i=P_i'/P_i\), \(F_o=P_o'/P_o\).

For \(z\) with \(\varepsilon/3\le\operatorname{dist}(z,K)=r\le2\varepsilon/3\), projection onto \(K\) gives \(z=x+r\nu\) where \(x\) supports \(K\) in direction \(\nu\). Write \(\nu\) as a unit complex number. For each inner-group zero \(y\) the rotated real part is
\[
 \Re\frac{\nu}{z-y}=\frac{r+d}{(r+d)^2+t^2}
 =\frac1{r+d+t^2/(r+d)}\ge \frac1{17L}.
\]
Here \(r+d\le5D/3\le(40/3)L\) and \(t^2/(r+d)\le3L\) by (2). Hence \(|F_i(z)|\ge n/(17L)\).

Assume \(m/N\le2^{-16}\varepsilon^2/W_K(\varepsilon)^2\). The bound \(W_K(\varepsilon)^2\ge\varepsilon D/128\) gives \(m/N<1/2\), so
\[
 m/n\le2^{-15}\varepsilon^2/W_K(\varepsilon)^2
 \le \varepsilon/(2048 L).
\]
Choose a regular level \(\lambda\in(n/(68L),n/(51L))\) of \(|F_o|\). Such a level exists since a nonconstant rational \(F_o\) has only finitely many critical points, and the levels are positive. Include poles as points of infinite absolute value. By [Totik's Lemma 3, p. 197](https://intlpress.com/site/pub/files/_fulltext/journals/arkiv/2022/0060/0001/ARKIV-2022-0060-0001-a009.pdf#page=3), each component of \(\{|F_o|>\lambda\}\) has diameter at most \(4m/\lambda<\varepsilon/3\). This lemma applies to the finite positive measure assigning each exterior root its multiplicity. The closed set \(\{|F_o|\ge\lambda\}\) is compact. Its components are the closures of those open components: regularity makes the level a compact smooth curve manifold, with exactly one superlevel side locally, so distinct closures do not touch; there are finitely many components. The same diameter bound holds for the closures.

Set \(A=\{z:\operatorname{dist}(z,K)\le\varepsilon/3\}\). Add to \(A\) all closed superlevel components that intersect \(A\), giving a compact set \(A'\) entirely within \(K_{2\varepsilon/3}\). The other components are finitely many compact sets disjoint from \(A'\). Take a smooth relatively compact open neighborhood \(\mathcal U\) of \(A'\) inside \(K_{2\varepsilon/3}\), avoiding all those other components. For example, choose a smooth cutoff identically one near \(A'\) and supported in this open complement, then a regular superlevel. Its boundary is in the stated annular zone and avoids the whole closed superlevel set. Thus \(|F_o|<\lambda<|F_i|\) everywhere on \(\partial\mathcal U\).

By the argument principle (integrating on all oriented boundary components), \(F_i+F_o\) and \(F_i\) have the same number of zeros minus poles inside \(\mathcal U\). For a logarithmic derivative \(P'/P\) this difference is precisely the number of zeros of \(P'\) minus the number of zeros of \(P\), each counted with multiplicity, even at a common zero. By classical Gauss–Lucas all \(n-1\) zeros of \(P_i'\) lie in \(K\), so this difference is \(-1\) for \(F_i\). Since \(\mathcal U\) contains at least the \(n\) roots in \(K\), it contains at least \(n-1\) zeros of \(P'\). This proves the lower bound.

## 3. Upper bound: two interior clusters and a scaled exterior pole

Rotate and translate so a cap-width chord has endpoints \(\pm a-i d_0\), with \(a=W_K(\varepsilon)/2>0\), \(0\le d_0\le\varepsilon\), and \(K\subset\{\Im z\le0\}\). Put \(B=8\varepsilon\) and \(\zeta=z+i d_0\). The restriction on \(\varepsilon/D\) and (2) imply \(W_K(\varepsilon)\ge16\varepsilon\), so \(\eta=B^2/(4a^2)\le1/4\). Choose positive integers \(\ell,m\) with \(\eta<\rho=m/(2\ell)<2\eta\le1/2\). Consider
\[
 P(z)=(\zeta-a)^\ell(\zeta+a)^\ell(\zeta-iB)^m.
\]
The endpoints are its \(n=2\ell\) roots in \(K\), while the exterior root position has imaginary part \(B-d_0\ge7\varepsilon\). The derivative inherits \(\ell-1\) zeros at each endpoint and \(m-1\) at the exterior position. Its two other zeros are the roots of
\[
 (1+\rho)\zeta^2-iB\zeta-\rho a^2=0.
\]
None is a root position (substitution of \(\pm a,iB\) shows this); their discriminant \(4(1+\rho)\rho a^2-B^2\) is positive by \(\rho>\eta\). Both have imaginary part \(B/[2(1+\rho)]\) in the \(\zeta\) variable, hence imaginary part \(>5\varepsilon/3\) in \(z\). They are strictly outside \(K_\varepsilon\). It follows that \(P'\) has exactly \(n-2\) zeros in \(K_\varepsilon\), and its leak fraction is
\[
 m/(2\ell+m)<\rho<2\eta=128\,\varepsilon^2/W_K(\varepsilon)^2 .
\]
To make \(P\) have distinct roots, perturb each inner cluster into distinct points of the chord near its endpoint, and the outer cluster into distinct points near its exterior position. For sufficiently small perturbations all root memberships remain as prescribed, and the derivative count is unchanged by continuity of polynomial zeros with multiplicity and the strict distance gap. This also works for a segment \(K\).
