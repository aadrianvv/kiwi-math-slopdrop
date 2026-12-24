# The Comets–Popov annular entrance measure is uniformly Lipschitz after normalization

**Research draft, 19 December 2026.** This proves the exponent-one conjecture immediately following Proposition 1.3 of [Comets–Popov, *The vacant set of two-dimensional critical random interlacement is infinite*, arXiv:1606.05805 (2016; journal 2017), p. 6](https://arxiv.org/pdf/1606.05805#page=6), in all dimensions requested. It also proves [Popov's January 2016 question with a conditional entrance probability](https://mathoverflow.net/questions/228982/regularity-of-the-entrance-measure-of-srw/251488). The original paper proves a Hölder exponent \(\beta>0\). The improvement below does not require exponent one in discrete boundary Harnack: subtracting the smooth continuum quotient produces a summable scale decomposition.

## 1. Statement

Let \(S\) be nearest-neighbor simple random walk on \(\mathbb Z^d\), \(d\ge2\), with Euclidean lattice balls \(B(r)=\{a:|a|\le r\}\) and inner graph boundary \(\partial B(r)\). Let \(hm_n(y)\), \(y\in\partial B(n)\), be the harmonic measure on \(B(n)\) from infinity (conditioning on a hit in transient dimensions). Fix \(c>1\) and a positive macroscopic margin \(\delta\) from both boundary spheres. Given \((1+\delta)n\le |x|\le(c-\delta)n\), put
\[
  H_n(x,y)=\mathbb P_x\bigl(S_{\tau_{B(n)}}=y,\ \tau_{B(n)}<\tau_{\partial B(cn)}\bigr).
\]
Here and throughout the stopped boundary is the union of the designated **inner and outer** lattice spheres: the walk stops at its first entrance to \(B(n)\) or first hit of \(\partial B(cn)\), whichever comes first. This is the intended first-hit convention, stated explicitly in the author's 2016 question and used in (59) and the reversibility argument for (55) of the paper. This specification avoids identifying the two designated boundaries with the abstract internal graph boundary of their union with the annular interior, which can differ at lattice corners. For example, take any positive Pell solution \(n^2-2M^2=1\) and \(y=(M,M,0,\ldots,0)\). Then \(y\in\partial B(n)\), but each neighboring point of \(B(n)\) still has a neighbor outside it, so \(y\) is not in the inner part of the abstract annular graph boundary. This makes the distinction substantive even along arbitrarily large radii.

For a constant \(C=C(d,c,\delta)\), for all sufficiently large \(n\), all the indicated \(x\), and all \(y,z\in\partial B(n)\),
\[
 \left|\frac{H_n(x,y)}{hm_n(y)}-\frac{H_n(x,z)}{hm_n(z)}\right|
 \le C\frac{|y-z|}{n}.                                                     \tag{1}
\]
The same conclusion holds when \(H_n\) is divided by the total chance of hitting the inner sphere first. For example, take \(c=4\) and \(|x|\in(2n-1,2n]\) in the author's question. The margins in the published Proposition 1.3 are a special case, by taking \(\delta\le\min(2\varepsilon,c\varepsilon)\).

## 2. Boundary flux and smooth approximations

Write \(L=P-I\) for the lattice generator, and \(G_D\) for the discrete-time Green function killed on leaving \(D\). Put \(K=B(n)\), and let \(D\) denote the annular interior with the stated killing convention. Define the positive exterior harmonic function \(v\), set to zero on \(K\), by
\[
 v(a)=
 \begin{cases}
  \mathbb P_a(\tau_K=\infty),&d\ge3,\\
  \frac{\pi}{2}\bigl[a_2(a)-\mathbb E_a a_2(S_{\tau_K})\bigr], &d=2,
 \end{cases}
\]
where \(a_2\) is the potential kernel with \(La_2=\mathbf1_{\{0\}}\) and \(a_2(b)=(2/\pi)\log|b|+\kappa+O(|b|^{-2})\). For \(y\in\partial K\) put \(A_y=\{a\sim y:a\notin K\}\) and \(W_y=(2d)^{-1}\sum_{a\in A_y}v(a)\). In \(d\ge3\), \(W_y\) is the equilibrium mass at \(y\), hence \(hm_n(y)=W_y/\operatorname{cap}(K)\). In \(d=2\), \(hm_n(y)=(2/\pi)W_y\). Indeed, for \(a,b\notin K\), the planar killed Green identity is
\[
 G_{K^c}(a,b)=a_2(a)-\mathbb E_a a_2(S_{\tau_K})
             +\mathbb E_a a_2(S_{\tau_K}-b)-a_2(a-b).
\]
This follows by first killing at \(0\in K\), for which the Green function is \(a_2(a)+a_2(b)-a_2(a-b)\), then applying the strong Markov property at \(\tau_K\). As \(b\to\infty\), the last two terms cancel to \(o(1)\). The flux into \(K\) of the symmetric killed Green function gives the claimed harmonic measure. Positivity of the planar \(v\) also follows by stopping its correction of \(a_2\) on a large outer sphere: \(v(a)=\lim_{R\to\infty}\log R\,\mathbb P_a(\tau_{\partial B(R)}<\tau_K)\), and the lower bound in (3) below makes positivity quantitative. The Green, potential-kernel, and difference estimates used here are collected in [Lawler–Limic, *Random Walk: A Modern Introduction*](https://www.cambridge.org/core/books/random-walk-a-modern-introduction/7DA2A372B5FE450BB47C5DBD43D460D2), Theorems 4.3.1, 4.4.4 and 6.3.8, and §4.6.

Set \(u(a)=n^{d-2}G_D(a,x)\) and \(u=0\) on the killing boundary. Reversal of paths gives \(H_n(x,y)=(2d)^{-1}n^{2-d}\sum_{a\in A_y}u(a)\). Consequently \(H_n(x,y)/hm_n(y)\) is a factor \(b_{n,d}\), independent of \(x,y\), times \(\sum_{A_y}u/\sum_{A_y}v\). In the plane the factor is \(\pi/2\); in \(d\ge3\) it is \(n^{2-d}\operatorname{cap}(K)\), bounded above and below by constants (indeed [Comets–Popov, (15)](https://arxiv.org/pdf/1606.05805#page=7) gives its limit with error \(O(1/n)\)).

Choose \(0<\eta<\delta/10\). For \(q=x/n\), let \(U_q(\zeta)\) be the continuum Dirichlet Green function in \(1<|\zeta|<c\) with pole \(q\), for generator \(\Delta/(2d)\). Let \(V(\zeta)=1-|\zeta|^{2-d}\) in \(d\ge3\), and \(V(\zeta)=\log|\zeta|\) in \(d=2\). On the inner collar \(1\le|\zeta|\le 1+3\eta\), these functions are smooth up to the sphere with uniformly bounded fixed derivatives; both vanish at radius one and \(V\) has strictly positive radial derivative there. Their quotient \(\varphi_q=U_q/V\) therefore extends smoothly across that sphere by factoring out the signed radial distance in numerator and denominator. In formulas on the lattice use \(\bar U(a)=U_q(a/n)\), \(\bar V(a)=V(a/n)\), and \(\phi(a)=\varphi_q(a/n)\), taking such smooth extensions near the inner boundary. On the collar,
\[
  |u-\bar U|+|v-\bar V|\le C/n,\quad
  |\phi(a)-\phi(b)|\le C|a-b|/n,\quad
  |L\bar U|+|L\bar V|+|L\phi|\,n^{-2}\le C n^{-4}.                           \tag{2}
\]
In the last bound \(a\) is outside \(K\), and there is no pole in the collar.

Here are the approximation details. For \(d\ge3\) apply optional stopping to the lattice fundamental solution \(g(a)\) at \(\tau_K\) (and then take the outer radius to infinity); at the inner entrance, \(g(S_{\tau_K})=a_d n^{2-d}(1+O(n^{-1}))\). Its usual asymptotic \(g(b)=a_d|b|^{2-d}(1+O(|b|^{-2}))\) gives the estimate for \(v\). In the plane, all first entrances have radius in \([n-1,n]\), so the explicit formula for \(v\) gives the estimate directly. To approximate \(u\), write the killed Green function as the full-space fundamental solution \(\Phi_n(a-x)\) minus its expected exit value. Use \(\Phi_n=n^{d-2}g\) in \(d\ge3\) or \(\Phi_n=-a_2+(2/\pi)\log n+\kappa\) in \(d=2\) (the added constant cancels). The arguments at exit and in the inner collar are at distance at least a constant times \(n\) from \(x\). There \(\Phi_n\) is uniformly \(O(n^{-1})\)-close to the continuum fundamental solution on the rescaled points. Its continuum harmonic extension from the two spheres is smooth up to both spheres with uniformly bounded derivatives, since \(q\) is in a fixed compact subannulus. Use a smooth extension one lattice spacing past the spheres: the boundary discrepancy at actual discrete exits is \(O(n^{-1})\), and the accumulated interior finite-difference defect is \(O(n^{-4})\mathbb E\tau_D=O(n^{-2})\). Here \(\mathbb E\tau_D\le Cn^2\) by the martingale \(|S_k|^2-k\). This proves the first inequality of (2); the derivative and defect inequalities follow from Taylor's formula and the harmonicity of \(U_q,V\) on the collar. Uniform smoothness follows from smooth Dirichlet regularity on the fixed concentric annulus, where the boundary data of the fundamental solution are smooth uniformly in \(q\).

In addition, with \(s(a)=1+|a|-n\) for \(a\notin K\) in the collar, one has
\[
 v(a)\asymp s(a)/n.                                                        \tag{3}
\]
For \(s(a)\) larger than a fixed constant this follows from (2) and the derivative of \(V\). For bounded \(s(a)\), take a fixed number of outward nearest-neighbor steps in a coordinate with \(|a_j|\ge |a|/\sqrt d\), staying outside \(K\). The endpoint is a bounded radial distance above the preceding cutoff, and harmonicity and nonnegativity give the lower bound at \(a\); (2) gives the upper bound. Nonnegativity in the planar case is immediate from the stopped outer-sphere formula above.

## 3. The residual is small per dyadic shell

Let \(D_0\) be the exterior of \(K\) stopped at the inner boundary and at a collar sphere of radius \((1+\eta)n\). Put \(h=u-\phi v\) there. It vanishes on the inner killing boundary, and \(|h|\le C/n\) on the outer collar boundary by (2). The key inhomogeneous bound is
\[
                  |Lh(a)|\le \frac{C}{n^2s(a)},\qquad a\in D_0.             \tag{4}
\]
To see it, put \(e=v-\bar V\). For adjacent \(a,b\) with \(a\in D_0\),
\[
                    |e(a)-e(b)|\le C/(ns(a)).
\]
At bounded depth this is (2) and the smooth inner extension. Otherwise take a lattice ball of radius a small fixed multiple \(R\asymp s(a)\) around \(a\), wholly outside \(K\) and in the wider collar. The defect \(Le=-L\bar V\) is \(O(n^{-4})\). Subtract its zero-boundary Poisson solution on the local ball, of supremum norm \(O(R^2n^{-4})\) by the exit-time bound; the difference is discrete harmonic with supremum norm \(O(n^{-1})\). The standard interior first-difference estimate bounds its increment by \(C/(nR)\). For the subtracted part, the crude increment bound \(O(R^2n^{-4})\) suffices because \(R\le Cn\).

Since \(u,v\) are harmonic on \(D_0\) and \(\bar U=\phi\bar V\), the exact lattice product rule now gives
\[
 Lh=-L\bar U+\phi L\bar V-e L\phi
        -\frac1{2d}\sum_{b\sim a}(e(b)-e(a))(\phi(b)-\phi(a)).
\]
The first terms are \(O(n^{-4}+n^{-3})\). The increment product is \(O(1/(n^2s(a)))\), proving (4).

Write \(G_0=G_{D_0}\). Let \(H\) be the harmonic extension of the boundary data of \(h\) on \(D_0\). Since \(|h|\le Cv/n\) on that boundary by (3), the maximum principle gives \(|H|\le Cv/n\). The remaining part is the Green potential \(h=H-G_0 Lh\). At an entrance \(y\), form the normalized Green kernel
\[
 {\cal G}_y(w)=\frac{\sum_{a\in A_y}G_0(a,w)}{\sum_{a\in A_y}v(a)}
              =\sum_{a\in A_y}\frac{v(a)}{\sum_{b\in A_y}v(b)}
                    \frac{G_0(a,w)}{v(a)}.
\]

We use the following two bounds, proved next, with \(\rho=|y-z|\ge1\), \(r=1+|w-y|\), and an exponent \(\beta>0\):
\[
 \begin{split}
  {\cal G}_y(w)&\le C n\,s(w)r^{-d},\\
  |{\cal G}_y(w)-{\cal G}_z(w)|
      &\le C n\,s(w)r^{-d}(\rho/r)^\beta\qquad(r\ge C_0\rho).
 \end{split}                                                               \tag{5}
\]
Together with (4), each dyadic shell about \(y\) has absolute Green-potential contribution at most \(C/n\): there are \(O(r^d)\) sites and the depth cancels. In the union of the two \(C_0\rho\)-neighborhoods, separately sum the kernels about their own centers to obtain \(C(1+\log(2+\rho))/n\). Outside that union the difference estimate contributes at most \(C/n\) because the additional factor forms a summable geometric series. The term \(H\) contributes at most \(C/n\) to each normalized boundary flux. Finally the flux of \(\phi v\) is a \(v\)-weighted average of \(\phi(a)\) for \(a\sim y\) and differs from \(\phi(y)\) by at most \(C/n\). This proves (1), as \(1+\log(2+\rho)\le C\rho\) for \(\rho\ge1\). The case \(y=z\) is exact. The conditional form follows by dividing by the chance of hitting the inner sphere first, bounded below uniformly: its continuum counterpart has a positive minimum on the prescribed compact subannulus, and the same Taylor, boundary, and exit-time argument as in (2) gives uniform \(O(n^{-1})\) approximation.

## 4. Killed-Green bounds and oscillation: proof of (5)

We use the lattice boundary Harnack inequality of [Mustapha–Sifi, Theorem 2.3](https://arxiv.org/pdf/1901.00637#page=7). At every point of the sphere, a signed coordinate with normal component at least \(1/\sqrt d\) represents the exterior locally as the epigraph of a graph of uniformly bounded slope, within a ball of radius \(c_d n\). Extend that graph with the same slope bound if desired to apply their locally tested inequality for a global graph. Here the lattice boundary consists of exterior-walk exit sites, namely the sites of \(K\) adjacent to the exterior. Thus for two nonnegative harmonic functions vanishing on the inner boundary of a patch of scale \(R\), their ratio on a fixed smaller patch is comparable to that at an exterior reference point of depth comparable to \(R\). All statements are local, with the harmonicity patch larger by a fixed dimension-dependent factor. One can shrink \(R\) by an absolute factor whenever an outer collar boundary or a pole must be excluded.

First consider the upper bound \(G_0(a,w)\le C s(a)s(w)r^{-d}\) when \(r=1+|a-w|\), and \(s(a),s(w)\le C' r\). We need it only in that case, since \(a\) is near the entrance and \(w\) is at distance of order \(r\). Dominate \(G_0\) by the Green function killed on \(K\) alone. For either argument of depth less than a sufficiently small fixed multiple of \(r\), use boundary Harnack against \(v\) in disjoint patches of radius a small multiple of \(r\) around its nearest inner boundary, moving the argument to a reference point of depth comparable to \(r\). Each such move costs an upper factor \(C s(\cdot)/r\) by (3); comparability (3) holds on any fixed-width macroscopic exterior collar by its same proof, and a depth already comparable to \(r\) needs no move. The resulting two reference points remain a distance comparable to \(r\) apart, and at distance \(O(r)\) from the same boundary patch. Their Green function is at most \(Cr^{2-d}\) in \(d\ge3\) by the free whole-space bound.

In the plane the bound at the reference points is \(C\), not \(C\log(n/r)\). The Euclidean ball \(K\) contains a lattice ball \(K'\) of radius \(\kappa_0 r\) centered a distance \(O(r)\) from both reference points, for a small fixed \(\kappa_0>0\): push inward along the radial normal and round its center. Killing only on \(K'\) increases the Green function. Use the planar killed identity of §2 with the potential kernel centered at the center \(b_0\) of \(K'\). The two terms \(a_2(a-b_0)-\mathbb E_a a_2(S_{\tau_{K'}}-b_0)\) are bounded above in difference because \(|a-b_0|=O(r)\), while the entrance distance from \(b_0\) is \(\kappa_0 r+O(1)\). The terms \(\mathbb E_a a_2(S_{\tau_{K'}}-w)-a_2(a-w)\) are also bounded above in difference: the entrance is within \(O(r)\) of \(w\), and \(|a-w|\asymp r\). For bounded \(r\), kill on a nearby single site of \(K\) in the planar case and use the exact single-site formula. This proves the desired two boundary factors without a dimensional logarithm. Dividing by \(v(a)\) and averaging gives the first line of (5).

For the second line, fix \(w\) in the far region. On a sphere patch about \(y\) of radius a small constant times \(r\), the function \(G_0(\cdot,w)\) is harmonic, vanishes on the inner boundary, and its ratio to \(v\) is at most \(C n s(w)r^{-d}\) by the preceding estimate. The constant multiplying \(r\) can be chosen so the patch is always below the auxiliary outer collar boundary, even when \(r\) is comparable to \(n\). To get oscillation decay, let \(m,M\) be the infimum and supremum of this ratio on such a patch. On it the functions \(G_0(\cdot,w)-mv\) and \(Mv-G_0(\cdot,w)\) are nonnegative harmonic and vanish on the inner boundary. Boundary Harnack, applied also with the ratios inverted after adding a positive multiple of \(v\) and then taking that multiple to zero, bounds both these ratios below on a smaller patch by a fixed positive multiple of their value at the same reference point. Adding the two decrements shows that the oscillation on the smaller patch is at most \((1-\theta)(M-m)\) for a fixed \(\theta>0\). Iterating from radius comparable to \(r\) down to one containing every neighbor of \(y,z\) gives the factor \(C(\rho/r)^\beta\). The fixed minimal lattice radius in the boundary Harnack theorem is harmless because \(\rho\ge1\); stop above that radius. The two normalized kernels are convex averages of this same ratio over their respective adjacent sites, proving (5).

As a byproduct the absolute deviation from the continuum density of the annular entrance law, measured relative to uniform surface probability on the unit sphere, is \(O((1+\log n)/n)\), uniformly after replacing the discrete \(y\) by \(y/|y|\). Indeed, sum absolute shell bounds for one entrance instead of subtracting two. The limit of \(b_{n,d}\) is \((d-2)|\mathbb S^{d-1}|/(2d)\) for \(d\ge3\) and \(\pi/2\) for \(d=2\); multiplying \(\varphi_q\) at the sphere by this factor gives \(|\mathbb S^{d-1}|\,\partial_r U_q/(2d)\), the continuum normalized density. No bound of order \(1/n\) for the absolute error is needed to prove the Lipschitz difference.
