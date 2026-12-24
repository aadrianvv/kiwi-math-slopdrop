# Melzak’s diametral-midpoint polytope scheme has exponential facet complexity

**Theorem.** For a width-one convex body \(K\subset\mathbb R^d\), write \(M(K)\) for its diametral midpoints. There is an absolute \(C>1\) such that every \(K\) has a polytope \(P\) with at most \(C^d\) facets and \(M(K)\subset\operatorname{int}P\subset P\subset\operatorname{int}K\). Conversely, there are \(c>1\) and, in every sufficiently large dimension, real-analytic positively curved \(K\) such that every \(P\) with \(M(K)\subset P\subset K\) has at least \(c^d\) facets. In fact for every fixed \(a>0\) sufficiently small the lower examples can be chosen with \((1/2-a)B^d\subset K\subset(1/2+a)B^d\), with \(c=c(a)>1\).

[Melzak (1968), Problem 7, p.491](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ABE7BF78E2169F29B11ADF3B225DD157/S0008439500056733a.pdf/div-class-title-more-problems-connected-with-convexity-div.pdf#page=3) describes the generalization from an intermediate simplex to a polyhedron with a given number of walls, as a sufficient scheme for Borsuk partitions. This theorem gives its sharp order of growth, not a bound on the number of pieces in arbitrary Borsuk partitions. The exponential upper bound for ordinary Borsuk covers, recalled by Melzak and later improved by [Schramm](https://doi.org/10.1112/S0025579300015175), does not give a lower bound for this more restrictive scheme. In particular the smooth bodies constructed here themselves have ordinary Borsuk partitions with at most \(d+1\) pieces by [Hadwiger's smooth result, also discussed by Melzak (1967)](https://doi.org/10.4153/CMB-1967-001-1). No earlier exponential lower construction for midpoint intermediary facets was found in the targeted search. This is part of the same project as the dimension cutoff for the simplex clause.

## 1. Upper bound by the uniform interior margin

Write \(m=(x+y)/2\) for diameter endpoints \(x,y\in K\). For all \(z\in K\),
\[
|m-z|^2=\tfrac12(|x-z|^2+|y-z|^2)-\tfrac14\le \tfrac34.
\]
A width-one body equals \(\bigcap_{z\in K}(z+B^d)\): for any point \(w\) beyond a supporting plane with unit outer normal \(u\), the support point on the opposite side is at distance \(>1\) from \(w\) by their \(u\)-projection difference. Thus \(M(K)+\delta B^d\subset K\), with \(\delta=1-\sqrt3/2>0\). Translate to have \(0\in K\subset B^d\). Let \(\{u_i\}\) be a Euclidean \(\eta\)-net of the unit sphere, \(\eta=\delta/8\), of cardinality at most \((1+2/\eta)^d\) by maximal separation and disjoint small balls. Set
\[
P=\bigcap_i\{x:u_i\cdot x\le h_K(u_i)-\delta/2\}.
\]
Every \(m+(\delta/2)B^d\) with \(m\in M(K)\) is contained in \(P\). The net gives \(P\subset2B^d\) by choosing \(u_i\) close to \(x/|x|\), since \(h_K\le1\). For \(x\in P\) and \(u\) within \(\eta\) of \(u_i\),
\[
u\cdot x\le h_K(u)-\delta/2+3\eta=h_K(u)-\delta/8,
\]
using the 1-Lipschitz support function and \(|x|\le2\). This gives the strict inclusions and the claimed universal number.

## 2. A width-one body with a dimension-free midpoint inball

Fix \(\tau=0.99\) and any \(0<a<(1-\sqrt{(1+\tau)/2})/2\). Choose a 1-net \(s_1,\ldots,s_N\) of the unit sphere with \(N\le3^d\), again by maximal separation. There also exist \(N\) unit vectors \(u_i\) with \(|u_i\cdot u_j|\le\tau\) for distinct \(i,j\), for all sufficiently large \(d\). Indeed a maximal such family covers the sphere by its pairs of caps at inner-product threshold \(\tau\). For fixed \(0<b<1\) the probability of a cap at threshold \(b\) is
\[
p_d(b)=c_d\int_b^1(1-t^2)^{(d-3)/2}dt
\le \frac{c_d}{b(d-1)}(1-b^2)^{(d-1)/2},\qquad c_d=O(\sqrt d).
\tag{1}
\]
The bound follows by inserting \(t/b\) under the integral; the normalization estimate follows by integrating near zero over an interval of length \(1/\sqrt d\). Thus the code size is at least \((2p_d(\tau))^{-1}>3^d\) eventually, because \(1/\sqrt{1-\tau^2}>3\).

Form the pairs \(a s_i\pm u_i/2\). Each pair is a unit chord; between different pairs the distance is at most \(2a+\sqrt{(1+\tau)/2}<1\). All endpoints lie in \(RB^d\) for \(R=1/2+a\). They admit a width-one completion \(K\) **inside the same centered ball**, by the [circumball-preserving completion argument of Vrećica (1988), Theorem 1](https://www.maths.tcd.ie/EMIS/journals/PIMB/043/n043p289.pdf#page=1), which works inside any specified containing \(RB^d\) with \(1/2\le R<1\): take a maximal diameter-one extension \(C\) within \(RB^d\) by Zorn's lemma and an unrestricted width-one completion \(L\supset C\). If \(z\in L\setminus RB^d\), the point \(y=-(1-R)z/|z|\) is in \(RB^d\) and outside \(L\) since \(|y-z|>1\), but has distance at most \(1-R+R=1\) from every point of \(C\). Adjoining it contradicts maximality. Hence \(L=C\) and has width one. The support identities imply \(K\supset(1-R)B^d\).

All \(a s_i\) are in \(M(K)\), so \(\operatorname{conv}M(K)\supset(a/2)B^d\): the 1-net gives \(\max_i s_i\cdot v\ge1/2\) in every unit direction \(v\). By uniform support-point convergence in the width-one class, \(M(K)\) varies continuously in Hausdorff distance; also the analytic strictly positively curved approximations by rotation-averaging and mixing the radius-half ball from the simplex note keep both centered ball inclusions. Thus after sufficiently close such approximation the midpoint convex hull still contains \(rB^d\) with \(r=a/4\) and the body lies in \(RB^d\).

If \(M(K)\subset P\subset K\), each ray in direction \(v\) meets a facet of \(P\) at some height along the ray \(\lambda\le R\). For any active facet with unit normal \(n_i\), its height is \(\lambda\,n_i\cdot v\ge r\) because \(rB^d\subset P\). Therefore the \(P\) facet normals give a covering of the unit sphere by caps at threshold \(r/R\). By (1) the number of facets is at least \(1/p_d(r/R)\ge c(a)^d\) for all large \(d\). The lower bound did not require either containment to be strict.
