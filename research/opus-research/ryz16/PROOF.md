# Ryabogin–Yaskin–Zvavitch, Question 16, in dimension three: strictly convex bodies, polytopes, and a structure theorem

**AI-generated research draft. Not peer reviewed.**

**Source question.** [Ryabogin–Yaskin–Zvavitch survey, §8, Question 16, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf), credited there to Bianchi and Gruber:

> "Question 16. Let \(K\) be a convex body and \(t\) a continuous function on the sphere \(S^{n-1}\). Assume that for every \(\xi\in S^{n-1}\) the \((n-1)\)-dimensional body \(K\cap\{x\in\mathbb R^n:\langle x,\xi\rangle=t(\xi)\}\) has a center of symmetry. Is then \(K\) centrally symmetric?"

The printed question does **not** assume that \(t\) is odd. So \(\xi\) and \(-\xi\) may have two different planes. We read "\((n-1)\)-dimensional body" literally: no section is empty or degenerate.

**Verdict: PARTIAL.** Two cases are proved completely; the question for all convex bodies in \(\mathbb R^3\) stays open.

## Results

Notation: \(H(\xi)=\{x\cdot\xi=t(\xi)\}\), \(P(\xi)=K\cap H(\xi)\), \(c(\xi)\) the centre of \(P(\xi)\), \(L=K-K\), \(h_K\) the support function.

(U) *For each direction the longest chord of \(K\) in that direction is unique.* Equivalently, \(\partial K\) does not contain two parallel nondegenerate segments lying in two parallel, distinct support planes. Every strictly convex body satisfies (U).

(O) *Every great circle of \(S^2\) contains a \(\xi\) with \(t(-\xi)=-t(\xi)\).* In particular every odd \(t\) satisfies (O).

* **Theorem 1.** Let \(K\subset\mathbb R^3\) be a convex body with (U), and \(t\) continuous with (O). If every \(P(\xi)\) is a two-dimensional centrally symmetric set, then \(K\) is centrally symmetric.
* **Theorem 2.** Let \(d\ge3\) and let \(K\subset\mathbb R^d\) be a convex polytope. If for a dense set of \(\xi\in S^{d-1}\) some \((d-1)\)-dimensional section of \(K\) orthogonal to \(\xi\) is centrally symmetric, then \(K\) is centrally symmetric. No continuity or parity is assumed.
* **Theorem 3 (all convex bodies).** Let \(K\subset\mathbb R^3\) be any convex body, \(t\) continuous with (O), all \(P(\xi)\) two-dimensional and centrally symmetric. Then every great circle contains a \(\xi\) with \(P(\xi)-c(\xi)=\tfrac12(L\cap\xi^\perp)\).

**Comparison with the literature.** [Montejano (2004), Theorem 1.2](https://www.matem.unam.mx/~luis/pdfs/keldish.pdf) proves central symmetry for strictly convex \(K\subset\mathbb R^3\) and odd continuous \(t\) under the extra assumption \(P(\xi)\cap P(\eta)\cap\operatorname{int}K\ne\emptyset\) for *all* \(\xi,\eta\). Theorem 1 removes that assumption, weakens strict convexity to (U), and weakens oddness to (O). The method is different.

**Not claimed.** (a) Bodies that are not polytopes and violate (U), for example smooth bodies with two parallel flat faces. (b) Functions \(t\) for which some great circle has \(H(\xi)\ne H(-\xi)\) throughout. (c) That \(K\) is an ellipsoid when the sections avoid the centre (the Bianchi–Gruber conjecture).

## 1. Two closed sets of directions

Throughout Sections 1–3, \(K\subset\mathbb R^3\) is a convex body, \(t\) is continuous, and all \(P(\xi)\) are two-dimensional and centrally symmetric. Parity is not used before Section 4. Put \(K_{\xi,s}=K\cap\{x\cdot\xi=s\}\) and
\[
S_+=\{\xi:\ \tfrac12(K_{\xi,s}-K_{\xi,s})\subset P(\xi)-c(\xi)\ \text{ for all } s\ge t(\xi)\},
\]
and let \(S_-\) be the same with \(s\le t(\xi)\). Empty sections impose nothing.

**Lemma 1.** \(S_+\) and \(S_-\) are closed.

*Proof.* Take \(S_+\); the other case is the same with reversed orientation. Let \(\xi_j\in S_+\), \(\xi_j\to\xi\). Pass to a subsequence with \(P(\xi_j)\to P^*\) in the Hausdorff metric and \(c(\xi_j)\to c^*\). Then \(P^*\subset P(\xi)\) and \(P^*\) is symmetric about \(c^*\).

If \(s>t(\xi)\) and the plane \(x\cdot\xi=s\) meets \(\operatorname{int}K\), then \(K_{\xi_j,s}\to K_{\xi,s}\) and \(s>t(\xi_j)\) for large \(j\). Hence
\[
\tfrac12(K_{\xi,s}-K_{\xi,s})\subset P^*-c^* .\tag{1}
\]
Every point of the top section \(K_{\xi,h_K(\xi)}\) is a limit of points of \(K_{\xi,s}\), \(s\uparrow h_K(\xi)\). So (1) also holds for \(s=h_K(\xi)\) if \(h_K(\xi)>t(\xi)\).

*Case 1:* \(H(\xi)\) meets \(\operatorname{int}K\). Then \(P^*=P(\xi)\) by continuity of sections through the interior, \(c^*=c(\xi)\), and (1) gives the condition for \(s>t(\xi)\). For \(s=t(\xi)\) it is trivial, since \(P-c\) is symmetric.

*Case 2:* \(t(\xi)=h_K(\xi)\). Only \(s=t(\xi)\) matters, which is trivial.

*Case 3:* \(t(\xi)=-h_K(-\xi)\). Every point of \(P(\xi)\) is a limit of points of \(K_{\xi,s}\), \(s\downarrow t(\xi)\). So (1) gives \(P(\xi)-c(\xi)=\tfrac12(P(\xi)-P(\xi))\subset P^*-c^*\). Thus \(P^*\subset P(\xi)\) has at least the (positive) area of \(P(\xi)\), so \(P^*=P(\xi)\), \(c^*=c(\xi)\). Conclude as in Case 1. ∎

## 2. Good directions

Call \(x\in\partial K\) *regular* if \(K\) has a unique support plane at \(x\). Call \(\xi_0\) *good* if

1. \(H(\xi_0)\) meets \(\operatorname{int}K\);
2. \(\mathcal H^1\)-almost every point of the relative boundary of \(P(\xi_0)\) is a regular point of \(\partial K\);
3. \(\displaystyle\liminf_{\xi\to\xi_0}\frac{|t(\xi)-c(\xi_0)\cdot\xi|}{|\xi-\xi_0|}<\infty\).

**Lemma 2.** All directions outside a set of measure zero are good. In particular good directions are dense.

*Proof.* (1) can fail only if \(P(\xi_0)\) is a two-dimensional face of \(K\). There are countably many of these.

(2) Cover \(\partial K\) by finitely many graphs of convex functions \(u\) of two variables \((x_1,x_2)\), each Lipschitz with subgradients bounded by \(\Lambda\) on the part used. If \(u\) is not differentiable at \(x\), then for some \(j\in\{1,2\}\) and rationals \(a<b\) there are subgradients \(q,p\in\partial u(x)\) with \(q_j\le a<b\le p_j\). Fix \(j,a,b\), let \(k=3-j\), and let \(x,y\) be two such points with \(y_j>x_j\). Take \(p\in\partial u(x)\) with \(p_j\ge b\) and \(q\in\partial u(y)\) with \(q_j\le a\). Monotonicity, \((q-p)\cdot(y-x)\ge0\), gives \((b-a)(y_j-x_j)\le2\Lambda|y_k-x_k|\). So these points lie on the graph of a Lipschitz function of \(x_k\). Hence the nonregular points of \(\partial K\) lie on countably many curves \(\gamma_i\), each Lipschitz with \(\gamma_i'\ne0\) a.e. (one coordinate of a fixed frame is the parameter).

By Fubini, for almost every \(\xi\) we have, for every \(i\), \(\gamma_i'(s)\cdot\xi\ne0\) for a.e. \(s\). Fix such a \(\xi\). For any \(\tau\), the derivative of \(\gamma_i\cdot\xi\) is zero at almost every point of the level set \(\{s:\gamma_i(s)\cdot\xi=\tau\}\) (at every density point where it exists). So that level set is null, and its Lipschitz image has zero length. Hence (2) holds, whatever the value \(t(\xi)\) is.

(3) Let (3) fail at \(\xi_0\), and let \(c_0=c(\xi_0)\), \(f(\xi)=t(\xi)-c_0\cdot\xi\). Then \(f(\xi_0)=0\) and \(|f(\xi)|>(|c_0|+1)|\xi-\xi_0|\) for \(\xi\ne\xi_0\) near \(\xi_0\). A punctured disc is connected, so \(f\) has one sign there. Since \(t(\xi)-t(\xi_0)=f(\xi)+c_0\cdot(\xi-\xi_0)\), the point \(\xi_0\) is a strict local minimum or maximum of \(t\). A real function on a separable metric space has only countably many strict local extrema. ∎

## 3. At a good direction the even part of the slope has one sign

Let \(\xi_0\) be good. Choose coordinates \((y,z)\in\mathbb R^2\times\mathbb R\) with \(\xi_0=(0,1)\) and \(c(\xi_0)=0\); this replaces \(t(\xi)\) by \(t(\xi)-c(\xi_0)\cdot\xi\). Then \(P(\xi_0)=B\times\{0\}\), \(B=-B\), and \(0\in\operatorname{int}K\), because \(0\) is in the relative interior of a section through \(\operatorname{int}K\). Let \(\rho>0\) be such that the ball of radius \(\rho\) about \(0\) is in \(K\).

*Normals.* Call \(w\in\partial B\) *admissible* if \((w,0)\) and \((-w,0)\) are both regular. Almost every \(w\) is admissible. A unit normal \(N\) of \(K\) at \((w,0)\) has \(N\cdot(w,0)\ge\rho\), so its horizontal part is not zero, and we can rescale it to \((\nu(w),q(w))\) with \(|\nu(w)|=1\). Then
\[
\nu(w)\cdot w\ge\rho,\qquad |q(w)|\le C .\tag{2}
\]
The normal cone of \(P(\xi_0)\) at a point is the normal cone of \(K\) there plus \(\mathbb R\xi_0\). So \(\nu(w)\) is the only unit normal of \(B\) at an admissible \(w\), and \(\nu(-w)=-\nu(w)\). Put
\[
q_e(w)=\tfrac12(q(w)+q(-w)),\qquad q_o(w)=\tfrac12(q(w)-q(-w)).
\]

*Nearby planes.* For \(\xi\) near \(\xi_0\) write \(H(\xi)=\{z=\tau-v\cdot y\}\), \(v=v(\xi)\in\mathbb R^2\), \(\tau=\tau(\xi)\in\mathbb R\). The map \(\xi\mapsto v\) is a chart at \(\xi_0\), and \(\tau\to0\) as \(\xi\to\xi_0\). Let \(r=|v|+|\tau|\). Let \(B_\xi\) be the projection of \(P(\xi)\) to the \(y\)-plane. It is symmetric about a point \(\gamma_\xi\), the projection of \(c(\xi)\).

**Lemma 3.** \(|\gamma_\xi|\le Cr\), and \((1-Cr)B\subset B_\xi-\gamma_\xi\subset(1+Cr)B\) for \(\xi\) near \(\xi_0\).

*Proof.* Let \(g\) be the gauge of \(K\). It is Lipschitz and 1-homogeneous. For bounded \(y\), \(|g(y,\tau-v\cdot y)-g(y,0)|\le C_1r\). So \((1-C_2r)B\subset B_\xi\subset(1+C_2r)B\). Hence the support functions of \(B_\xi\) and \(B\) differ by \(O(r)\) on unit vectors. As \(h_{B_\xi}(\nu)-h_{B_\xi}(-\nu)=2\gamma_\xi\cdot\nu\) and \(h_B\) is even, \(|\gamma_\xi|=O(r)\). Then the support functions of \(B_\xi-\gamma_\xi\) and \(B\) differ by \(O(r)\), which gives the inclusions because \(B\) contains a disc about \(0\). ∎

**Lemma 4 (linear relation).** Let \(\xi_j\to\xi_0\), \(\xi_j\ne\xi_0\), \(r_j=|v_j|+|\tau_j|\), and suppose \((v_j,\tau_j,\gamma_{\xi_j})/r_j\to(e,\tau,\gamma)\in\mathbb R^2\times\mathbb R\times\mathbb R^2\). Then for every admissible \(w\)
\[
\gamma\cdot\nu(w)+q_o(w)\,\tau-q_e(w)\,(e\cdot w)=0 .\tag{3}
\]

*Proof.* Drop \(j\). By Lemma 3 the boundary point of \(B_\xi-\gamma_\xi\) on the ray of \(w\) is \(\lambda w\) with \(\lambda=1+O(r)\). By symmetry \(y_\pm=\gamma_\xi\pm\lambda w\) both lie on \(\partial B_\xi\). So \((y_\pm,\tau-v\cdot y_\pm)\in\partial K\), at distance \(O(r)\) from \((\pm w,0)\). At a regular point the boundary is tangent to its support plane, therefore
\[
\nu(w)\cdot(\gamma_\xi+(\lambda-1)w)+q(w)(\tau-v\cdot w)=o(r),\qquad
-\nu(w)\cdot(\gamma_\xi-(\lambda-1)w)+q(-w)(\tau+v\cdot w)=o(r),
\]
where \(v\cdot y_\pm=\pm v\cdot w+O(r^2)\) was used. Subtract the second equation from the first (the terms with \(\lambda-1\) cancel), divide by \(2r\) and pass to the limit. ∎

**Lemma 5 (one sign).** At a good direction \(\xi_0\), either \(q_e\ge0\) for almost every \(w\in\partial B\), or \(q_e\le0\) for almost every \(w\in\partial B\).

*Proof.* The set of \((e,\tau,\gamma)\) satisfying (3) for all admissible \(w\) is a linear space. We find an element with \(\tau=0\) and \(e\ne0\).

By Lemma 3 every sequence \(\xi_j\to\xi_0\) has a subsequence for which the limit in Lemma 4 exists, and then \(|e|+|\tau|=1\). By goodness (3) there is a sequence with \(|\tau_j|\le M|v_j|\). It gives a limit \((e_1,\tau_1,\gamma_1)\) with \(e_1\ne0\). Let \(e'\perp e_1\) be a unit vector and take a second sequence with \(v_j=e'/j\). It gives a limit \((\mu e',\tau_2,\gamma_2)\) with \((\mu,\tau_2)\ne(0,0)\). The vectors \((e_1,\tau_1)\) and \((\mu e',\tau_2)\) of \(\mathbb R^3\) are linearly independent. So their span contains a vector \((e,0)\) with \(e\ne0\). The corresponding combination of the two triples gives, for all admissible \(w\),
\[
\gamma\cdot\nu(w)=q_e(w)\,(e\cdot w),\qquad e\ne0 .\tag{4}
\]

If \(\gamma=0\), then \(q_e=0\) a.e., because \(e\cdot w=0\) at two boundary points only. Let \(\gamma\ne0\), and let \(\pm w_0\) be the points of \(\partial B\) with \(e\cdot w_0=0\). Along \(\partial B\) the normal turns monotonically, so it has one-sided limits \(\nu_1,\nu_2\) at \(w_0\) through admissible points. By (4) and the bound on \(q_e\) from (2), \(\gamma\cdot\nu_1=\gamma\cdot\nu_2=0\). So \(\nu_2=\pm\nu_1\), and \(\nu_i\cdot w_0\ge\rho\) gives \(\nu_1=\nu_2=:\nu_0\). By symmetry the limit at \(-w_0\) is \(-\nu_0\) from both sides. So on the open arc \(\{w\in\partial B:e\cdot w>0\}\) the normal turns monotonically by the angle \(\pi\) between \(\nu_0\) and \(-\nu_0\) and stays in one closed half circle bounded by \(\pm\nu_0\). As \(\gamma\perp\nu_0\), \(\gamma\cdot\nu(w)\) has one weak sign on this arc. On the opposite arc both \(\gamma\cdot\nu(w)\) and \(e\cdot w\) change sign. By (4) \(q_e\) has one weak sign a.e. on \(\partial B\). ∎

**Lemma 6.** If \(q_e\ge0\) a.e., then \(\xi_0\in S_+\). If \(q_e\le0\) a.e., then \(\xi_0\in S_-\).

*Proof.* Let \(q_e\ge0\) a.e., \(s\ge0\), and let \((y,s),(y',s)\in K\). The support planes at \((\pm w,0)\) give \(\nu(w)\cdot y+q(w)s\le\nu(w)\cdot w\) and \(-\nu(w)\cdot y'+q(-w)s\le\nu(w)\cdot w\). Adding,
\[
\nu(w)\cdot\tfrac12(y-y')\le\nu(w)\cdot w-q_e(w)s\le\nu(w)\cdot w\quad\text{for a.e. }w\in\partial B .
\]
The half planes \(\{x:\nu(w)\cdot x\le\nu(w)\cdot w\}\), \(w\) in a dense set \(A\) of admissible points, intersect in \(B\). Indeed, let \(x\notin B\), \(x=\kappa w_*\) with \(w_*\in\partial B\), \(\kappa>1\). Take \(w_j\in A\), \(w_j\to w_*\), \(\nu(w_j)\to\nu_*\). Then \(\nu_*\cdot w_*\ge\rho\), so \(\nu_*\cdot x>\nu_*\cdot w_*\) and \(x\) violates the inequality for large \(j\). Hence \(\frac12(y-y')\in B\). The case \(q_e\le0\), \(s\le0\) is the same. ∎

**Proposition 7.** \(S_+\cup S_-=S^2\).

*Proof.* By Lemmas 5 and 6 the union contains all good directions. They are dense by Lemma 2, and the union is closed by Lemma 1. ∎

## 4. Diametral sections: proof of Theorem 3

Let \(D=S_+\cap S_-\). If \(\xi\in D\), then \(\frac12(K_{\xi,s}-K_{\xi,s})\subset P(\xi)-c(\xi)\) for all \(s\). Since \(L\cap\xi^\perp=\bigcup_s(K_{\xi,s}-K_{\xi,s})\), and the reverse inclusion is clear from \(P-P=2(P-c)\),
\[
P(\xi)-c(\xi)=\tfrac12(L\cap\xi^\perp)\qquad(\xi\in D). \tag{5}
\]

Assume (O), and let \(G\) be a great circle. Take \(\xi\in G\) with \(t(-\xi)=-t(\xi)\). Then \(H(-\xi)=H(\xi)\), so \(\xi\in S_\pm\) if and only if \(-\xi\in S_\mp\). By Proposition 7, both \(G\cap S_+\) and \(G\cap S_-\) are nonempty. They are closed and cover the connected set \(G\), so they intersect. Thus \(D\cap G\ne\emptyset\). With (5) this is Theorem 3. ∎

## 5. Proof of Theorem 1

*(U) and its reformulation.* Two different longest chords \([b,a]\), \([b',a']\) with \(a-b=a'-b'=x\) give \(x\in\partial L\). Let \(n\) be a normal of \(L\) at \(x\). Then \(a,a'\) lie in the support plane of \(K\) with normal \(n\), and \(b,b'\) in the one with normal \(-n\), and \([a,a']\), \([b,b']\) are parallel and nondegenerate. Conversely two such segments contain translates \([a,a+\delta]\), \([b,b+\delta]\), \(\delta\ne0\), and \(a-b\), \((a+\delta)-(b+\delta)\) are longest chords, since \((a-b)\cdot n=h_L(n)\).

*One centre.* Let \(\xi_1,\xi_2\in D\), \(\xi_1\ne\pm\xi_2\), and let \(x\in\frac12\partial L\) be orthogonal to both. By (5), \(c(\xi_i)\pm x\in K\) for \(i=1,2\). These are two chords with displacement \(2x\in\partial L\), so both are longest chords in that direction. By (U) they coincide, and \(c(\xi_1)=c(\xi_2)\). If \(\xi_2=-\xi_1\), choose a third element of \(D\) (it exists, since \(D\) meets a great circle that avoids \(\pm\xi_1\)). So \(c(\xi)=c\) is the same point for all \(\xi\in D\).

*Conclusion.* Let \(x\in\frac12\partial L\). By Theorem 3 there is \(\xi\in D\) with \(\xi\perp x\), and (5) gives \(c+x\in K\). Hence \(c+\frac12L\subset K\). By the Brunn–Minkowski inequality \(|\frac12(K-K)|\ge|K|\). So \(K=c+\frac12L\), which is symmetric about \(c\). ∎

## 6. Proof of Theorem 2

Let \(K\subset\mathbb R^d\) be a polytope with facets \(f\) and unit outer normals \(n_f\). Exclude the directions \(\pm n_f\), and the sets \(\operatorname{span}(n_f,n_{f'})\cap S^{d-1}\) for \(n_{f'}\ne\pm n_f\). This is a finite union of circles and points, which is closed and nowhere dense as \(d\ge3\). So a dense set of \(\xi\) remains for which there is a symmetric section \(P=K\cap H\), \(H\perp\xi\), of dimension \(d-1\), with centre \(c\).

*Claim: \(\frac12(L\cap\xi^\perp)\subset P-c\).* Since \(\xi\ne\pm n_f\), \(H\) meets \(\operatorname{int}K\). So each facet of \(P\) is \(H\cap f\) for a facet \(f\) of \(K\), and its outer normal in \(\xi^\perp\) is a positive multiple of the projection of \(n_f\). By symmetry the reflection of \(H\cap f\) in \(c\) is a facet \(H\cap f'\) of \(P\), and the projections of \(n_{f'}\) and \(-\lambda n_f\) agree for some \(\lambda>0\). So \(n_{f'}+\lambda n_f\in\mathbb R\xi\). If \(n_{f'}=n_f\), then \(\xi=\pm n_f\), excluded. If \(n_{f'}\ne\pm n_f\), then \(n_{f'}+\lambda n_f\ne0\) and \(\xi\in\operatorname{span}(n_f,n_{f'})\), excluded. So \(n_{f'}=-n_f\). For \(x\in H\cap f\) and \(2c-x\in f'\) we get \(2(x-c)\cdot n_f=h_K(n_f)+h_K(-n_f)=h_L(n_f)\). Thus \(P-c=\{y\in\xi^\perp:y\cdot n_f\le\frac12h_L(n_f)\text{ for all these }f\}\supset\frac12(L\cap\xi^\perp)\).

*Conclusion.* Centres stay in \(K\) and \(\xi\mapsto L\cap\xi^\perp\) is continuous. So by passing to limits, for **every** \(\xi\in S^{d-1}\) there is \(c_\xi\) with
\[
c_\xi+\tfrac12(L\cap\xi^\perp)\subset K. \tag{6}
\]
For almost every unit \(n\), \(K\) has unique support points \(x(n)\) and \(x(-n)\) with normals \(n\) and \(-n\). Let \(n,m\) be two such vectors, \(d_n=x(n)-x(-n)\in L\), and choose \(\xi\perp d_n,d_m\), possible as \(d\ge3\). By (6) \(c_\xi\pm\frac12d_n\in K\). As \(d_n\cdot n=h_K(n)+h_K(-n)\), these points attain \(h_K(n)\) and \(h_K(-n)\), so they are \(x(n)\) and \(x(-n)\), and \(c_\xi=\frac12(x(n)+x(-n))\). The same holds for \(m\). So these midpoints are one point \(c\), and \(h_K(n)-h_K(-n)=2c\cdot n\) for almost every, hence every, \(n\). That is \(K-c=-(K-c)\). ∎

The last paragraph is the argument of Section 4 in the [earlier note on maximal sections](../../major-open-problems-2026-12-16/geometry/ryabogin-yaskin-zvavitch-symmetric-maximal-sections-rough-three-dimensional.md), written out again here.

**Remark (\(d\ge4\), odd \(t\), known from the earlier notes).** Let \(x(\pm n)\) be unique support points and \(a'\in K\). The space orthogonal to \(x(n)-x(-n)\) and \(x(n)-a'\) has dimension at least \(d-2\ge2\). So the odd function \(x(n)\cdot\xi-t(\xi)\) vanishes on it at some unit \(\xi\), and \(H(\xi)\) contains \(x(n),x(-n),a'\). The reflection in \(c(\xi)\) must exchange \(x(n)\) and \(x(-n)\), hence \(x(n)+x(-n)-a'\in K\) for all \(a'\in K\), and \(K\) is symmetric. For \(d=3\) that space is one-dimensional in general, and no such \(\xi\) need exist. This is exactly where the old argument stops.

## 7. Steps to check first

1. Lemma 5: the combination of two blow-up limits, and the exclusion of directions where \(t\) has infinite slope from all sides (Lemma 2(3)). No differentiability of \(t\) or \(c\) is assumed.
2. Lemma 1, Case 3 (the plane is a facet plane). For strictly convex \(K\) only Case 1 occurs.
3. The sign convention: \(S_+\) and \(S_-\) are exchanged by \(\xi\to-\xi\) only when \(H(\xi)=H(-\xi)\). This is the only use of (O).

`check_local.py` tests (3), Lemma 5 and Lemma 6 in floating point on the intersection of two balls of different radii. That body is not symmetric, but it has symmetric, non-diametral sections for an open set of directions, so the local lemmas apply there and are not vacuous. Run `python check_local.py` (numpy). Expected: residual of (3) about \(10^{-9}\), \(q_e\) of one sign in each trial, inclusion true on the predicted side and false on the other. This is a sanity check, not part of the proof.
