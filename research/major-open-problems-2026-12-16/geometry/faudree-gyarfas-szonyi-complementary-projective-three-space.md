# Complementary projective three-space over finite fields of large extension degree

Research draft, 19 December 2026.

**Theorem.** There is an absolute integer \(m_0\) such that, for every prime \(p\) and \(m\ge m_0\), the points of \(\operatorname{PG}(3,p^m)\) admit a permutation \(\pi\) such that for every projective plane \(H\) there is a projective plane \(H'\) with \(\pi(H)\cap H'=\varnothing\).

[Faudree–Gyárfás–Szőnyi, *Projective Spaces and Colorings of \(K_m\times K_n\)*, 1991, pp. 274–275](https://www.renyi.hu/~gyarfas/Cikkek/60_FaudreeGyarfasSzonyi_ProjectiveSpacesAndColoringsOfKmXKn.pdf#page=2) define this as the complementary property and ask, on printed p. 275, whether any \(\operatorname{PG}(t,r)\) with \(t\ge3\) has it. This answers that existence question. [Gyárfás's broader BCC 13.12 (DM 189)](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=13) asks for all pairs \((n,q)\); the theorem gives an infinite range with \(n=3\), not that whole classification. Faudree–Gyárfás–Szőnyi's Theorem 2 already handles every projective plane, and they credit Blokhuis for the condition \(t\le r\). No growth claim for the associated grid Ramsey number is new here: the superpolynomial lower bound of [Conlon–Fox–Lee–Sudakov, Theorem 1.2](https://people.math.ethz.ch/~sudakovb/grid-ramsey.pdf) is stronger than the consequence of taking \(t=3\) in the 1991 transfer theorem.

## 1. Many target directions from one additive map

Let \(K=\mathbb F_q\), \(q=p^m\), and regard \(K^3\) as an \(\mathbb F_p\)-vector space. Write \(\operatorname{tr}:K\to\mathbb F_p\) for the field trace. The pairing \(\langle w,x\rangle=\operatorname{tr}(w\cdot x)\) is nondegenerate: the trace is nonzero (its defining polynomial has degree \(p^{m-1}<q\)), and for every nonzero \(w\), \(w\cdot x\) takes all values in \(K\).

Use affine coordinates \(x\in K^3\), with plane at infinity \(\mathcal I=\operatorname{PG}(2,q)\). Its point \(z\) is represented by a nonzero vector up to \(K^*\). Each other projective plane is
\[
H(y,c)=\{x:y\cdot x=c\}\cup L_y,\qquad
L_y=\{z\in\mathcal I:y\cdot z=0\}.
\]
Fix a representative \(y\in K^3\setminus\{0\}\) for each direction; \(c\in K\).

Let \(T\) be an invertible \(\mathbb F_p\)-linear map on \(K^3\) with adjoint \(T^*\) under this trace pairing. For a fixed \(y\), put \(U_y=(T^*)^{-1}(Ky)\). For every \(w\in U_y\setminus\{0\}\), write \(T^*w= r y\) with \(r\in K^*\). Then
\[
 \operatorname{tr}\big(w\cdot T(x)\big)=\operatorname{tr}(rc)
 \quad\text{for all affine }x\in H(y,c).
 \tag{1}
\]
Thus every such candidate vector \(w\) gives \(q-q/p\) parallel affine planes missing all those images, by choosing \(c'\) with \(\operatorname{tr}(c')\ne\operatorname{tr}(rc)\). Different \(w\) may represent the same geometric direction; all counts below count vectors with their multiplicity.

Choose \(T\) so that, for every source direction \(y\) and target infinity point \(z\),
\[
 \#\{0\ne w\in U_y:w\cdot z=0\}\le B,\qquad
 B=p^k,\quad k=\lceil 3\sqrt m\rceil.
 \tag{2}
\]
To see existence, choose \(T\) uniformly from the finite general linear group over \(\mathbb F_p\). Its inverse adjoint is uniform too. For a fixed \(k\)-subspace of \(Ky\), the probability its image is contained in the \(2m\)-dimensional \(\mathbb F_p\)-space \(\{w:w\cdot z=0\}\) is
\(\prod_{i=0}^{k-1}(p^{2m}-p^i)/(p^{3m}-p^i)\le p^{-mk}\).
There are at most \(4p^{k(m-k)}\) such \(k\)-subspaces, by the Gaussian binomial product and \(\prod_{i\ge1}(1-2^{-i})^{-1}<4\). For all sufficiently large \(m\) (so \(k\le m\)), a union bound over the fewer than \(4q^4\) pairs \((y,z)\) shows positive probability no intersection dimension reaches \(k\). This gives (2). In all subsequent estimates \(B=q^{k/m}\), with \(k/m\to0\) uniformly in the prime.

## 2. A permutation on most of the plane at infinity

Choose a set \(R\subset\mathcal I\) of \(q+1\) points no three of which are collinear, for example the conic parametrized by \([s:t]\mapsto[s^2:st:t^2]\) (a line pulls back to a nonzero binary quadratic, also in characteristic two). Fix a target line \(L_*\subset\mathcal I\) and choose a uniformly random bijection
\[
 \phi:\mathcal I\setminus R\longrightarrow\mathcal I\setminus L_* .
\]
Both sets have \(q^2\) points. We claim one such \(\phi\) has, for every \(y\), at least \(c_0q\) candidate vectors \(0\ne w\in U_y\) for which \(L_w\cap \phi(L_y\setminus R)=\varnothing\), where \(c_0>0\) is absolute.

For a fixed \(y\), its image \(S_y=\phi(L_y\setminus R)\) is a uniform sample without replacement of at most \(q+1\) points from \(q^2\). Each \(L_w\) meets the sampling population in at most \(q\) points. Therefore the avoidance probability for each \(w\) is at least \((1-1/(q-1))^{q+1}\), bounded below by an absolute positive constant for \(q\ge4\). The expectation of the candidate count is at least \(c(q-1)\). Replacing a single point in the sample by another changes the count by at most \(2B\), by (2). To apply the bounded-difference estimate without assuming independent draws, expose the sample in a uniformly random order. Given the prefix, couple the two conditional completions following distinct choices for the next point by transposing those two choices in the remaining order. The completed sample agrees or differs by one replacement, so each Doob increment has absolute value at most \(2B\). Azuma's inequality bounds the lower-tail probability at half the expectation by \(\exp(-c_1 q/B^2)\) for an absolute \(c_1>0\). As \(m\to\infty\), \(q/B^2=q^{1-2k/m}\) beats \(\log q\) uniformly in \(p\). A union bound over all \(q^2+q+1\) directions proves the claim. Fix such a \(\phi\).

## 3. Complete the bijection without giving any plane a blocking set

Fix an affine target plane \(D_*\) with infinity line \(L_*\); write \(D_*^{\rm aff}=D_*\setminus L_*\). There is a set \(A\subset K^3\setminus T^{-1}(D_*^{\rm aff})\) of size \(q+1\) meeting each affine plane in at most \(s=\lceil10\log q\rceil\) points, for sufficiently large \(q\). In fact the reservoir has \(q^3-q^2\) points, and each affine plane includes at most \(q^2\) of them. In a uniform ordered sample of size \(q+1\), the probability that a given plane hits a specified set of \(s\) sample positions is at most \((q^2/(q^3-q^2-q-1))^s\). A union bound over choices of sample positions gives \(\Pr(\text{at least }s\text{ hits})\le (C/s)^s\); then union over \(q(q^2+q+1)\) affine planes.

Define \(\pi\) to be \(T\) on affine points outside \(A\), any bijection from \(A\) to \(L_*\), the map \(\phi\) on \(\mathcal I\setminus R\), and any bijection from \(R\) to \(T(A)\). The four ranges are disjoint and exhaust the projective space. The image of \(\mathcal I\) avoids \(D_*\): its infinity points miss \(L_*\) and its affine points in \(T(A)\) miss \(D_*^{\rm aff}\).

For a plane \(H(y,c)\), first choose a candidate \(w\) from §2. It already avoids the images of \(L_y\setminus R\) at infinity. The at most \(s\) other infinity images, coming from affine points \(A\cap H(y,c)\), rule out at most \(sB\) candidate vectors by (2). Since \(sB=o(q)\) uniformly as \(m\to\infty\), some candidate remains. At this \(w\), (1) gives at least \(q-q/p\) affine offsets \(c'\) avoiding all images of the other affine points. At most two more offsets are forbidden by the affine images of \(L_y\cap R\). For sufficiently large \(m\), at least one permissible \(c'\) remains. Its projective plane \(H(w,c')\) is disjoint from \(\pi(H(y,c))\), proving the theorem.