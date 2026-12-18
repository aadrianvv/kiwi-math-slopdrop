# Sharp quadratic asymptotic at the Reuleaux end of the diameter–perimeter–area diagram

For \(2<P\le\pi\), let \(A_*(P)\) be the infimum of the area of plane convex bodies of diameter one and perimeter \(P\). As \(\delta\downarrow0\),
\[
 A_*(\pi-\delta)=\frac{\pi-\sqrt3}{2}-2\delta
                    +\frac{9}{5\pi}\delta^2+o(\delta^2).
\tag{1}
\]
The sharp second coefficient comes from a limiting family of microscopic parabolic arcs of the support gap. In particular this is a lower-boundary asymptotic for arbitrary convex bodies, not a restriction to inscribed polygons or a prescribed completion.

**Scope and sources.** [Santaló (1961), *Sobre los sistemas completos de desigualdades entre tres elementos de una figura convexa plana*, abstract and §1](https://ciaem-iacme.org/wp-content/uploads/2019/05/Sobre-los-sistemas-completos-de-desigualdades-entre-tres-elementos-de-una-figura-convexa-plana.pdf), explicitly asks for the diagram for the perimeter, area and diameter triplet \((L,F,D)\). [Ftouhi, Appl. Math. Optim. 91 (2025), §4.1](https://link.springer.com/article/10.1007/s00245-025-10250-w#Sec12) reviews the exact upper boundary and lower boundary up to \(P=3\), and numerically approximates the missing lower arc from the equilateral point to the Reuleaux endpoint. The endpoint itself is the classical Blaschke–Lebesgue theorem. [Groemer, Canadian Math. Bull. 31 (1988), Theorem 2](https://doi.org/10.4153/CMB-1988-048-3) gives the distinct sharp \(\delta^{2/3}\) Hausdorff distance-to-completion bound and considers a single circular shaving for its sharpness. We do not claim a full determination of the missing lower arc. Targeted searches did not locate the endpoint coefficient (1), including in the numerical paper or Groemer.

## 1. The support-gap identity

Complete a diameter-one convex body \(K\) to a width-one convex body \(C\) containing it; this is the usual planar diametrical completion theorem (also stated in Groemer before (8)). Write \(f=h_C-h_K\ge0\), a periodic Lipschitz function of the support angle \(\theta\). Barbier and the support formula for perimeter give \(\delta=P(C)-P(K)=\int_0^{2\pi}f\,d\theta\). In distributions the curvature-radius measure of \(C\) is \(h_C+h_C''\); by constant width this measure plus its \(\pi\)-shift equals \(d\theta\), so it has density \(r\in[0,1]\) with \(r(\theta)+r(\theta+\pi)=1\) almost everywhere. The curvature-radius measure of \(K\) is nonnegative, giving
\[
 f''+f\le r\le1
\tag{2}
\]
distributionally. In particular \(f\) is semiconcave and is differentiable almost everywhere.

At such a point, convolution of (2) with the nonnegative sine kernel on segments of length at most \(\pi\), forward and backward, gives
\[
 0\le f(\theta+t)\le1+(f(\theta)-1)\cos t+f'(\theta)\sin t,\qquad |t|\le\pi .
\]
This is the ordinary variation-of-constants formula with the signed measure \(f''+f\); the endpoint with a specified derivative has no derivative jump, and the sine kernel is nonnegative in the forward parameter (in the backward parameter the initial derivative is \(-f'(\theta)\)). The minimum of the right side over this full period is \(1-\sqrt{(1-f)^2+(f')^2}\). Consequently
\[
 2f-f^2-(f')^2\ge0 \quad\text{a.e.}
\tag{3}
\]
The support formula \(A(K)=\frac12\int(h_K^2-(h_K')^2)\), followed by integration by parts against \(h_C+h_C''=r\), gives
\[
 \begin{split}
 2\delta-(A(C)-A(K))
 ={}&\int(1-r)f+\int f^2\\
    &+\tfrac12\int\big(2f-f^2-(f')^2\big).
 \tag{4}
 \end{split}
\]
All integrals without limits are over one period. Every term on the right is nonnegative. In particular the tangent line \(A(K)\ge (\pi-\sqrt3)/2-2\delta\) holds globally by Blaschke–Lebesgue.

## 2. Approaching the sharp coefficient with circular shavings

A width-one Reuleaux triangle \(R\) has three circular arcs of radius one and angle \(\pi/3\) each. On every arc shave \(m\) pairwise consecutive subarcs of equal angular length \(2a\) by their chords, with \(a\le\pi/(6m)\), and leave the remaining part of that arc unshaved. The three original triangle vertices remain, so the resulting convex body still has diameter one. Caps of disjoint boundary intervals of a convex body have disjoint interiors (each complementary boundary arc is on the retained side of the chord), and here every cap has the ordinary radius-one circular cap area. Thus the perimeter loss is
\[
 \delta=6m(a-\sin a),
\]
and the area loss is \(3m(a-\sin a\cos a)\). Choose the largest \(m\) for which the maximum loss \(6m(\pi/(6m)-\sin(\pi/(6m)))\) is at least the prescribed \(\delta\), and then choose \(a\) continuously to give exactly \(\delta\). These successive maxima decrease to zero and have successive ratio tending to one. Thus \(m\to\infty\), \(a\to0\) and the total shaved arc length \(L=6ma\to\pi\). The Taylor expansions give
\[
 \delta=L a^2/6+O(L a^4),\qquad
 2\delta-\big(A(R)-A(K)\big)=L a^4/20+O(L a^6)
                            =\frac{9}{5L}\delta^2+O(\delta^3).
\]
This proves the upper half of (1) for every sufficiently small positive \(\delta\), not just for a subsequence of regular polygons.

## 3. Compactness at the microscopic scale

Take a sequence \(\delta_j\to0\) and almost-minimizers \(K_j\) with errors \(o(\delta_j^2)\). Use any width-one completions \(C_j\), let \(f_j,r_j\) be as above, and write \(A_R=(\pi-\sqrt3)/2\). The upper construction and Blaschke–Lebesgue give
\[
 0\le A(C_j)-A_R + \big[2\delta_j-(A(C_j)-A(K_j))\big]
  = A(K_j)-A_R+2\delta_j=O(\delta_j^2).
\tag{5}
\]
So all three terms in (4), and also \(A(C_j)-A_R\), are \(O(\delta_j^2)\).

Let \(\Theta_j\) be uniform modulo \(2\pi\). Define stationary functions on the real line by
\[
 U_j(s)=\delta_j^{-1}f_j(\Theta_j+\sqrt{\delta_j}\,s),\qquad
 R_j(s)=r_j(\Theta_j+\sqrt{\delta_j}\,s).
\]
The process \(U_j\) is continuous, \(U_j''\le1\), and \(U_j'^2\le 2U_j-\delta_j U_j^2\) almost everywhere. The functions \(\sqrt{2U_j}\) are globally 1-Lipschitz: apply the derivative bound on each positive interval and extend across zero endpoints by continuity. At a uniformly chosen phase,
\[
 {\mathbb E}U_j(0)=\frac{1}{2\pi},\quad
 {\mathbb E}U_j(0)^2=O(1),\quad
 {\mathbb E}\big(2U_j(0)-U_j'(0)^2\big)=O(\delta_j),\quad
 {\mathbb E}[(1-R_j(0))U_j(0)]=O(\delta_j).
\tag{6}
\]
These are (4)–(5) divided by their indicated factors of \(\delta_j\). The a.e. derivative exists almost surely at a uniform phase, and by stationarity the expected integrated slack on a bounded interval is its length times the same expectation.

The square roots form a tight family in the topology of local uniform convergence by their common Lipschitz constant and tight values at zero. Thus take a subsequential stationary limit \(U\) in that topology, using a Skorohod coupling to realize local uniform convergence a.s. The limit satisfies \(U\ge0,\ U''\le1\). Moreover derivatives converge almost everywhere: each \(U_j(s)-s^2/2\) and its limit are concave, so their slopes squeeze by forward and backward secants at all common differentiability points. Fatou on bounded intervals and (6) then gives
\[
                     U'^2=2U \quad\text{a.e. a.s.}
\tag{7}
\]
The second-moment bound gives uniform integrability of \(U_j(0)\), so \({\mathbb E}U(0)=1/(2\pi)\), and Fatou bounds the second moment of \(U(0)\) by the liminf. There is a separate crucial occupation bound: since \({\mathbb E}R_j(0)=1/2\), for any \(a>0\)
\[
 {\mathbb P}(U_j(0)>a)
  \le \tfrac12+a^{-1}{\mathbb E}[(1-R_j(0))U_j(0)]
  =\tfrac12+O(\delta_j/a).
\]
Local convergence in law (or Fatou under the coupling) gives
\[
                         p:={\mathbb P}(U(0)>0)\le\tfrac12.
\tag{8}
\]
Here we have not assumed the limiting completion is close in curvature measure to any particular Reuleaux triangle; the antipodal radius identity by itself supplies (8).

## 4. Classify the limiting cells and average them

On a positive connected component of \(U\), put \(v=\sqrt{2U}\). Then \(v'=\pm1\) a.e. By \(U''\le1\), \(U'\) is locally of bounded variation there, and \(v'=U'/v\) is also locally of bounded variation. A BV function with values in \(\{-1,1\}\) almost everywhere on an interval is locally piecewise constant with jumps (every transition costs two units of variation). There can be no jump from \(-1\) to \(+1\) for \(v'\) at positive \(v\), as it would be an upward jump of \(U'=vv'\), contradicting \(U''\le1\). Each bounded positive component \((a,b)\) therefore has
\[
              U(s)=\tfrac12 \min(s-a,b-s)^2 .
\tag{9}
\]
An unbounded component to the right would have \(v=s-a\) there and hence \(U(m)\to\infty\) along integers \(m\to+\infty\). Its probability is at most \({\mathbb P}(U(0)>M)\) for every \(M\), by stationarity and Fatou, so it is zero. The left case is the same, and an everywhere-positive function is impossible with the two slopes and no upward switches. All positive components are thus bounded almost surely.

Let \(B\) denote the half-length of the component containing the origin if \(U(0)>0\). Stationarity says that averaging over the component of a typical angle gives its ordinary uniform average. A direct mass-transport proof is to send from \(s\), if it is in a positive component \(I_s\), the mass density \(\phi(U(s))/|I_s|\) to all \(t\in I_s\), for \(\phi(u)=u\) or \(u^2\). Expected outgoing and incoming mass at zero agree by simultaneous translation invariance and Fubini; both vanish off positive components. Integrating (9) within a component therefore gives
\[
 {\mathbb E}U(0)=\tfrac16{\mathbb E}[B^2;U(0)>0],\qquad
 {\mathbb E}[U(0)^2]=\tfrac1{20}{\mathbb E}[B^4;U(0)>0].
\]
Cauchy–Schwarz and (8) imply
\[
 \liminf_j \frac1{\delta_j^2}\int f_j^2
      \ge 2\pi\,{\mathbb E}[U(0)^2]
      \ge 2\pi\,\frac{36}{20p}\left(\frac1{2\pi}\right)^2
      \ge \frac{9}{5\pi}.
\tag{10}
\]
For any subsequence approaching the liminf one can perform the same tightness argument. Equation (4) and \(A(C_j)\ge A_R\) then prove the lower half of (1).

One consequence is a local shape law for every asymptotically minimizing sequence at error \(o(\delta^2)\), independent of the chosen completions. Equality in the limiting chain forces \(p=1/2\) and \(B^2=6/\pi\) almost surely conditional on a positive component. Thus the scaled support gap at a uniformly random direction converges to the distribution with mass \(1/2\) at zero and, otherwise, \(Y^2/2\) for \(Y\) uniform on \([0,\sqrt{6/\pi}]\). This is a one-point law, not a uniqueness claim about how the cells are spaced; it follows in every subsequential limit from the same mass transport and equality in Cauchy–Schwarz. In addition the completion area excess over \(A_R\) is \(o(\delta^2)\) by the nonnegative deficit decomposition.
