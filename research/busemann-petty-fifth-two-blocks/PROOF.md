# The fifth Busemann–Petty problem for two orthogonal blocks

Research draft. Proposed proof, pending independent review.

## 1. The result

The [1956 list of Busemann and Petty](https://doi.org/10.7146/math.scand.a-10457) asks in Problem 5 whether the constancy condition
\[
    h_K(u)\operatorname{vol}_{n-1}(K\cap u^\perp)=C
                          \quad (u\in S^{n-1})                    \tag{1}
\]
forces an origin-symmetric convex body \(K\subset\mathbb R^n\), \(n\ge3\), to be an ellipsoid. Here \(h_K\) is the support function. This product is \(n\) times the maximum volume of a cone with that central section as base and apex in \(K\). For this formulation and a solution near ellipsoids without any block assumption, see [Alfonseca, Nazarov, Ryabogin and Yaskin, pp. 1–3](https://arxiv.org/pdf/2101.08384).

**Theorem.** Suppose \(n=k+m\ge3\), \(k,m\ge1\), and in some linear coordinates \(K\) is invariant under \(O(k)\times O(m)\) acting on the two blocks \(\mathbb R^k\oplus\mathbb R^m\). Then (1) holds if and only if \(K\) is an ellipsoid. In particular this covers all origin-symmetric bodies of revolution in every dimension \(n\ge3\).

This is a restricted-class theorem, not a resolution of Problem 5 for arbitrary bodies. No smoothness, positive curvature or proximity to a ball is assumed. The product in (1) is multiplied by \(|\det T|\) under \(T\in GL(n)\) with the corresponding change of hyperplane, by the cone formulation. It therefore suffices to assume the orthogonal symmetries directly, and the converse follows from the ball. Interchanging blocks if necessary we take \(k\ge2\).

## 2. Differentiating the section, not the body

Let
\[
      F(x,y)=\|(x,y)\|_K^2=U(|x|^2,|y|^2),\qquad D=U_1,\quad E=U_2 .
\]
Here the norm is the gauge of \(K\). The function \(U\) is homogeneous of degree one on the positive quadrant, nondecreasing in each variable by the symmetries and convexity of the norm. Derivatives are used only almost everywhere. The planar norm profile \(\sqrt{U(r^2,s^2)}\) is locally Lipschitz, so \(D,E\) exist outside a null set of ratios \(r/s\in(0,\infty)\), are nonnegative and homogeneous of degree zero, and satisfy
\[
 D(r^2,s^2)\le C_K\frac{\sqrt{r^2+s^2}}r,\qquad
 E(r^2,s^2)\le C_K\frac{\sqrt{r^2+s^2}}s.                        \tag{2}
\]
These follow by the norm Lipschitz bound and the chain rule. We may ignore the axes when computing these derivatives.

Fix unit coordinate vectors \(e,e'\) in the blocks. For \(0<\theta<\pi/2\) put \(a=\cos\theta,\ b=\sin\theta,\ u=(a e,b e')\). Parametrize \(u^\perp\) isometrically by
\[
           (x,y)=(b t e+\xi,-a t e'+\eta),
   \quad t\in\mathbb R,\quad \xi\in\mathbb R^{k-1},\quad
                               \eta\in\mathbb R^{m-1},
\]
with perpendicular coordinates in the respective blocks. A zero-dimensional variable is omitted. Write \(Z\) for the integral of \(\exp(-F(x,y))\) in these parameters, and \(\mathbb E\) for the normalized integral. By layer integration \(Z\) is a fixed dimensional multiple of the section volume in (1). It is bounded above and below by positive constants depending on \(K\). In expectations \(D,E\) are always taken at
\[
              (b^2 t^2+|\xi|^2,\ a^2 t^2+|\eta|^2).
\]
At every mixed \(\theta\) the ratio \(r/s=|x|/|y|\) avoids the exceptional null set almost surely, since \(k-1\ge1\) and we may vary \(|\xi|\) while fixing \(t\ne0,\eta\). The same holds at \(b=0\); if \(m\ge2\) it holds at \(a=0\) also. For \(m\ge2\) the ratio law weighted by \(t^2\) has density positive almost everywhere on \((0,\infty)\), even for these endpoints: vary both perpendicular radii with \(t\ne0\). For \(m=1\) and \(a>0\) its density is positive almost everywhere on \((b/a,\infty)\) and zero below \(b/a\). These statements follow directly from radial coordinates and the strictly positive exponential density.

By (1), \(h=h_K(u)\) is proportional to \(1/Z\). Differentiating under the integral and integrating by parts in \(t\) give
\[
 \frac{h'}{h}=2ab\,\mathbb E[t^2(D-E)],\qquad
            1=2\,\mathbb E[t^2(b^2D+a^2E)].                      \tag{3}
\]
Indeed the derivative of \(F\) in \(\theta\) is \(2ab t^2(D-E)\); difference quotients of the integrand are dominated by a quadratic polynomial times a decaying Gaussian by norm equivalence and the Lipschitz bound. The second identity integrates \(\partial_t(t e^{-F})\), justified by absolute continuity and Gaussian tails. No differentiability of \(K\) has been presumed.

At this normal, any support point has the form \((X e,Y e')\) with \(X,Y\ge0\), since for fixed block lengths inner products are maximized by alignment. Differentiability of \(h\) in \(\theta\) gives \(aX+bY=h\), \(-bX+aY=h'\). Thus there is just one such point and
\[
         X=2a h\,\mathbb E[t^2E],\qquad
         Y=2b h\,\mathbb E[t^2D].                                \tag{4}
\]
Also at the pure normal \(u=(e,0)\), differentiation at \(\theta=0\) is valid by the same null-set and domination argument, with \(h'=0\); every support point there is \((h e,0)\) by testing all choices of \(e'\). If \(m\ge2\) the analogous statement holds at \((0,e')\).

## 3. Boundedness at the potentially singular axes

The pure first-block support property implies \(E>0\) wherever the derivatives exist in the positive quadrant. Otherwise, for fixed nonzero \(x\), monotonicity and convexity of \(s\mapsto F(x,s e')\) would make it constant from 0 to a positive \(s\). After scaling to the boundary this gives a support point with a maximal first coordinate and nonzero second block, which is impossible. Also \(D\) is bounded below by a positive constant whenever \(r/s\) is sufficiently large: normalize \(r=1\), use continuity at \((1,0)\), and bound the radial derivative of the convex function \(r\mapsto F(r e,s e')\) from below by the secant between \(r=0\) and \(r=1\). For \(m\ge2\), by the second pure support property we likewise have \(D>0\) at every differentiability ratio. For \(m=1\) we postpone this last assertion.

For all mixed \(a,b\), (4) now shows \(X,Y>0\). Moreover \(\mathbb E[t^2D]\) is bounded below by a positive constant uniformly over mixed directions. Indeed restrict \(1\le |t|\le2,\ |\eta|\le1\) and \(|\xi|\) to a fixed annulus of sufficiently large radius, giving a large first-to-second length ratio, and use positivity of the exponential on that bounded set. Hence
\[
       L(a,b):=\frac{Xb}{Ya}
          =\frac{\mathbb E[t^2E]}{\mathbb E[t^2D]}                \tag{5}
\]
is bounded above when \(a\ge1/2\): the numerator is uniformly bounded there by (2), since \(s\ge a|t|\).

At a smooth ratio \(r/s\) of the norm profile with both partial derivatives positive, the support normal to the corresponding boundary point is proportional to \((r D,s E)\) in block lengths. Consequently
\[
                            E/D=L(a,b)                            \tag{6}
\]
for this normal. For sufficiently large \(r/s\), every such normal has \(a\ge1/2\). Otherwise a limiting support normal at a point on the pure first-block ray would have positive second component. A mixed limiting normal is impossible by \(Y>0\) in (4), and a pure second-block normal cannot support there. Thus \(E/D\) is essentially bounded above near \(r/s=\infty\). There \(D\) is bounded above by (2), so \(E\) is bounded there, and elsewhere the bound on \(E\) follows directly from (2). This proves an essential bound on \(E\) over all ratios. If \(m\ge2\), reversing the roles of the blocks gives the corresponding bound on \(D\).

For \(m=1\) we must still exclude a flat pure second-block face. From (4) and the uniform bound on \(E\), \(X=O(a)\) as \(a\downarrow0\). If the second-block support height \(h_0\) were attained by a point with first-block length \(R>0\), then
\[
                 aR+b h_0\le h=aX+bY\le aX+b h_0 ,
\]
a contradiction. Thus support there is unique as well, and the earlier convexity argument gives \(D>0\) at differentiability ratios also in this case. We will not need \(D\) bounded at the second-block axis when \(m=1\).

## 4. Maximum principle

Let \(M\) be the essential supremum of \(E/D\) over positive length ratios. By (5)–(6), positivity and the bounds just proved, \(0<M<\infty\). On the open arc \(L(a,b)\) is a weighted mean of \(E/D\) with positive weight \(t^2D\) relative to the section probability, and (6) sees almost every ratio. Hence
\[
                  M=\sup_{a,b>0,\ a^2+b^2=1} L(a,b).              \tag{7}
\]
At an endpoint where the section still samples all positive ratios, use the right side of (5) to define \(L\), taking value zero if the denominator is infinite. This applies at \((1,0)\) for all \(m\), and at \((0,1)\) for \(m\ge2\). At every such endpoint \(L\le M\), and the extension is upper semicontinuous there. Indeed the unnormalized numerator converges by the bound on \(E\) and dominated convergence; the unnormalized denominator is lower semicontinuous by Fatou. Along any given sequence of parameters the derivatives in these integrals converge almost everywhere at a limiting differentiability ratio: gradients of a convex function converge at points of differentiability as one approaches through differentiability points, and both block lengths of the limiting section point are positive almost everywhere. These arguments also give continuity on the open arc, where \(r\ge b|t|\) in (2) bounds the denominator integrand after multiplication by \(t^2\).

If \(m\ge2\), a maximum is attained on the closed arc, and the averaging identity forces \(E/D=M\) almost everywhere on \((0,\infty)\).

If \(m=1\), approaching \((0,1)\) samples only the tail \(r/s\ge b/a\). By (6) and the limiting support-normal observation in §3,
\[
    \limsup_{a\downarrow0}L(a,b)
        \le\lim_{T\to\infty}\operatorname*{ess\,sup}_{r/s>T}E/D
        \le L(1,0).
\]
Thus the supremum in (7) is attained either at \((1,0)\) or at a mixed normal. In the mixed case the average forces \(E/D=M\) almost everywhere on the tail \(r/s>b/a\); the same display's second inequality gives \(L(1,0)=M\) again. Since \(M>0\), the denominator at \((1,0)\) is then finite, and the average there samples all positive ratios, proving \(E/D=M\) almost everywhere in this case as well.

Finally \(U_2=M U_1\) almost everywhere. Writing \(U(p,q)=p\,w(q/p)\) on the positive quadrant, this gives \((1+M z)w'(z)=M w(z)\) almost everywhere. Local absolute continuity gives \(w(z)=A(1+M z)\) with \(A>0\). Continuity now gives \(F(x,y)=A(|x|^2+M|y|^2)\) everywhere. This is the required ellipsoid.
