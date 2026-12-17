# Evaluating an anisotropic nonsimple apex to two terms

For \(A>B>0\), consider the cone with lower graph \(h(x,y)=\max(A|x|,B|y|)\). For every finite convex graph \(f\ge h\) equal to \(h\) outside a bounded set, let \(r(f)\) be the ratio of replacement surface area to lost old cone-wall area (ignore graph tests with no loss). Set \(r_*(A,B)=\inf_f r(f)\); for constant wall density \(g\) the sharp vertex efficiency is \((1-r_*)/(2g)\). This is the nonsimple optimizer in [the rectangular-bipyramid example](random-polytope-wall-surface-nonsimple-barrier.md). Put
\[
  w_A=\sqrt{1+A^2},\quad w_B=\sqrt{1+B^2},\quad
  d=\frac{w_A-w_B}{w_A+w_B},\quad r_h=\frac2{w_A+w_B},
  \quad b=\frac{2w_B}{w_A+w_B}.
\]

**Theorem.** Uniformly for \(A>B>0\),
\[
 \frac{r_h}{\sqrt{1+d^2/A^2}}\ \le\ r_*(A,B)
 \ \le\
 r_h\left[1-\frac{d^2/(6A^2)+d^3/(30A^4)}{1-bd/(3A^2)}\right].
                                                               \tag{1}
\]
In particular for \(B>0\) fixed and \(A\to\infty\),
\[
 r_*(A,B)=\frac2A-\frac{2\sqrt{1+B^2}}{A^2}+O_B(A^{-3}),\qquad
 \frac13\le \liminf_{A\to\infty}A^3(r_h-r_*)\le
 \limsup_{A\to\infty}A^3(r_h-r_*)\le1.                       \tag{2}
\]
Thus the full nonsimple optimum is asymptotically twice the relaxed flux's replacement ratio \(1/w_A\), and its improvement over the best one-plane cap has exactly order \(A^{-3}\). This is an evaluation to two terms of the *unrestricted* convex-graph optimum, not assuming cylinder symmetry. Within the even cylindrical graphs of §3 the third-order improvement has exact limit \(1/3\); the [unrestricted companion](random-polytope-wall-surface-nonsimple-third-order.md) proves the same coefficient for all convex graphs.

For the motivating \(A=3,B=2\) example, the unrestricted ratio is in \([0.3698794,0.3702801]\), while the relaxed flux gives \(1/\sqrt{10}\approx0.31623\). At the end we translate these bounds to the exact large-deviation cutoff.

## 1. A slice inequality forcing both wall directions to share loss

Set \(X=Ax,\ Y=By,\ H(X,Y)=\max(|X|,|Y|)\), and let \(F(X,Y)=f(X/A,Y/B)\). Write \(D=\{F>H\}\) and \(D_X=D\cap\{|X|>|Y|\}\), \(D_Y=D\cap\{|Y|>|X|\}\). The missing diagonal has planar measure zero. The key inequality is
\[
                       |D_X|-|D_Y|\le\int_D |F_X|.          \tag{3}
\]
This deliberately controls the imbalance of the two kinds of old walls by a directional variation of the *replacement* graph.

For fixed \(Y=y\) define \(G(y)=F(0,y)\), \(K(y)=\min_X F(X,y)\); the latter is finite and attained since \(F\ge|X|\). Both are convex in \(y\) (use partial minimization for \(K\)), \(G\ge K\ge|y|\), and equal \(|y|\) for large \(|y|\). All slice calculations below are valid at almost every \(y\). Globally the directional slopes of \(F\) have absolute value at most one, since \(F\) is convex and has the same linear recession slopes as \(H\); in particular the slice differences are absolutely continuous and compactly supported. Stieltjes integration by parts of \(F(\cdot,y)-H(\cdot,y)\) against \(\mathrm{sgn}X\) yields
\[
 |D_X(y)|=2(G(y)-|y|)+\int_{D(y)}\mathrm{sgn}(X)F_X(X,y)\,dX .
                                                               \tag{4}
\]
Indeed \(H_X=\mathrm{sgn}X\) on the \(X\)-dominant sector and zero on the interior of the other sector, while \(F-H\) and its a.e. derivative vanish off \(D(y)\).

Take a minimizer of \(F(\cdot,y)\) closest to 0. If it is on the right, the function is nonincreasing until it, while \(H(X,y)\) is nondecreasing on that same interval; if an earlier point of the path met \(H\), the function would be constant afterward and attain its minimum earlier. Hence the path to the minimizer lies in strict loss except possibly at the endpoint. The reflected argument handles a minimizer on the left. The contribution of the path to the signed integral in (4) is exactly \(-(G-K)\), while its contribution to total variation \(\int_{D(y)}|F_X|\) is \(G-K\). If the minimizer is zero both terms vanish. Consequently
\[
                  |D_X(y)|\le 2(K(y)-|y|)
                                  +\int_{D(y)}|F_X|.        \tag{5}
\]
For \(K(y)>|y|\), all \(|X|<|y|\) belong to \(D_Y(y)\), so \(|D_Y|\ge2\int_{\{K>|y|\}}|y|\,dy\). The strict-loss set for the convex \(K\ge|y|\) is empty or an interval \((-a,c)\): \(K-|y|\) is convex and nonnegative on either half-line and is zero for large distance. In the nonempty case convexity bounds \(K\) by its endpoint chord joining \((-a,a)\) and \((c,c)\), hence
\[
 \int_{\{K>|y|\}} K(y)\,dy\le \tfrac12(a+c)^2
            \le a^2+c^2=2\int_{\{K>|y|\}}|y|\,dy .
\]
Thus \(2\int(K-|y|)\le |D_Y|\). Integrating (5) proves (3). No symmetry of \(F\) and no convexity of the planar strict-loss set \(D\) was required.

## 2. Global sharp scale and an explicit better-than-planar cap

The common coordinate Jacobian \(1/(AB)\) cancels from the area ratio. The old area is \(w_A|D_X|+w_B|D_Y|\), the new area is \(\int_D\sqrt{1+A^2F_X^2+B^2F_Y^2}\). Put \(s=|D|^{-1}\int_D|F_X|\). From (3) and Jensen,
\[
 r(f)\ge r_h\frac{\sqrt{1+A^2s^2}}{1+d s}.
\]
Minimizing this scalar expression at \(s=d/A^2\) gives the left side of (1). The bound remains valid for arbitrarily many facets or smooth convex graph replacements.

For the other side put \(t=d/A^2\) and
\[
 k_t(X)=
 \begin{cases}
  1-\tfrac12 t(1-X^2),& |X|\le1,\\
  |X|,& |X|\ge1,
 \end{cases}
 \qquad F(X,Y)=\max(k_t(X),|Y|).
\]
Since \(0<t\le1/4\) (use \(d/A^2\le(w_A+1)^{-2}\)), the slopes glue convexly, \(k_t\ge|X|\), and \(F\) agrees with \(H\) outside a compact rectangle. For \(|X|<1\) the deleted segment is \(|Y|<k_t(X)\); its \(X\)-dominant portion has length \(2|X|\). The exact ratio of this cap is
\[
 r(F)=\frac{\int_0^1 k_t(X)\sqrt{1+A^2t^2X^2}\,dX}
               {w_B\int_0^1 k_t(X)\,dX+(w_A-w_B)/2}.
\]
The denominator is \((w_A+w_B)(1-bt/3)/2\). The numerator is at most \(1-t/3+A^2t^2/6-A^2t^3/30\), by \(\sqrt{1+z}\le1+z/2\) under the integral. Substitution of \(t=d/A^2\) gives exactly the right side of (1). It improves strictly on the horizontal cap for every \(A>B\). As recalled in [the earlier example](random-polytope-wall-surface-nonsimple-barrier.md), the horizontal cap is the best among single planes. Expanding (1) with fixed \(B\) proves (2). The explicit curved cylindrical cap gives the stated \(1/3\) lower bound on the improvement coefficient; allowing noncylindrical test graphs is essential in the other bound.

## 3. Exact third coefficient within the even cylindrical subclass

For comparison in this subclass, write \(F(X,Y)=\max(k(X),|Y|)\), with \(k\) even, convex, \(k\ge|X|\) and equal to \(|X|\) except in a bounded nonempty interval. Normalize that interval to \((-1,1)\) by a common dilation. On \([0,1]\), put \(s(X)=k'(X)\in[0,1]\), nondecreasing, and \(m=1-\int_0^1 k=\int_0^1 X s(X)\,dX\). The ratio formula above is still exact, with \(tX\) replaced by \(s(X)\).

It is enough to consider ratios \(\le r_h\). The global lower bound before minimizing in §2 then implies \(\overline{|F_X|}=O(A^{-2})\). For these cylinders that mean is \(\int_0^1 k s/\int_0^1 k\), so \(m=O(A^{-2})\) using \(k\ge X\) and \(k\le1\). Monotonicity of \(s\) gives \(\int_0^1s\le4m\) (the second half has at least the first half's integral and its points satisfy \(X\ge1/2\)). Thus \(k=1+O(A^{-2})\) uniformly. If \(L=\sqrt{1+A^2s^2}\), the ratio being at most \(r_h\) gives \(\int k(L-1)\le(1-b)m=O(A^{-2})\), hence \(\int(L-1)=O(A^{-2})\). In the difference between the numerator and the denominator divided by \((w_A+w_B)/2\) we may replace \(k\) by 1 in the product \(k(L-1)\) at error \(O(A^{-4})\). Dropping the nonnegative \(b m\), the difference is bounded below by
\[
    \int_0^1(\sqrt{1+A^2s(X)^2}-1-Xs(X))\,dX -O(A^{-4})
       \ge \int_0^1(\sqrt{1-X^2/A^2}-1)\,dX-O(A^{-4})
       =-\frac1{6A^2}+O(A^{-4}).
\]
The pointwise bound is the supporting-linear inequality for \(\sqrt{1+A^2s^2}\), valid for \(A>1\). The normalized denominator is \(1-bm=1-O_B(A^{-3})\). Combining with the explicit quadratic cap proves that the best even-cylindrical ratio divided by \(r_h\) is \(1-1/(6A^2)+o(A^{-2})\). The [unrestricted companion](random-polytope-wall-surface-nonsimple-third-order.md) rules out any larger coefficient.

## 4. The actual nonsimple cutoff, not the relaxed flux value

For \(K_{A,B}=\{\max(A|x|,B|y|)+|z|\le1\}\) with uniform wall density, let \(S(K)=4(w_A+w_B)/(AB)\), \(g=1/S(K)\). The two apex tangent tests have replacement fraction \(r_*(A,B)\). At a base vertex the flux minimum for the convex hull of its incident unit normals is
\[
             \left(\frac{w_A^2}{A^2}+\frac{w_B^2}{B^2}\right)^{-1/2}.
\]
Equalize vertical signs in each of the two directional pairs and minimize the Euclidean norm between the remaining orthogonal horizontal vectors. This minimum is a lower bound on that vertex's true replacement fraction and stays positive as \(A\to\infty\) with \(B\) fixed. The apex fraction is \(O(A^{-1})\), so the apex efficiency dominates at large \(A\), and also at \(A=3,B=2\) by (1). Constant densities and the elongated-cap lemma bound every longitudinal edge coefficient by an incident vertex's coefficient (the per-slice chord gives the transverse bound); hence the sharp deterministic rate in dimension three is controlled by these apexes.

Accordingly the cap slope in the [exact upper mean-scale rate](random-polytope-wall-surface-mean-arbitrary-upper.md) is
\[
        \kappa_*=\frac{2g}{1-r_*(A,B)},\qquad
        \frac{\kappa_*}{2g}
             =1+\frac2A+\frac{4-2w_B}{A^2}+O_B(A^{-3}).       \tag{6}
\]
Relaxed flux would incorrectly substitute \(r=1/w_A\) at the apex, giving first relative correction \(1/A\), not \(2/A\). All edge wedge replacement fractions are bounded away from zero at fixed \(B\) as \(A\to\infty\): for a base side they are \(A/w_A\) or \(B/w_B\), and for an apex-to-base edge they are \(\sqrt{(1+1/(w_Aw_B))/2}\). Thus the independent angular block's pressure is finite strictly beyond \(\kappa_*\) for large \(A\) (and for \(A=3,B=2\)), by the wedge bound in §1 of the arbitrary-upper paper. The actual upper rate has its linear continuation at large \(x\) with slope \(\kappa_*\); this statement is about the tail rate, not equality of untruncated pressure at the macroscopic critical argument. For \(A=3,B=2\) the corresponding slope lies in \([0.8819357,0.8824968]\).

**Prior scope.** The surrounding literature on cone/capillary perimeter, such as [anisotropic capillary hypersurfaces in a wedge](https://www.jstage.jst.go.jp/article/jsiaml/13/0/13_76/_article/-char/en), addresses different contact or fixed-volume variational problems. The boundary random-polytope work of [Reitzner–Schütt–Werner](https://arxiv.org/abs/1911.05917) addresses mean face and volume asymptotics. A targeted search did not locate an evaluation of this bounded convex-graph replacement/old-area quotient on the nonsimple rectangular cone. The geometric comparison specific to this claim is (3); existing single- and two-cap computations are credited above.
