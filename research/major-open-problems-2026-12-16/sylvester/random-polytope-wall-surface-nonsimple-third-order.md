# The unrestricted third-order coefficient at the anisotropic nonsimple apex

Use the notation of [the first two terms](random-polytope-wall-surface-nonsimple-anisotropy.md), i.e. scaled coordinates \(X=Ax,\ Y=By,\ H(X,Y)=\max(|X|,|Y|)\), and a finite convex \(F\ge H\) equal to \(H\) off a bounded set. Let \(D=\{F>H\}\), \(D_X,D_Y\) its two old-wall types, and \(r_*(A,B)\) be the infimum of replacement to old area ratio (all graph tests, no symmetry restriction). Write \(w_A=\sqrt{1+A^2}\), \(w_B=\sqrt{1+B^2}\), \(r_h=2/(w_A+w_B)\). Then for fixed \(B>0\),
\[
 \boxed{\quad r_*(A,B)=
       r_h\left(1-\frac{1}{6A^2}+o(A^{-2})\right)
       =\frac{2}{A}-\frac{2w_B}{A^2}
                      +\frac{2w_B^2-4/3}{A^3}+o(A^{-3}).\quad}     \tag{7}
\]
In particular the asymptotic improvement over the best single-plane cap is **exactly** \(1/(3A^3)\), not just of that order. The full graph can be anisotropic and nonsymmetric and need not have smooth boundary; the result does not assume near-optimizers converge after dividing their height deviations by \(A^{-2}\).

For the [actual upper mean-scale rate](random-polytope-wall-surface-mean-arbitrary-upper.md) of the uniform rectangular bipyramid, the apex dominates the base fractions for large \(A\). Thus with uniform \(g=1/\mathcal H^2(\partial K)\) its exactly linear far-upper rate slope has
\[
  \frac{\kappa_*}{2g}
      =1+\frac2A+\frac{4-2w_B}{A^2}
              +\frac{2w_B^2-8w_B+20/3}{A^3}+o(A^{-3}).
\]
This is a fixed-tail-rate slope as \(A\) varies, not a pressure assertion at a macroscopic critical argument.

## 1. Uniform stability of the loss region

Put \(\epsilon=A^{-2}\), \(d=(w_A-w_B)/(w_A+w_B)\to1\), and define
\[
 W=|D|,\quad P=|D_X|-|D_Y|,\quad
 V=\int_D|F_X|,\quad
 Z=\int_D(\sqrt{1+A^2F_X^2+B^2F_Y^2}-1).
\]
Then \(r(F)/r_h=(W+Z)/(W+dP)\). It suffices to consider graphs with \(r(F)\le r_h\), which includes arbitrarily close approximants to the infimum because of the quadratic cylindrical trial. In this range \(0\le Z\le dP\) and \(P\ge0\). The previous slice inequality \(P\le V\) and Jensen give
\(\sqrt{1+A^2(V/W)^2}\le1+dV/W\); squaring yields \(V/W\le2d/(A^2-d^2)=O(\epsilon)\). Consequently \(P,Z=O(\epsilon W)\).

As in the previous slice proof let \(K(Y)=\min_X F(X,Y)\), \(G(Y)=F(0,Y)\), and denote the interval \(\{K>|Y|\}\) by \(I=(-a,b)\). It is nonempty: otherwise \(K(0)=0\), implying \(F(0,0)=0\) since \(F(X,0)\ge|X|\); convexity on every ray from the origin to where \(F=H\) would give \(F=H\) everywhere. Here \(a,b>0\), \(K(-a)=a,K(b)=b\). Normalize by uniform dilation to \(a+b=2\), which leaves the area ratio unchanged. Let \(\ell\) be the endpoint chord of \(K\) on \(I\) and let \(C_{\rm sag}=\int_I(\ell-K)\). Put \(E=|D_Y\cap\{Y\notin I\}|\).

The previous slice identity, including the removed variation along the nearest minimizing path, gives
\(P\le 2\int(K-|Y|)-|D_Y|+V\).
Here \( |D_Y|=a^2+b^2+E\), because the entire plateau \(|X|<|Y|\) is lost for every \(Y\in I\). Since \(\int_I\ell=(a+b)^2/2\), this inequality reads
\[
      P\le V-\big[E+(a-b)^2+2C_{\rm sag}\big].                \tag{8}
\]
In particular all three nonnegative terms in brackets are \(O(\epsilon W)\). As \(W=2|D_Y|+P\), \(a+b=2\), and \(a^2+b^2\le4\), this first bounds \(W\) uniformly and then yields
\[
 W=4+O(\epsilon),\quad |a-1|+|b-1|=O(\sqrt\epsilon),
 \quad E+C_{\rm sag}=O(\epsilon),\quad
 K(Y)=1+O(\sqrt\epsilon)\quad(Y\in I).
                                                               \tag{9}
\]
For the last bound, \(\ell-K\) is nonnegative concave, zero at the endpoints, with maximum at most \(2 C_{\rm sag}/(a+b)=O(\epsilon)\) by the area of its inscribed two triangles. We also have \(|D\setminus\{Y\in I\}|=O(\epsilon)\): the \(Y\)-sector part is \(E\), and the \(X\)-sector part is bounded by the previous slice estimate \(|D_X(Y)|\le2(K(Y)-|Y|)+\int_{D(Y)}|F_X|\), whose first term vanishes outside \(I\).

For every measurable \(S\subset D\) the stronger variation bound
\[
                 \int_S|F_X|\le C\epsilon\sqrt{|S|}
                                           +C\epsilon^{3/2} \tag{10}
\]
holds. On \(A|F_X|\le1\) use the quadratic lower bound on \(\sqrt{1+A^2F_X^2}-1\) and Cauchy–Schwarz; on \(A|F_X|>1\) use its linear lower bound. The total area excess is \(Z=O(\epsilon)\), giving (10) after division by \(A\). In particular the \(X\)-sector loss outside \(I\) is actually \(o(\epsilon)\), by its slice bound and (10) on the outside part of \(D\).

## 2. First-order imbalance without a first-variation assumption

Fix \(q=1-\eta\) for any \(0<\eta<1/2\), keeping \(\eta\) fixed for the limit in \(A\). By (9), \(K(Y)>q\) throughout \(I\) for all large \(A\). The strict-loss slice for \(Y\in I\) is an interval \((-r_-(Y),r_+(Y))\) with wall contact \(F(\pm r_\pm,Y)=r_\pm\) and \(r_\pm\ge K(Y)\). Indeed the whole plateau is lost and the convex differences on the two outer half-lines are monotone towards contact (their slopes there are bounded in magnitude by the old recession slopes). Write \(e_\pm=r_\pm-K\); convexity in \(X\) gives \(\int_I(e_++e_-)\le V=O(\epsilon)\) by variation from the slice minimum to its two endpoints. It follows that
\[
 P=\int_I(e_++e_-)\,dY-(a-b)^2-2 C_{\rm sag}-E+o(\epsilon).
                                                               \tag{11}
\]

Set \(A_\pm(Y)=F(\pm q,Y)-K(Y)\) on \(I\). By integrating \(F_X\) over the omitted left and right slice tails, 
\[
 \int_I(e_++e_-)\,dY
     \le \int_I(A_++A_-)\,dY+C\epsilon\sqrt\eta+o(\epsilon).
\]
Indeed the total area in those tails is \(O(\eta+\sqrt\epsilon)\) by (9) and the integral bound on \(e_\pm\), so use (10). Also \(\int_I(A_++A_-)\le 2V=O(\epsilon)\), by the paths from the slice minimum. Integration by parts on the fixed interior rectangle therefore gives
\[
 \int_I(e_++e_-)\le
  \int_{I\times[-q,q]} X F_X\,dX\,dY
  +\int_{I\times[-q,q]}(F-K)\,dX\,dY
  +C\epsilon\sqrt\eta+o(\epsilon).                            \tag{12}
\]
Here the extra error from using the weight \(q\) at the endpoints is at most \((1-q)O(\epsilon)\).

We next charge the interior excess in (12) to the outside \(Y\)-sector loss and the chord sag. For \(|X|\le q\), put \(g_+(X)=F(X,b)-b\), \(g_-(X)=F(X,-a)-a\). These are nonnegative and **uniformly** \(O(\sqrt\epsilon)\): the nonnegative function \(F(X,Y)-K(Y)\) is 2-Lipschitz in \(Y\), its integral on \(I\) is at most \(V=O(\epsilon)\) by the slice-minimum paths, and its values at the endpoints are \(g_\pm(X)\). A bounded 2-Lipschitz nonnegative function on a fixed length interval with integral \(O(\epsilon)\) has supremum \(O(\sqrt\epsilon)\), by its one-sided triangular estimate. Thus the chord slope
\[
          \sigma_X=\frac{F(X,b)-F(X,-a)}2
                  =\tfrac12(b-a+g_+(X)-g_-(X))=O(\sqrt\epsilon).
\]
Convexity in \(Y\) implies \(F(X,b+t)\ge F(X,b)+\sigma_X t\) and \(F(X,-a-t)\ge F(X,-a)-\sigma_X t\) for \(t\ge0\). As \(q<\min(a,b)\), the ensuing strict loss on the two outer intervals is in the old \(Y\) sector, and has combined length at least
\[
        \frac{g_+(X)}{1-\sigma_X}+\frac{g_-(X)}{1+\sigma_X}.
\]
It follows from \(E=O(\epsilon)\) that
\(\int_{-q}^q(g_++g_-)\,dX\le E+O(\epsilon^{3/2})\).
Conversely on \(I\) convexity puts \(F(X,\cdot)\) below its endpoint chord, giving
\[
 \int_{I\times[-q,q]}(F-K)\,dX\,dY
           \le \int_{-q}^q(g_++g_-)\,dX+2q C_{\rm sag}
           \le E+2q C_{\rm sag}+o(\epsilon).
\]
Inserting this into (11)–(12), the \(E\) terms cancel and \(2q C_{\rm sag}-2C_{\rm sag}\le0\). We obtain the desired unrestricted finite inequality
\[
           P\le \int_{I\times[-q,q]}X F_X\,dX\,dY
                             +C\epsilon\sqrt\eta+o(\epsilon). \tag{13}
\]
The estimates are uniform over all normalized graphs with \(r(F)\le r_h\) at fixed \(\eta\); the constant on the explicit \(\sqrt\eta\) error is independent of \(\eta\). This handles the possible thin tails and angular perturbations without a differentiable perturbation ansatz.

## 3. Sharp dual inequality and matching cap

The integrand of \(Z\) is nonnegative, and on the interior rectangle in (13) it is at least \(\sqrt{1+A^2F_X^2}-1\). Pointwise, by the supporting-linear inequality for this last square root,
\[
       \sqrt{1+A^2 u^2}-1-dXu
          \ge \sqrt{1-d^2X^2/A^2}-1\qquad (|X|\le q).
\]
Consequently (13) and \(|I|=2\) give
\[
     Z-dP
       \ge-\frac{2d^2 q^3}{3A^2}
                -C\epsilon\sqrt\eta+o(\epsilon).
\]
Divide by \(W+dP=4+O(\epsilon)\) in the exact identity \(r(F)/r_h-1=(Z-dP)/(W+dP)\). Take \(A\to\infty\), then \(\eta\downarrow0\), obtaining the uniform lower bound on the scaled coefficient \(-1/6\). The explicit quadratic cylindrical test of the previous paper has the matching upper coefficient, since its bound in (1) is \(1-d^2/(6A^2)+o(A^{-2})\) relative to \(r_h\). This proves (7). Expanding \(r_h=2/A-2w_B/A^2+(2w_B^2-1)/A^3+o(A^{-3})\) and then \(1/(1-r_*)\) proves the stated slope expansion. \(\square\)

**Literature scope.** This proof uses neither an isoperimetric fixed-volume condition nor a fixed-angle capillary optimizer. The cited tangent variational problem and the single-plane comparison are credited in the first-two-terms manuscript; the new part is the unrestricted finite imbalance estimate (13) and its sharp dual coefficient. A targeted search found related capillarity in wedges and boundary random-polytope mean results, but no matching anisotropic nonsimple graph-quotient expansion.

## 4. Axial profile of asymptotically optimal graphs

The Fenchel bound also gives a shape consequence, with no regularity or exact-minimizer assumption. Suppose normalized tests \(F_A\) satisfy \(r(F_A)/r_h=1-1/(6A^2)+o(A^{-2})\). Then on compact subsets of the limiting square \((-1,1)^2\),
\[
        A^2(F_A)_X\longrightarrow X,\qquad A(F_A)_Y\longrightarrow0
                                      \quad\text{in local }L^1.    \tag{14}
\]
In particular for \(0<q_0,s_0<1\),
\[
  A^2\big(F_A(X,Y)-F_A(0,Y)\big)\longrightarrow \tfrac12X^2
       \quad\text{in }L^1([-s_0,s_0]_Y;L^\infty([-q_0,q_0]_X)).
                                                               \tag{15}
\]
The two-sided normalization is still \(a+b=2\) for the support of \(K-|Y|\); no vertical shift along \(Y\) is asserted in (15).

To see this, write \(u=A(F_A)_X,\ v=B(F_A)_Y\) and define the nonnegative Fenchel gap
\[
  G_A=\sqrt{1+u^2+v^2}-\frac{dX}{A}u
                      -\sqrt{1-\frac{d^2X^2}{A^2}} .
\]
In §3 retain this gap when replacing the area integrand on the interior rectangle in (13). On the assumed near-optimal sequence \(Z-dP=-2/(3A^2)+o(A^{-2})\), since \(W+dP=4+O(A^{-2})\). The integrated base term on \(I\times[-q,q]\) is \(-2d^2q^3/(3A^2)+O(A^{-4})\). Thus the limsup of \(A^2\) times the gap integral on any fixed compact rectangle inside the square is at most \(2(q^3-1)/3+C\sqrt{1-q}\), for all \(q\) sufficiently near one. Let \(q\uparrow1\); the gap integral there is \(o(A^{-2})\).

On a bounded disk of gradient pairs \((u,v)\), uniform convexity of \(\sqrt{1+u^2+v^2}\) bounds \(G_A\) below by a fixed multiple of the squared distance to its tilted optimizer \(\big((dX/A)/\sqrt{1-d^2X^2/A^2},0\big)\). Outside a fixed larger disk the gap grows at least linearly in \(\sqrt{u^2+v^2}\), since \(|dX|/A\to0\) uniformly. Cauchy–Schwarz on the first region and this linear bound on the second prove \(Au\to X\) and \(Av\to0\) in \(L^1\) on the compact rectangle. Since \(B\) is fixed positive, these are (14). Integrate the first convergence in \(X\) using absolute continuity of the slices, obtaining (15).
