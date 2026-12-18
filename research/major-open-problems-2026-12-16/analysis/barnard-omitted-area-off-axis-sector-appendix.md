# Appendix: off-axis sectors cannot maximize convex omitted area either

Same package as the [Barnard–Waniurski omitted-area theorem](barnard-waniurski-omitted-area-no-corner.md). The literal \(F_\alpha\) candidates there are pole-on-axis. The following supplementary bound removes that restriction in a smaller outer interval.

**Proposition.** If \(999/1000\le r<1\), no sector of opening less than \(\pi\), with any placement of the pole and conformal radius one, maximizes \(|B_r\setminus D|\) among normalized convex domains. Half-planes also fail there by the main theorem.

By the chamfering argument of the main note, a sector with vertex in \(B_r\) is not optimal. Suppose its vertex is at distance \(D\ge r\) from the pole. If either boundary ray fails to meet \(B_r\), its supporting line's inequality is redundant after intersecting the other half-plane with \(B_r\): any segment from the pole to an opposing point in this latter set would have met that ray inside \(B_r\). The omitted area is therefore at most one cap at pole-to-line distance at least \(1/2\), since the containing half-plane has conformal radius at least one. This loses to the available competitor beating the half-plane.

Assume then that both rays meet \(B_r\). Write \(a\le b\) for the two angles of the vertex-to-pole vector with the rays. Both are less than \(\pi/2\), since otherwise the distance to the pole is nondecreasing along that ray from the vertex. Put \(p=\pi/(a+b)>1\) and \(u=pa\in(0,\pi/2]\). The sector power map to a half-plane gives
\[
 R_D(0)=\frac{2D\sin u}{p}=1,\qquad
 a=\frac{u}{p},\quad b=\frac{\pi-u}{p}.
\]
For fixed \(u\) the two supporting-line distances \(p\sin(u/p)/(2\sin u)\) and \(p\sin((\pi-u)/p)/(2\sin u)\) increase with \(p\). Indeed their numerator derivative is \(\sin x-x\cos x>0\) for \(0<x<\pi\), since its derivative in \(x\) is \(x\sin x>0\). The conditions \(b<\pi/2\) and \(D\ge r\) give the lower bound
\[
 p_*= \max(2-2u/\pi,\,2r\sin u)\le p .
\]
The area of the union of the omitted caps is at most their sum at \(p=p_*\), by monotonicity of cap area in line distance. If the first entry in the maximum is used, \(b_*=\pi/2\) and that cap has zero area since \(D_*\ge r\). The other line distance is at least \(1/2\), again either by the half-plane radius bound or by \(p_*\sin(u/p_*)\ge\sin u\). This case cannot be optimal.

If the second entry is used, then \(D_*=r\) and \(a_*,b_*\) are positive and at most \(\pi/2\). Divide areas by \(r^2\) and let
\[
 \Phi(x)=\frac{\pi}{2}-x-\frac{\sin(2x)}2\qquad(0\le x\le\pi/2)
\]
be the unit-disk cap area at line distance \(\sin x\). Since \(r\le1\) and \(\Phi\) decreases, the sum is bounded above by
\[
 \Phi(A)+\Phi(B),\qquad
 A=\frac{u}{2\sin u},\quad B=\frac{\pi-u}{2\sin u}.
 \tag{1}
\]
Here \(B\le b_*\le\pi/2\), which implies \(\sin u+u/\pi\ge1\) and hence \(u>4/5\). Indeed the left side increases on \([0,\pi/2]\), and at \(4/5\) it is less than one using \(\pi>223/71\) and the fifth-order sine upper bound.

For completeness, the following rational bounds certify \((1)<153/250\) throughout the permitted interval. \(A\) increases and \(B\) decreases by differentiation. Use \(223/71<\pi<22/7\) and
\[
 P_7(x)=x-x^3/6+x^5/120-x^7/5040\ \le\ \sin x
 \ \le\ P_5(x)=x-x^3/6+x^5/120
\]
at the positive arguments below (all at most \(127/50\)).
* If \(4/5<u\le1\), then \(A>11/20\), \(B>127/100\), by evaluating their respective lower endpoint bounds with \(P_5\). Since \(P_7(11/10)>891/1000,\ P_7(127/50)>554/1000\), the sum is less than \(22/7-11/20-127/100-1445/2000<153/250\).
* If \(1\le u\le6/5\), then \(A>297/500\), \(B>26/25\) the same way. Since \(P_7(297/250)>927/1000,\ P_7(52/25)>871/1000\), the upper bound is \(22/7-297/500-26/25-1798/2000<153/250\).
* If \(6/5\le u\le\pi/2\), then \(A>643/1000\) by \(P_5(6/5)\), while \(A\le\pi/4\) and \(A+B\ge\pi/2\). Thus the sum is at most \(\Phi(A)+\Phi(\pi/2-A)=\pi/2-\sin(2A)\), which is less than \(11/7-2399/2500<153/250\) by \(P_7(643/500)>2399/2500\).

In contrast, the normalized omitted cap area of a conformal-radius-one half-plane is \(Q(r)=\arccos(1/(2r))-(1/(2r))\sqrt{1-1/(4r^2)}\). It satisfies \(0<Q'(r)\le r^{-2}\) and \(Q(1)=\pi/3-\sqrt3/4>223/213-13/30\), using \(\sqrt3<26/15\). Therefore throughout \(999/1000\le r<1\) it is greater than \(223/213-13/30-1/999>153/250\). This beats the two-cap upper bound. In all cases, either the interior corner can be improved directly or the sector is no better than the nonextremal half-plane, proving the proposition.
