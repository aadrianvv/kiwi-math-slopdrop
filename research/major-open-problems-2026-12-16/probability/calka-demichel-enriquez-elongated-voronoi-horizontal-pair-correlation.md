# Pair correlation at a high horizontal section of the half-plane Poisson–Voronoi tessellation

[Calka–Demichel–Enriquez, *Elongated Poisson–Voronoi cells in an empty half-plane*, Adv. Math. 410 (2022), 108721, p. 5](https://arxiv.org/pdf/2203.10806#page=5) ask for the pair correlation of the point process formed by intersecting the Voronoi skeleton with a horizontal line at height \(H\). We give exact finite-height formulas and the high-height limit, including its short- and long-distance behavior. [Baccelli–Kalamkar](https://arxiv.org/abs/2010.16116) study line sections of the different **full-plane** Poisson tessellation. The limiting power diagram below is the known \(\beta=0\) Laguerre diagram dual to a [Gusakova–Kabluchko–Thäle \(\beta\)-Delaunay diagram](https://arxiv.org/abs/2005.13875); Their [Theorem 6.4 and Proposition 6.5](https://arxiv.org/pdf/2005.13875#page=31) give its vertex intensity after rescaling, and their [subsequent mixing paper](https://arxiv.org/abs/2108.09472) gives broad mixing estimates. [Gusakova–in Wolde-Lübke, §3.2](https://arxiv.org/abs/2602.06906) develop general local Poisson–Laguerre convergence criteria. We give a direct common-process coupling for this section; the new claims here concern the explicit finite-height and limiting pair correlation, including the contact law.

## 1. Statement

Let \(\Xi_H\) be the set of horizontal coordinates of the intersections of the Voronoi skeleton of a unit-intensity Poisson process on \(\mathbb R\times(-\infty,0)\) with the line at height \(H>0\). Put \(\epsilon=H^{-4/3}\). There is a stationary point process \(Z_\epsilon\), defined below also for \(\epsilon=0\), such that \(H^{-1/3}\Xi_H\) has exactly its law. Its intensity \(I_\epsilon>0\) and its second factorial-moment density \(\rho_\epsilon(x,y)=K_\epsilon(|x-y|)\), off the diagonal, are given by (2)–(4). Thus the ordinary normalized pair-correlation function of the physical section at separation \(H^{1/3}r\) is \(g_\epsilon(r)=K_\epsilon(r)/I_\epsilon^2\).

As \(H\to\infty\), \(H^{-1/3}\Xi_H\) converges locally in law to \(Z_0\), and its intensity and pair correlation on this scale converge, the latter uniformly on compact \(r\)-intervals in \((0,\infty)\) (also after continuous extension to \(r=0\)). The limiting functions satisfy
\[
 I_0=(2/3)^{1/3}\Gamma(5/3),\qquad
 g_0(0+)={3\Gamma(7/3)\over 10\Gamma(5/3)^2}<1,\qquad
 |g_0(r)-1|\le C e^{-c r^3}\quad (r\ge1).
 \tag{1}
\]
The physical intensity is \(H^{-1/3}I_\epsilon\). In particular the high section is not asymptotically Poisson on its natural spatial scale.

## 2. Two exact quadratures

Write \(f_\epsilon(u)=\mathbf1_{\{u\ge0\}}/[2\sqrt{1+\epsilon u}]\), with the negative half-line defined to have density zero. Put \(F_\epsilon(b)=\int_0^b f_\epsilon(u)\,du\) for \(b\ge0\), and
\[
 B_\epsilon(s)=\int_{\mathbb R}F_\epsilon((s-v^2)_+)\,dv,\qquad
 U_\epsilon(s,t;r)=\int_{\mathbb R}F_\epsilon(\max\{0,s-v^2,t-(v-r)^2\})\,dv .
\]
These are the masses of one or two unioned lower power bowls. For \(J_\epsilon(s;x;L)\), integrate \(2(b-a) f_\epsilon(s-(a-x)^2)f_\epsilon(s-(b-x)^2)\) over \(a<b,\ a,b\in L\). Then
\[
 I_\epsilon=\int_0^\infty e^{-B_\epsilon(s)}J_\epsilon(s;0;\mathbb R)\,ds. \tag{2}
\]
For \(r>0\), let \(q=(s+r^2-t)/(2r)\) inside the integrals below and put
\[
 A_\epsilon(s;q)=\int_{a<q}2(q-a)f_\epsilon(s-a^2)\,da,\qquad
 D_\epsilon(t;r,q)=\int_{c>q}2(c-q)f_\epsilon(t-(c-r)^2)\,dc.
\]
There are two contributions, counting whether the breakpoints at \(0,r\) have a common active site:
\[
\begin{split}
 K_\epsilon^{(4)}(r)
 &=\int_0^\infty\!\int_0^\infty e^{-U_\epsilon(s,t;r)}
      J_\epsilon(s;0;(-\infty,q))J_\epsilon(t;r;(q,\infty))\,ds\,dt, \tag{3}\\
 K_\epsilon^{(3)}(r)
 &=\int_0^\infty\!\int_0^\infty e^{-U_\epsilon(s,t;r)}
       {f_\epsilon(s-q^2)\over 2r}\,A_\epsilon(s;q)D_\epsilon(t;r,q)\,ds\,dt,\qquad
 K_\epsilon=K_\epsilon^{(4)}+K_\epsilon^{(3)}. \tag{4}
\end{split}
\]
At \(\epsilon=0\), \(F_0(b)=b/2\) and \(J_0(s;x;L)=|L\cap(x-\sqrt s,x+\sqrt s)|^3/12\) for the stated intervals \(L\). The non-void factor of (4) simplifies to \((q+\sqrt s)^2(r+\sqrt t-q)^2/(16r)\) on \(s>q^2\) and zero off it. In this gate \(s-q^2=t-(q-r)^2\). Thus at the limit these are double integrals of completely elementary functions.

## 3. Proof of the formulas and of point-process convergence

Scale each original site from \((H^{1/3}v,-H^{-1/3}z)\) to \((v,z)\); the latter process has intensity \(dv\,dz\), \(z>0\). For the query point at scaled horizontal coordinate \(x\), subtract \(H^2\) from the squared distances and divide by \(H^{2/3}\). Minimizing the resulting distances is exactly minimizing \((v-x)^2+u\) over sites, where \(u=2z+\epsilon z^2\) and \(dz/du=f_\epsilon(u)\). The breakpoint process of this lower envelope is \(Z_\epsilon\). On any compact query interval and all \(\epsilon\in[0,1]\), a single reference site gives a finite uniform upper bound \(M\) on the minimum. Competitors must then lie at horizontal distance at most \(\sqrt M\) from the interval and have \(z\le M/2\); the common raw process contains only finitely many of them. Their affine functions after subtracting \(x^2\) have distinct slopes and almost surely no triple tie at a given \(\epsilon\), in particular at zero. The finite-envelope breakpoints converge locally almost surely under this coupling: at a limiting crossing the two active lines have distinct slopes and all the others are strictly above, and away from these crossings the winner is uniformly isolated on compact subsets. Fixed interval endpoints almost surely are not breakpoints in the limiting process. This proves local convergence in the topology of locally finite counting measures. For a fixed \(\epsilon>1\) finiteness follows by the same one-site argument.

A breakpoint at \(x\) has an ordered pair of active sites with horizontal coordinates \(a<b\); \(a\) wins just to the left and \(b\) just to the right, since the competing slopes are \(-2a,-2b\). All others are excluded precisely from the lower bowl of their common height \(s\). In the two-site Mecke integral, for fixed \(a,b\), transform the two vertical weights by \(u_i=s-(v_i-x)^2\). The Jacobian in \((x,s)\) is \(2(b-a)\), proving (2).

An ordered pair of breakpoints \(x<y\) has either two disjoint active pairs or one shared site. The sequence of horizontal coordinates of winners is increasing since their slopes are decreasing, so the four-site case must be \(a<b<c<d\), with left pair \(a,b\) and right pair \(c,d\). In the corresponding Mecke term use the one-breakpoint change twice, with heights \(s,t\). At \(y\) site \(b\) has lower power than \(a\), so exclusion of the left pair from the right open bowl is equivalent to \(s+(y-x)^2-2(y-x)(b-x)\ge t\). At \(x\) site \(c\) has lower power than \(d\), and the opposite exclusion is \(t+(y-x)^2+2(y-x)(c-y)\ge s\). With \(x=0,\ y=r\) these say \(b\le q\le c\). Therefore the allowed tuples are exactly the factors in (3), up to null equalities. The rest of the process must avoid the union of the open bowls, giving \(e^{-U_\epsilon}\).

In the shared-site case the order is \(a<b<c\), with left pair \(a,b\) and right pair \(b,c\). Holding \(u_b\) fixed, use
\[
 u_a=u_b+(b-x)^2-(a-x)^2,\qquad
 u_c=u_b+(b-y)^2-(c-y)^2.
\]
The transformation from \((x,u_b,y)\) to the three weights has absolute Jacobian \(4(b-a)(c-b)\). The active heights are \(s=u_b+(b-x)^2,\ t=u_b+(b-y)^2\). The inserted sites already obey both cross-exclusions since \(P_a-P_b\) increases after its zero at \(x\), and \(P_c-P_b\) decreases before its zero at \(y\) (where \(P_j\) denotes the power for site \(j\)); both are nonnegative at the opposite breakpoint. After Mecke first fixes the density in \(x,y\), set \(x=0,\ y=r\) and change \((u_b,b)\) to \((s,t)\), whose absolute forward Jacobian is \(2r\). Now \(b=q\) and \(u_b=s-q^2\), giving (4). These transformations are one-to-one on their ordered domains. There is no extra factor \(2\) in (3) or (4): each pair \(x<y\) is counted once in that half of the ordered-factorial measure, and the density on \(x>y\) is its reflection.

## 4. Limits and the diagonal

Always \(B_\epsilon(s)\ge c s^{3/2}/\sqrt{1+\epsilon s}\), by the smallest density on the bowl, and \(U_\epsilon\ge\max(B_\epsilon(s),B_\epsilon(t))\). Each \(J\) is bounded by \(C s^{3/2}\) in its own height. Thus (2)–(3) admit integrable bounds uniformly for bounded \(\epsilon\). For (4), use its pre-change variables \((s,b,a,c)\) from the three-site proof, where \(s=u_b+b^2\), \(|a|,|b|\le\sqrt s\), \(t=s-2rb+r^2\le(\sqrt s+r)^2\), and \(|c-r|\le\sqrt t\). The weights are at most \(1/2\), the Jacobian polynomial is bounded on these ranges by a polynomial in \(1+\sqrt s+r\), and \(e^{-U_\epsilon}\le e^{-B_\epsilon(s)}\). These bounds give a common integrable majorant for \(r\) in bounded intervals, including at zero, even though (4) has a \(1/r\) Jacobian in its later coordinates. The integrands are parameter-continuous almost everywhere, off their norm-equality and order boundaries. In (3), as \(r\downarrow0\) both cross inequalities require \(s=t\) in the limit, a null set. This proves continuity of the right-hand extensions and convergence locally uniformly as \(\epsilon\to0\) by dominated convergence along arbitrary convergent parameter sequences.

Now \(B_0(s)=J_0(s;0;\mathbb R)=(2/3)s^{3/2}\), yielding the first formula in (1). At \(r\downarrow0\) only the three-site contribution survives, with \(a<b<c\) all in \([-\sqrt s,\sqrt s]\) and Jacobian times the three weight densities equal to \((b-a)(c-b)/2\). The integral of \((b-a)(c-b)\) over ordered triples in an interval of length \(L\) is \(L^5/120\), by the two gap coordinates. Hence the raw contact limit is \((2/15)\int_0^\infty s^{5/2}e^{-(2/3)s^{3/2}}ds\). Dividing by \(I_0^2\) gives (1); strictness follows, for instance, from log-convexity of gamma, which gives \(\Gamma(7/3)\le2^{1/3}\) and \(1=\Gamma(2)\le\Gamma(5/3)^{3/4}2^{1/4}\).

Finally on \(\sqrt s+\sqrt t<r\) the bowls are disjoint, the pivot is between their horizontal supports, and (3) is exactly the product intensity integral there. On the remaining set \(\max(s,t)\ge r^2/4\); the discrepancy between (3) and \(I_0^2\) is bounded by a polynomial times an exponential tail, hence \(C e^{-c r^3}\), using \(U_0\ge(B_0(s)+B_0(t))/2\). The shared-site event has \(\sqrt s+\sqrt t\ge r\) automatically. In its pre-change coordinates, use \(t\le(\sqrt s+r)^2\) and \(U_0\ge c_1 r^3+c_2 s^{3/2}\) on this event, for suitably small positive constants, to bound its full integral by \(C e^{-c r^3}\) as well. This proves the long-distance assertion and completes the answer.
