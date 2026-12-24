# Good sample sizes for the Bárány–Larman wet-part bound: upper versus lower density

Research draft, 19 December 2026. A positive recurrence theorem for all absolutely continuous sampling laws, and a smooth strictly positive radial counterexample to positive lower natural density, already in the plane.

Let \(P_n=\operatorname{conv}(X_1,\ldots,X_n)\) for i.i.d. samples of a probability law \(\mu\) on \(\mathbb R^d\), \(M_n=1-\mu(P_n)\), and let \(w_\mu(t)\) measure the union of closed halfspaces of \(\mu\)-mass at most \(t\), as in [Bárány–Fradelizi–Goaoc–Hubard–Rote, *Random polytopes and the wet part for arbitrary probability distributions*, Ann. Henri Lebesgue 3 (2020), 701–715](https://www.numdam.org/item/10.5802/ahl.44.pdf#page=7). Their §2.4, printed p. 707, asks whether the classical upper bound \(\mathbb E M_n\le w_\mu(c/n)\) can hold on sample sizes of positive density for general laws, and whether it can hold at only finitely many sample sizes. The exact no-prefactor form is their Theorem 1.1. The distinction between upper and lower natural density is decisive.

**Theorem.** For \(c,C>0\) write
\[
 G_{c,C}(\mu)=\{n\ge2:\mathbb E M_n\le Cw_\mu(c/n)\}.
\]
1. For every \(d\) and \(\varepsilon>0\) there is a constant \(c=c(d,\varepsilon)\) such that \(G_{c,1}(\mu)\) has upper natural density at least \(1-\varepsilon\) for every non-atomic \(\mu\) assigning zero mass to points of depth zero. This includes every absolutely continuous probability law on \(\mathbb R^d\).
2. In every \(d\ge2\) there exists a single radial probability law with a \(C^\infty\) density, supported on the closed unit ball and strictly positive throughout its interior, for which \(G_{c,C}(\mu)\) has lower natural density zero for **every** fixed \(c,C>0\). For the same law, \(G_{4,1}(\mu)\) has upper natural density one. In particular allowing a fixed multiplicative constant cannot rescue a positive-lower-density theorem.

For every non-atomic law, even with positive zero-depth mass, the positive-upper-density conclusion holds with any fixed prefactor \(C>1\) and \(c=c(d,\varepsilon)\). The exact no-prefactor conclusion cannot hold over that broader class; see the direct consequence of the original two-circle example in §4 below. No finite-good-size conclusion is asserted for absolutely continuous laws; part 1 rules one out when \(c\) can be chosen as in the theorem.

**Prior scope.** The original paper proves a logarithmic-scale estimate and its necessity on a subsequence, uses concentric circles for sharp drops, and explicitly suggests thin annuli/spherical shells for continuous variants in its final discussion of the construction [author copy, §4.4](https://page.mi.fu-berlin.de/rote/Papers/pdf/Random%2Bpolytopes%2Band%2Bthe%2Bwet%2Bpart%2Bfor%2Barbitrary%2Bprobability%2Bdistributions.pdf#page=12). The negative proof uses that geometry and controls entire intervals and full-support smoothness. The positive proof uses [Hayakawa–Lyons–Oberhauser (2023), Theorem 14](https://arxiv.org/pdf/2101.04250#page=12); [Pafis, *Random polytopes under wet-part doubling* (2026), §3.1 and Corollary 6.1](https://arxiv.org/pdf/2612.01179) also uses that input for an all-size multiplicative comparison under wet-part doubling and answers the separate log-concave clause. Neither of those assertions is the sample-size density theorem here.

## 1. Depth containment and large good blocks

Let \(q(x)\) be the infimum of the \(\mu\)-masses of closed halfspaces through \(x\). This is Borel: for a fixed unit normal the halfspace mass is upper semicontinuous in \(x\), by the closed-side inequality and reverse Fatou; the infimum preserves upper semicontinuity. For the original wet region \(W_\mu(t)\) we have \(\{q<t\}\subset W_\mu(t)\subset\{q\le t\}\). We will use the strict sublevel on the positive side, so attainment issues for singular laws are irrelevant.

Write \(p_n(x)=\mathbb P(x\notin P_n)\). Hayakawa–Lyons–Oberhauser give \(p_m(x)\le 1/2\) for \(q(x)>0,\ m=\lceil 3d/q(x)\rceil\). Independent blocks of \(m\) samples yield
\[
 p_n(x)\le 2\exp(-\kappa_d n q(x)),\qquad \kappa_d=\log 2/(3d+1).
 \tag{1}
\]
For later use the same theorem and random subsampling give
\[
 1-p_n(x)\ge a_d\min\{1,(nq(x))^{d+1}\},\qquad n\ge2(d+1),\quad q(x)>0.
 \tag{2}
\]
Indeed if \(n\ge m\) the bound \(1/2\) suffices. Otherwise, when the \(m\)-sample hull contains \(x\), choose at most \(d+1\) of its points witnessing this by Carathéodory. A uniformly chosen \(n\)-subset retains this witness with probability at least \(\binom n{d+1}/\binom m{d+1}\ge(n/(2m))^{d+1}\). That subset has the \(n\)-sample law; use \(m\le(3d+1)/q(x)\).

Suppose now that \(\mu\) is non-atomic and \(\mu(q=0)=0\). There is an atomless one-dimensional projection: for independent \(X,Y\sim\mu\) they are distinct almost surely, and for each distinct pair the directions \(u\) with \(u\cdot(X-Y)=0\) have spherical measure zero. Fubini gives a direction with \(\mathbb P(u\cdot X=u\cdot Y)=0\). In \(d=1\) this is immediate. Its continuous distribution function gives halfspaces with every \(\mu\)-mass \(0<t<1\), so \(\mu(q\le t)\ge t\). Put
\[
 A_j=\{2^{-j-1}<q\le2^{-j}\},\qquad b_j=\mu(A_j)\quad (j\ge0).
\]
There are arbitrarily large records \(k\) with \(b_k>0\) and \(2^{2j}b_j\le2^{2k}b_k\) for \(j\le k\). Otherwise the sequence \(2^{2j}b_j\) is bounded, giving \(\mu(q\le2^{-k})=\sum_{j\ge k}b_j=O(2^{-2k})\), a contradiction.

Fix \(D=2(3d+1)\) and \(B>D\). Choose \(J\ge1\) so large that
\[
 2\sum_{\ell=J+1}^{\infty}2^{2\ell}
              e^{-\kappa_d D\,2^{\ell-1}}<\tfrac12 ,
\]
and take \(c=2B2^J\). Consider any integer \(n\in[D2^k,B2^k]\) for a record \(k>J\). The region \(q<c/n\) includes all \(A_j\) with \(j\ge k-J\), in particular \(A_k\), on which \(p_n\le1/2\) by the choice of \(D\). Outside \(q<c/n\), possible depth annuli have \(j\le k-J-1\). With \(\ell=k-j\), (1) and the record inequality bound their total contribution \(\int_{\{q\ge c/n\}}p_n\,d\mu\) by
\[
 2b_k\sum_{\ell\ge J+1}2^{2\ell}e^{-\kappa_d D\,2^{\ell-1}}<b_k/2.
\]
Inside \(q<c/n\), the gain \(\int(1-p_n)\,d\mu\) is at least \(b_k/2\). Hence
\(\mathbb E M_n=\int p_n\,d\mu\le\mu(q<c/n)\le w_\mu(c/n)\) on the whole block. At its upper end the proportion of good sample sizes is at least \(1-D/B-o(1)\). Choose \(B\) with \(D/B<\varepsilon\).

For absolute continuity, the convex hull of the closed support, closed if necessary, is full-dimensional, and its boundary is Lebesgue-null. At an interior \(x\), every halfspace through \(x\) has positive mass on its open side, because the support cannot be contained in the opposite closed halfspace. These masses depend continuously on the unit normal since hyperplanes have zero mass. By compactness, \(q(x)>0\). This verifies the assumptions.

## 2. A smooth law with bad blocks taking essentially the whole initial segment

Fix \(d\ge2\), put \(p=d+2\), and set
\[
 r_j=1-\frac1{j+2},\qquad
 \ell_j=\frac{e^{-j^{p-1/2}}}{100(j+2)^3},\qquad
 s_j=r_j+\ell_j,\qquad
 m_j=\frac{e^{-j^p}}{2\sum_{k\ge1}e^{-k^p}}\quad (j\ge1).
\]
On each annulus \(r_j<|x|<s_j\) place a smooth, rotationally invariant bump of mass \(m_j\). Precisely, its radius density is \(m_j\ell_j^{-1}\eta((r-r_j)/\ell_j)\), where \(\eta\ge0\) is a fixed \(C^\infty_c(0,1)\) function of integral one; divide by \(|S^{d-1}|r^{d-1}\) for the Euclidean density. Add mass \(1/2\) from a positive radial background proportional inside the unit ball to \(\exp(-(1-|x|^2)^{-(p+1)})\), extended by zero. Every fixed-order Cartesian derivative of the \(j\)-th density is bounded by \(C_{d,a}m_j\ell_j^{-a-1}\), since \(r_j\ge2/3\). These bounds are summable for every order \(a\); thus the whole density is \(C^\infty\) on \(\mathbb R^d\) and the background ensures its positivity everywhere in the open ball. The background mass at radii at least \(r_j\) is \(O_d(e^{-c_d j^{p+1}})\), negligible compared with \(m_{j+1}\), and \(\sum_{k>j}m_k=(1+o(1))m_{j+1}\).

By rotation invariance \(q(x)=\mu(Y_1\ge |x|)\), and this is a decreasing function of \(|x|\). Indeed a halfspace containing \(x\) in unit normal \(u\) must have threshold at most \(u\cdot x\le |x|\), and the radial normal attains the largest threshold. Spherical cap mass at threshold \(1-\delta\) is comparable, with dimensional constants, to \(\delta^{(d-1)/2}\) for \(0<\delta<1/2\), by integrating the sphere in polar angle. For any radius \(r\le s_j\), the \((j+1)\)-st annulus contributes at least \(\gamma_d j^{-(d-1)}m_{j+1}\), since \(r_{j+1}-s_j\gtrsim j^{-2}\). For \(r_j\le r\le s_j\), the \(j\)-th annulus contributes at most \(C_d m_j\ell_j^{(d-1)/2}=o(m_{j+1})\), because \(j^{p-1/2}\gg (j+1)^p-j^p\). Earlier annuli contribute zero. Together with the background and tail bounds this proves, for all large \(j\),
\[
 q(x)\ge\gamma_d j^{-(d-1)}m_{j+1}\quad (|x|\le s_j),\qquad
 q(x)\le3m_{j+1}\quad (r_j\le |x|\le s_j).
 \tag{3}
\]
These masses do not depend on how sphere boundaries are counted, since the law is absolutely continuous.

For any \(c>0\), consider all integers \(n\) in the interval
\[
 L_j=\frac{2c\,j^{d-1}}{\gamma_d m_{j+1}}
       \ \le n\le\
 U_j=\frac{\log(m_j/m_{j+1})}{12m_{j+1}} .
 \tag{4}
\]
By the lower depth bound in (3), the wet part is outside radius \(s_j\), of mass at most \(2m_{j+1}\) for large \(j\). On the \(j\)-th annulus, missing the radial halfspace guarantees missing \(x\), so \(p_n(x)\ge(1-q(x))^n\ge e^{-6nm_{j+1}}\) for large \(j\). The annulus contributes
\[
 \mathbb E M_n\ge m_j e^{-6nm_{j+1}}\ge\sqrt{m_jm_{j+1}}.
\]
Consequently the ratio to \(w_\mu(c/n)\) diverges uniformly on (4), for this same law and any fixed \(c>0\). Since \(\log(m_j/m_{j+1})=(j+1)^p-j^p\asymp j^{p-1}\), \(L_j/U_j\to0\). Taking the initial segment up to \(\lfloor U_j\rfloor\) proves the lower-density assertion for every fixed \(c,C>0\).

## 3. The same smooth law has upper natural density one for the exact comparison

Consider now the integers \(n\in[1/(j m_{j+1}),\,1/m_{j+1}]\). The wet region at threshold \(4/n\) contains \(\{|x|\ge r_j\}\), by the upper bound in (3) and monotonicity of the radial depth. On the \(j\)-th annulus, (2) and the lower bound in (3) give a gain \(\int_{W_\mu(4/n)}(1-p_n)\,d\mu\) at least
\[
    c_d m_j j^{-d(d+1)} .
\]
On radii \(\le s_{j-1}\), (1) and (3) at level \(j-1\) bound the missing probability by \(2\exp(-c_d j^{-d}m_j/m_{j+1})\). Between \(s_{j-1}\) and \(r_j\) there are no annulus bumps, and the background contributes \(O_d(e^{-c_d j^{p+1}})\). These two terms bound all contributions to \(\int_{K\setminus W_\mu(4/n)}p_n\,d\mu\), where \(K\) is the supporting ball; both are \(o(m_j j^{-d(d+1)})\). Comparing gain and loss proves \(\mathbb E M_n\le w_\mu(4/n)\) throughout this block for large \(j\). Its initial-segment proportion tends to one at its upper endpoint, as claimed.

## 4. The zero-depth convention and the earlier two-circle example

For any law, \(p_n(x)=1\) when \(q(x)=0\), by taking arbitrarily small-mass halfspaces containing \(x\). On \(q>0\), (1) gives convergence to zero, so \(\mathbb E M_n\to\mu(q=0)\). For positive zero-depth mass, \(w_\mu(c/n)\ge\mu(q=0)\) for every \(c>0\), which gives the eventual bound with any \(C>1\). If the zero-depth mass is zero and \(\mu\) is non-atomic, §1 applies. This proves the claimed broader multiplicative statement.

For clarity, the exact no-prefactor inequality need not recur at all for a non-atomic law with positive zero-depth mass. This is already a consequence of the original paper's §2.1 two-circle example, not a new construction. Give the outer circle positive mass \(a<1\), the inner circle the remainder. For every sufficiently small \(t>0\), \(w_\mu(t)=a\) (the inner circle has a strictly positive radial depth). The whole outer-circle mass is always missed by a finite sample hull, except for finitely many points of zero measure, by strict convexity of the outer disk. There is also positive probability that all samples lie in one outer-circle arc strictly beyond the inner disk, so the expected missing measure is strictly greater than \(a\) at every finite \(n\). Hence for every \(c>0\) the exact bound holds at only finitely many \(n\) in this example. The claims for a smooth positive density and the contrasting upper/lower natural densities do not rely on this zero-depth atom.
