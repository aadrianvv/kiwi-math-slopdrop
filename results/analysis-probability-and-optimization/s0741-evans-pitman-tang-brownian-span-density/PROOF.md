# The first missing Brownian span has an absolutely continuous law

**Original problem.** [Evans–Pitman–Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. 53 (2017), preprint p. 11, Open Problem 3.6(2)](https://arxiv.org/pdf/1506.02021#page=11) asks whether the span volume \(S_1\), the first missing span \(T_1\), and the longest complete excursion duration \(R\) have absolutely continuous laws, and for the corresponding derivatives. Here we prove absolute continuity for \(T_1\) and give an exact nonnegative change-of-variables formula for its density. It is a Brownian expectation, not an elementary closed form. The earlier slope-tilt argument for mere diffuseness of \(T_1\) and the separately solved \(R\)-clause are not used. We make no claim for \(S_1\). A targeted title, problem-number and first-missing-span search found no earlier absolute-continuity theorem for \(T_1\).

**Theorem.** For standard real Brownian motion \(B\) on \([0,1]\), the law of
\[
 T_1=\inf\{\ell>0:\text{there are no }a,b\in[0,1]\text{ with }b-a=\ell,\ B_a=B_b\}
\]
is absolutely continuous on \((0,1)\), with no mass at either endpoint. Its density is given by (5) below.

## 1. A deterministic plateau lemma

For a continuous \(f\) on \([0,3]\) and \(0\le s<t\le3\), put \(L=t-s\) and write \(r(s,t)\) for the first missing span of \(f|_{[s,t]}\). Thus a lag \(\ell\in[0,L]\) is present precisely when the continuous increment function
\[
 I_{s,t}(\ell,v)=f(v+\ell)-f(v),\qquad s\le v\le t-\ell,
\]
takes the value zero. The span set is compact (as a projection of a compact set of pairs), and it increases when the observation interval is enlarged. In particular \(r(s,t)\) is nondecreasing under interval enlargement and \(0\le r(s,t)\le L\). It is jointly Borel in \((f,s,t)\): take the infimum over positive rational missing lags, including all lags larger than \(L\). For \(\ell\le L\), extrema in the missing-lag test are Borel by parameterizing \(v=s+q(L-\ell)\) for \(q\in[0,1]\).

Suppose \(0<r=r(s,t)<L\). If \(f(t)\ne f(t-r)\) and \(t<3\), then
\[
 r(s,t+\delta)=r\quad\text{for every sufficiently small }\delta\ge0. \tag{1}
\]
Indeed \(r\) itself is present, and choose missing lags \(\ell_j\downarrow r\) within \((r,L)\). For each \(j\), every old increment of length \(\ell_j\) has the same strict sign. For all large \(j\) that sign is \(\operatorname{sign}(f(t)-f(t-r))\), by evaluating the last old increment with \(v=t-\ell_j\). Any new start \(v\in(t-\ell_j,t+\delta-\ell_j]\) gives an endpoint pair \((v,v+\ell_j)\) arbitrarily close to \((t-r,t)\) uniformly for large \(j\) and sufficiently small \(\delta\). All such new increments have the same strict sign, by continuity and the nonzero limiting increment. Hence those \(\ell_j\) remain missing, proving the upper bound \(r(s,t+\delta)\le r\); the reverse follows from inclusion. Reflecting the argument gives
\[
 r(s-\delta,t)=r\quad\text{for every sufficiently small }\delta\ge0
 \quad\text{if }f(s+r)\ne f(s)\text{ and }s>0. \tag{2}
\]

## 2. Two endpoint pairs do not return at the same lag

For Brownian motion \(B\) on \([0,3]\) and any fixed deterministic \(s<t\), almost surely there is no \(\ell\in(0,L)\) such that
\[
 B_{s+\ell}=B_s
 \quad\text{and}\quad
 B_{t-\ell}=B_t. \tag{3}
\]
At \(\ell=L/2\) this would imply \(B_s=B_t\), a null event. Cover \((0,L)\setminus\{L/2\}\) by countably many compact nondegenerate lag intervals \(J\) with slightly larger open intervals \(J'\) such that \(s+J'\) and \(t-J'\) are disjoint and contained in \((s,t)\). Condition on the Brownian path outside these two open time intervals. The two inside paths are independent Brownian bridges between their now fixed endpoints; reverse the second time coordinate. On \(J\) their pair has a law absolutely continuous with respect to planar Brownian motion with an absolutely continuous initial distribution: each bridge on a compact subinterval strictly before its terminal time is a Gaussian start with the usual finite transition-density tilt of ordinary Brownian motion. The exterior values \(B_s,B_t\) are fixed by the conditioning. A prescribed planar point is polar on every such interval, proving (3).

For fixed \(s<t\), also \(0<r(s,t)<L\) almost surely. The upper inequality follows from \(B_s\ne B_t\), since all sufficiently long increments on the window then have the same strict sign. For positivity, Brownian motion attains a value higher than both endpoints on \([s,t]\), almost surely, by oscillation near the deterministic endpoints in forward and reverse time. Choose a height strictly between their maximum and the larger value. The component of the strict superlevel set containing the larger-value point is an interval \((u,v)\subset(s,t)\), with equal endpoint values. Every lag in \((0,v-u)\) has a positive increment starting at \(u\) and a negative increment ending at \(v\), so it is a span. Brownian measurability and Fubini now show that for almost every Brownian path and almost every pair in the rectangle
\[
 \mathcal W=(0,1)\times(2,3),
\]
the first missing span is strictly between zero and \(t-s\), and at least one of its two endpoint increments in (1)–(2) is nonzero.

## 3. Randomizing endpoints gives the density

Define the disjoint Borel subsets of \(\mathcal W\), for each path, by
\[
 \begin{split}
 E_R&=\{0<r(s,t)<t-s,\ B_t\ne B_{t-r(s,t)}\},\\
 E_L&=\{0<r(s,t)<t-s,\ B_t=B_{t-r(s,t)},\ B_{s+r(s,t)}\ne B_s\}.
 \end{split}
\]
They together cover almost every pair for almost every path. Enumerate the rationals of \((2,3)\) as \((q_j)\), and of \((0,1)\) as \((p_i)\), without repetitions. At each fixed \(s\) let \(\mathcal R_s\) be the list of distinct positive values among \(r(s,q_j)\), keeping only the first occurrence of each value; at fixed \(t\) let \(\mathcal L_t\) be the analogous list from \(r(p_i,t)\). These lists and summations over them are measurably realized by the chosen countable enumerations.

For \((s,t)\in E_R\), the right plateau (1) includes a rational \(q_j\) in \((2,3)\), so \(r(s,t)\in\mathcal R_s\). For \((s,t)\in E_L\), the left plateau (2) similarly gives \(r(s,t)\in\mathcal L_t\). With \((B,S,U)\) where \(S,U\) are independent uniform variables on \((0,1),(2,3)\) independent of \(B\), stationary increments and Brownian scaling give
\[
 \frac{r(S,U)}{U-S}\ \stackrel{\rm law}{=}\ T_1. \tag{4}
\]
On each fixed positive plateau value \(r\), its normalized version \(r/(t-s)\) is strictly monotone and smooth in the varying endpoint, with inverse \(t=s+r/y\) or \(s=t-r/y\). Consequently the following is a Lebesgue density on \(0<y<1\):
\[
 \begin{split}
 f_{T_1}(y)=\frac1{y^2}\,\mathbb E\Bigg[
 &\int_0^1\sum_{r\in\mathcal R_s}r\,
 \mathbf1_{\{(s,s+r/y)\in E_R,\ r(s,s+r/y)=r\}}\,ds\\
 +{}&\int_2^3\sum_{r\in\mathcal L_t}r\,
 \mathbf1_{\{(t-r/y,t)\in E_L,\ r(t-r/y,t)=r\}}\,dt
 \Bigg]. \tag{5}
 \end{split}
\]
An indicator is zero unless its displayed pair lies in \(\mathcal W\), so nothing is evaluated outside the path domain. To verify (5), start from the expectation of any nonnegative Borel test of (4), split the rectangle integral into \(E_R,E_L\), and in each corresponding section partition by its countable distinct plateau values. For each \(r\), ordinary one-variable substitution on the Borel level subset gives the Jacobian \(r/y^2\); Tonelli sums the nonnegative expressions. The rectangle has area one and the ignored set has zero product measure, so the displayed function integrates to one and is finite almost everywhere. This proves absolute continuity, answers the yes/no part of the original \(T_1\) clause, and specifies its Radon–Nikodym derivative by an exact normalized formula.
