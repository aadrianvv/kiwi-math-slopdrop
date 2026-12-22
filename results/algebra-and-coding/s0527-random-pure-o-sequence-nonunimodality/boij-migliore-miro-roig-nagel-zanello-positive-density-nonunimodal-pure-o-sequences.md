# Positive density of nonunimodal pure \(O\)-sequences at fixed type

Research manuscript, 19 December 2026 UTC. Independently checked; no external peer review.

**Theorem.** Fix \(r\ge3\) and \(t\ge13\). Choose uniformly a \(t\)-element subset of the degree-\(d\) monomials in \(r\) variables, and let \(P_{r,t}(d)\) be the probability that its divisor order ideal has a nonunimodal Hilbert function. Then
\[
  0<\liminf_{d\to\infty}P_{r,t}(d)
    \ \le\ \limsup_{d\to\infty}P_{r,t}(d)<1.                       \tag{1}
\]
The number of *distinct* nonunimodal pure Hilbert vectors of codimension \(r\), type \(t\) and socle degree \(d\) is \(\Theta_{r,t}(d^{(r-1)t})\). The same order holds for distinct unimodal vectors. Restricting the probability experiment to order ideals of exact codimension \(r\) does not change (1).

This answers the vanishing question in [Boij–Migliore–Miró-Roig–Nagel–Zanello, *On the shape of a pure \(O\)-sequence*, Question 9.1(e)](https://arxiv.org/pdf/1003.3825#page=74) negatively, and gives the sharp order in Question 9.1(d) throughout this fixed-type regime. In two variables the proportion is always zero by classical binary unimodality. Their Example 3.10 previously gave isolated nonunimodal families of type fourteen in three variables; [Boij–Zanello, Example 5.1](https://arxiv.org/pdf/math/0512198#page=8) used a bounded-coordinate strip at larger type. The open positive-measure family below is a macroscopic version of that strip idea and applies already at type thirteen. The [earlier fixed-parameter census](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/algebra/boij-migliore-miro-roig-nagel-zanello-pure-o-sequence-fixed-rank-census.md) recovers bounded fibers in one special chamber; §3 extends this mechanism to every generic chamber, as needed for the nonunimodal count. No exact limiting proportion or smallest type is claimed.

## 1. An open family with a macroscopic valley

Let \(\Delta_{r-1}=\{\alpha\in\mathbb R_{\ge0}^r:\sum_j\alpha_j=1\}\). For a label tuple \(\boldsymbol\alpha=(\alpha_1,\ldots,\alpha_t)\) in this simplex let \(V_{\boldsymbol\alpha}(s)\) be the slice volume at total coordinate sum \(s\) of the union of boxes \(\bigcup_i[0,\alpha_i]\). Use coordinate volume on the slice: remove the last coordinate, with the remaining coordinates having ordinary Lebesgue measure. The slice is contained in \([0,1]^{r-1}\), and its boundary is contained in finitely many hyperplanes of fixed directions with offsets continuous in \(s,\boldsymbol\alpha\). Bounding the volume of their thin slabs proves joint continuity, uniformly for the compact parameter set.

First use three coordinates \(x,y,z\). Put \(a=240/1000\), \(b=110/1000\), and \(k_-=239/1000\), \(k_+=241/1000\). The twelve stripe caps are
\[
 \left(\frac{i(1-k_-)}6,\ 1-b-\frac{i(1-k_-)}6,\ b\right),
 \quad
 \left(\frac{i(1-k_--b)}6,\ 1-a-\frac{i(1-k_--b)}6,\ a\right),
 \qquad 1\le i\le6.
\]
All are distinct interior points of the simplex. At rank \(s=1-k\), for \(k_-\le k\le k_+\), their union fills exactly the slice stripe \(0\le z\le a\). Indeed, a cap in the layer \(z=c\) with first coordinate \(x_i\) covers that slice row at \(z\le c\) for \(x\) in the interval \([x_i-(k+z-c),x_i]\). For \(0\le z\le b\), the first layer has interval width at least \(k_--b=.129\), greater than its spacing \(.761/6\), and reaches to \(x=.761\ge1-k-z\). For \(b\le z\le a\), the second layer has width at least \(k_-+b-a=.109\), greater than its spacing \(.651/6\), and reaches to \(x=.651\ge1-k-z\). In each layer the first interval thus reaches zero and consecutive intervals overlap. No stripe cap allows \(z>a\).

Add the thirteenth cap \((1/4,1/4,1/2)\). On the same rank interval it is disjoint from the stripe because its \(z\)-coordinate after taking deficits is at least \(1/2-k_+>a\). Since \(k_+<1/4\), the deficit coordinates in its slice are precisely a full nonnegative simplex of sum \(k\), of coordinate area \(k^2/2\). The stripe coordinate area is \(\int_0^a(1-k-z)\,dz\). Their sum
\[
                    V(1-k)=a(1-k)-a^2/2+k^2/2
\]
is strictly smaller at \(k=a\) than at both \(k_-\) and \(k_+\). For \(t>13\), add distinct interior caps with \(z<a\), none matching the original caps. They do not change the slice on this rank interval.

For \(r>3\), choose \(\epsilon>0\) small and append \(r-3\) common caps \(\epsilon\), multiplying the original three caps by \(\lambda=1-(r-3)\epsilon>0\). The union is the product of the scaled three-dimensional union with \([0,\epsilon]^{r-3}\). By Fubini, the new slice at \(s=\lambda s_0\) has volume
\[
 \lambda^2\int_{[0,\epsilon]^{r-3}}
 V_{\rm old}\bigl(s_0-\lambda^{-1}\textstyle\sum_j y_j\bigr)\,dy .
\]
After dividing by \(\lambda^2\epsilon^{r-3}\), this converges to \(V_{\rm old}(s_0)\) at each of the three ranks as \(\epsilon\downarrow0\). One may remove a coordinate among the original three in this computation: changing the removed coordinate has determinant of absolute value one. Fix small \(\epsilon\) preserving the strict valley. In every \(r\), continuity gives disjoint open neighbourhoods of the \(t\) caps, inside the simplex interior, on whose product those three fixed ranks give a uniformly strict valley.

For a concrete integer example in three variables, take \(d=192\). The stripe caps are \((25i-1,172-25i,21)\) and \((21i-1,146-21i,47)\), \(1\le i\le6\), and the extra cap is \((48,48,96)\). At degrees \(144,145,147\), deficit \(k=192-j\) is at least \(45\). The two layers cover the stripe \(z\le47\) by integer intervals that reach or touch consecutively: at \(z=0\) the first layer has width \(24\) and spacing \(25\), and at \(z=22\) the second has width \(20\) and spacing \(21\). Their maxima reach the required right endpoints, and the extra box is disjoint. The exact counts
\[
               48(j+1)-\binom{48}{2}+\binom{192-j+2}{2}
\]
give \((7057,7056,7057)\) at those degrees.

## 2. Transfer to lattice points and counts of subsets

For integer cap rows \(A_i\ge0\), \(\sum_j A_{ij}=d\), take \(\alpha_i=A_i/d\). The rank-\(j\) divisor count is exactly the number of grid points of mesh \(1/d\) in the slice at \(j/d\). Coordinate cubes of side \(1/d\) that miss all the bounding hyperplanes give the same grid and integral count. The other cubes lie in the \(O(1/d)\)-thick slabs of the \(O_{r,t}(1)\) hyperplanes, within a bounded cube. Thus the rank count is \(d^{r-1}V_{\boldsymbol\alpha}(j/d)+O_{r,t}(d^{r-2})\), uniformly in all the caps. Rounding each of the three specified ranks down to an integer changes normalized volumes by \(O_{r,t}(1/d)\) by the same slab bound.

Each of the disjoint open cap neighbourhoods in §1 contains \(\Omega_{r,t}(d^{r-1})\) admissible integer rows for all large \(d\), by restricting its first \(r-1\) coordinates to a small open box. Any tuple with one row in each neighbourhood therefore produces a nonunimodal vector, and specifies a different *unlabeled subset* unless all its selected rows agree. The number of all \(t\)-subsets is \(\binom{\binom{d+r-1}{r-1}}{t}=\Theta_{r,t}(d^{(r-1)t})\). This proves the positive lower bound in (1).

Conversely, an open positive-volume event is that all \(A_{i1}>d/2\). For a fixed monomial \(M\) in the other variables which divides some generator after dropping variable one, its possible ranks in the union form the interval \([|M|,|M|+\max_{i:M\mid x^{A_i}/x_1^{A_{i1}}}A_{i1}]\). Its left endpoint is at most \(\lfloor d/2\rfloor\), and its right endpoint exceeds that midpoint. The sum of the interval indicators is unimodal, since every interval contains that same rank. This open event gives \(\limsup P_{r,t}(d)<1\). Tuples with a zero coordinate number \(O_{r,t}(d^{(r-1)t-1})\) and can be discarded when conditioning on exact codimension.

## 3. Generic bounded fibers and distinct Hilbert vectors

Put \(u_{ij}=A_{ij}+1\), \(E=d+r\), and write \(H(z)\) for the Hilbert polynomial of a labeled tuple. By inclusion-exclusion its sparse numerator is
\[
 (1-z)^r H(z)=
 \sum_{\varnothing\ne S\subseteq[t]}(-1)^{|S|+1}
 \prod_{j=1}^r\bigl(1-z^{\min_{i\in S}u_{ij}}\bigr).             \tag{2}
\]
It has at most \(M=(2^t-1)2^r\) terms before collection. Remove coordinate ties and all accidental equalities of distinct symbolic exponent expressions that do not agree identically on the common row-sum affine space. These are finitely many proper linear conditions, removing at most \(O_{r,t}(d^{(r-1)t-1})\) tuples. Every exponent expression uses at most one entry per coordinate, and coordinate ties have been excluded.

For each row \(i\) and coordinate \(j\), let \(w_{ij}\) be the largest \(u_{\ell j}\) among rows \(\ell\ne i\) whose entries in every other coordinate exceed those of row \(i\); set \(w_{ij}=0\) if there is no such row. The common row sum gives \(w_{ij}<u_{ij}\). We claim the exponent \(E-u_{ij}+w_{ij}\) survives in (2). The reference expression retains the \(r-1\) symbols of row \(i\) outside \(j\) and, when \(w_{ij}>0\), adds the symbol at coordinate \(j\) of the maximizing row \(\ell\). This expression has no identically equal *different symbol set*: any coefficient difference would need to be constant on each row due to the common row sums. On its mixed rows (one or more present and one or more absent coordinates) that difference must be zero, and adding a whole fresh row would reuse an already occupied column. All accidental numerical equalities have been discarded. To realize the reference symbols when \(w_{ij}=0\), the intersection must be \(\{i\}\), since no other row exceeds \(i\) in all retained coordinates. When \(w_{ij}>0\), it must be \(\{i,\ell\}\): any extra row would exceed \(i\) in the other coordinates and have its \(j\)-th entry larger than \(w_{ij}\), contradicting maximality. Thus the occurrence is unique and has coefficient \(+1\) or \(-1\).

Consequently every gap \(g_{ij}=u_{ij}-w_{ij}\) belongs to the at most \(M\) integers \(E-v\), where \(v\) ranges over the support of the sparse numerator. Within a column, each \(u_{ij}\) is its gap plus its predecessor \(w_{ij}\), which is zero or an entry of strictly smaller value in that column. Once all the gaps and predecessor labels are specified, the entries are forced by recursion. There are at most \(M^{rt}(t+1)^{rt}\) such choices, uniformly in \(d\). This proves bounded labeled fibers in every generic chamber, without requiring the previously used opposite-order chamber. The nonunimodal and unimodal open sets both retain \(\Omega_{r,t}(d^{(r-1)t})\) tuples after the lower-order exceptional losses. Bounded fibers prove the asserted lower bounds for distinct vectors, and the total tuple count gives the matching upper bounds.
