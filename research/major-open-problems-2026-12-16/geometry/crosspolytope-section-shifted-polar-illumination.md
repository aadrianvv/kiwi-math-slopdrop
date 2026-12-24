# Sharp illumination of translated polars of zonotopes

Research manuscript, 17 December 2026. Independently proof-checked here; literature screening is preliminary. A separate extension of the centered crosspolytope-section theorem, not a resolution of Bezdek's Separation Conjecture for all zonotopes in all dimensions.

**Theorem.** Fix an integer \(k\ge0\), put \(r=k+1\), and let \(0\le\delta<1\). Write
\[
 z=\frac{(1+\delta)r}{2}=s+\varepsilon,\qquad s=\lfloor z\rfloor,\quad 0\le\varepsilon<1.
\]
Among spanning centered zonotopes \(Z\) in dimension \(d=m-k\) with at most \(m\) segment generators, and points \(o\in\delta Z\), the supremal illumination number of \((Z-o)^\circ\) has order
\[
                   \Theta_k\bigl(m^s(1+m\varepsilon)\bigr).           \tag{1}
\]
The two constants depend **only on \(k\)**, uniformly over \(\delta\), and the identical estimate holds for fractional illumination. The lower examples have \(o\in\delta\partial Z\) whenever \(\delta>0\). In particular for fixed \(\delta\) the exponent is \(\lceil (1+\delta)r/2\rceil\), including equality at the integer thresholds. For even \(r\), any fixed sufficiently small \(\delta>0\) increases it by one over the centered case; (1) resolves the crossover at displacement of order \(1/m\). For unrestricted interior points the sharp exponent is \(r\).

By the polar face-separation equivalence, the same count is the worst-case number of hyperplanes needed to strictly separate every proper face of \(Z\) from \(o\), each face using some hyperplane in the family; the fractional statement uses weighted halfspaces.

## 1. Gauge, support, and exact-half masks

Up to an invertible linear identification, \(Z=P_V[-1,1]^m\) for the orthogonal projection onto a codimension-\(k\) subspace \(V=\ker A\subset\mathbb R^m\): write the spanning generator map \(L:\mathbb R^m\to\mathbb R^d\), take \(V=(\ker L)^\perp\), and factor \(L\) through \(P_V\). Zero generator padding is allowed. As \(o\in\delta Z\), there is an \(a\in[-\delta,\delta]^m\) with \(P_Va=o\). The translated polar in \(V\) is the gauge ball \(K_a=\{x\in V:F(x)\le1\}\) for
\[
 F(x)=\sum_i |x_i|-a\cdot x.
\]
Since \(F(x)\ge(1-\delta)\|x\|_1\), this is a compact full-dimensional polytope in \(V\). For \(x\) on its boundary let \(W_x(v)=\sum_{x_iv_i>0}|v_i|\). The exact lighting score of the inward direction \(-v\) is
\[
 \mathcal L_x(v)=2W_x(v)-F(-v)
   =\sum_{i\in\operatorname{supp}x}\operatorname{sgn}(x_i)v_i
     -\sum_{i\notin\operatorname{supp}x}|v_i|-a\cdot v.                \tag{2}
\]
Indeed \(F(x-tv)\) is affine at sufficiently small \(t\ge0\), with derivative \(-\mathcal L_x(v)\). Thus \(-v\) illuminates \(x\) exactly when \(\mathcal L_x(v)>0\), and \(\mathcal L_x\) is superadditive in \(v\). The score depends only on signed support, so \(x\) may thereafter be positively rescaled to \(\|x\|_1=1\). It suffices to light vertices: for any convex combination giving positive weight to a lit vertex, a sufficiently small move along that same direction stays a convex combination with one interior point.

Each vertex \(x\) is supported on at most \(r\) indices. If the nullspace of \(A\) restricted to its support had dimension at least two, there would be a nonzero vector in that nullspace annihilating the functional \(\operatorname{sgn}(x)-a\); a small positive and negative perturbation would keep the support signs and gauge, contradicting extremality.

For a signed mask \(S,\sigma\), let \(f_S(v)=\sum_{i\in S}\sigma_i v_i\) and consider all vertices \(x\) with \(S\subset\operatorname{supp}(x)\), \(\sigma_i=\operatorname{sgn}x_i\) on \(S\), and \(2f_S(x)\ge F(-x)\). A single direction illuminates every such vertex. Indeed maximize \(f_S(v)\) over the compact convex ball \(F(-v)\le1\). Each \(x/F(-x)\) is feasible and yields \(f_S\ge1/2\). If the maximum is strict, a maximizing \(v\) satisfies \(W_x(v)\ge f_S(v)>1/2\). At equality all maximizers have \(F(-v)=1\) by scaling, and any two cannot have opposite nonzero signs in any coordinate: their midpoint would strictly reduce the \(\ell_1\) part of \(F(-v)\), while the linear part remains affine, again allowing scaling. Take the average of \(x/F(-x)\) over the qualifying vertices. This average agrees nontrivially with each qualifying vertex at every coordinate of its own support. Each qualifying vertex at equality has a support coordinate outside \(S\), since \(2\|x\|_1>F(-x)\). The average therefore gives \(W_x(v)>f_S(v)=1/2\) for all qualifying vertices.

## 2. Uniform upper bound: pack the almost-half masks

If \(\varepsilon>1/4\), use all masks of cardinality \(1,\ldots,s+1\). The largest \(s+1\) entries of any support of size at most \(r\), or the whole support if smaller, have weight at least \(z/r\ge F(-x)/2\) on the \(\ell_1\)-normalized vertex \(x\). The preceding lemma gives \(O_k(m^{s+1})=O_k(m^s(1+m\varepsilon))\).

Suppose now \(0\le\varepsilon\le1/4\). For each normalized vertex choose its \(s\) largest-magnitude coordinates as its primary signed mask \(S\), or the entire support if smaller. For each primary mask use the exact-half lemma for all vertices choosing it with \(2f_S(x)\ge F(-x)\). The remaining vertices necessarily have support larger than \(s\) and primary mask of size exactly \(s\). For every normalized vertex \(w\) choosing such a primary mask,
\[
 f_S(w)\ge s/r,\qquad 2f_S(w)-F(-w)\ge-2\varepsilon/r.                \tag{3}
\]
Consequently no remaining vertices exist at \(\varepsilon=0\). For \(\varepsilon>0\), each remaining \(w\) has \(f_S(w)<F(-w)/2\le(s+\varepsilon)/r\), so there is a coordinate \(j\) outside \(S\) with
\[
 |w_j|\ \ge\ \frac{1-f_S(w)}{r-s}\ >\ \frac{1-\varepsilon}{r}\ \ge\ \frac1{2r}.
\]
Assign \(w\) to one such extra signed coordinate. For fixed \(S\) and each extra signed coordinate with an assigned vertex, retain one representative \(w\), still \(\ell_1\)-normalized. If a target \(x\) is assigned to this extra signed coordinate, its representative has \(\mathcal L_x(w)\ge -2\varepsilon/r+2|w_j|\ge1/(2r)\). Every other representative with the same primary mask satisfies \(\mathcal L_x(w)\ge-2\varepsilon/r\) by (3), irrespective of its other signs.

Partition the at most \(2m\) representatives of a primary mask into blocks of size at most \(\ell=\max(1,\lfloor(8\varepsilon)^{-1}\rfloor)\). Take a light given by the negative sum of the representatives in each block. By superadditivity (2), its score on every target assigned to that block is at least \(1/(2r)-2(\ell-1)\varepsilon/r\ge1/(4r)>0\). In particular the sum is nonzero. There are \(O(1+m\varepsilon)\) such lights per primary mask, and \(O_k(m^s)\) primary masks. This proves the claimed integer upper bound, hence the fractional upper bound.

## 3. Uniform fractional lower bound

Partition the \(m\) indices into \(r\) nonempty classes \(G_j\) with sizes differing by at most one. Set \(V\) to equality of the \(r\) signed class sums, which imposes \(r-1=k\) independent equations, and take \(a_i=\delta\) for every \(i\). Then \(o=\delta P_V{\bf1}\), with \(P_V{\bf1}\) on \(\partial Z\): all positive rays supported at one selected coordinate from each group satisfy \(\langle P_V{\bf1},x\rangle=\sum_i x_i=h_Z(x)\). Normalize each of these \(\prod_j |G_j|\) rays to \(F(x)=1\). They are vertices: on their supports the nullspace is one-dimensional, and equality of the gauge at a midpoint forbids any opposite nonzero coordinate signs in the two endpoints, hence forbids support outside that ray's support.

Write the common signed group sum of \(v\) as \(t\), let \(P_j=\sum_{i\in G_j}(v_i)_+\), and let \(i_j\) select the ray coordinate in group \(j\). The exact lighting condition becomes
\[
 \sum_{j=1}^r\bigl(P_j-(v_{i_j})_+\bigr)<\frac{r(1-\delta)t}{2},
\]
because \(\|v\|_1=2\sum_j P_j-rt\) and \(a\cdot v=\delta rt\). This forces \(t>0\), hence \(P_j\ge t\). Put \(p_{j,i}=(v_i)_+/P_j\), a probability vector in each group. Dividing each deficit by \(P_j\ge t\) shows that every lit tuple satisfies
\[
                         \sum_j p_{j,i_j}>z=s+\varepsilon.              \tag{4}
\]

Set \(N=\lceil m/r\rceil\); each group has size at most \(N\), and the number of positive vertices is at least \((N/2)^r\). In (4) at least \(s\) selected entries exceed \(c=1/[2(r-s+1)]\), since otherwise their total is at most \((s-1)+(r-s+1)c<s+\varepsilon\); the claim is vacuous for \(s=0\). Select \(s\) such entries. There are only \(O_k(1)\) ways to choose their groups and indices, since each \(p_j\) sums to one. The selected \(s\) entries have sum at most \(s\), so if \(\varepsilon>0\) some remaining entry exceeds \(\varepsilon/(r-s)\). There are at most \(\min(N,(r-s)/\varepsilon)\) choices in its group. If \(\varepsilon=0\), just keep the unrestricted count \(N\) per remaining group. Thus one light covers at most
\[
 C_k N^{r-s-1}\min\bigl(N,(r-s)/\varepsilon\bigr)
\]
of these vertices, with the second argument of the minimum read as infinity at zero. Since \(s\le r-1\), the remaining group always exists in the positive-\(\varepsilon\) case. Summing this bound against any illuminating list's nonnegative weights gives a fractional lower bound \(c_k N^s\max(1,N\varepsilon/(r-s))\), equivalent to the right order in (1). This also gives the integer lower bound.

For arbitrary interior \(o\) one has \(o\in\delta Z\) for some \(\delta<1\), so the uniform upper is \(O_k(m^r)\); choosing any fixed \(z>r-1\) gives the matching lower. In particular for each fixed \(k\) and all sufficiently large \(d\), the original \(2^d\) face-separation bound holds uniformly for all interior \(o\) in this family (indeed with \(2^d-1\)).

## 4. Scope and prior

[K. Bezdek (2006), §2 and Problem 4.6(ii)](https://doi.org/10.1007/s10998-006-0021-4) formulates strict face separation from **arbitrary** interior \(o\) and singles out zonotopes. The present theorem controls the sharp order in fixed generator excess, uniformly in the relative displacement. It does not settle the \(2^d\) bound when the generator excess is unrestricted. The [Martini–Soltan survey (1999), p.133](https://www.researchgate.net/publication/226984872_Combinatorial_problems_on_the_illumination_of_convex_bodies_Aequationes_Math_57_1999_no_2-3_121-152) and [Bezdek–Khan (2018), Theorem 2.18](https://doi.org/10.1007/978-3-319-78434-2_1) give known results for duals of **cyclic polytopes**, while the classical Boltyanski–Soltan zonoid theorem concerns illumination of zonoids **themselves**. Neither statement gives the translated polar counts. No priority claim beyond the related-literature check is made.
