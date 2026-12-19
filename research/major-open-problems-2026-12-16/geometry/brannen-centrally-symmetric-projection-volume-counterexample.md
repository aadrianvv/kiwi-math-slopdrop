# Brannen's symmetric projection-volume conjecture is false in dimension four

Research draft, 19 December 2026. Ordinary projection volume, not the volume of the polar projection body. The calculations and proof were independently checked within this project; the precise overlap with Henk’s full text remains unverified.

For a \(d\)-dimensional convex body \(K\), let
\[
 P_d(K)=\frac{|\Pi K|}{|K|^{d-1}},\qquad h_{\Pi K}(u)=|\operatorname{proj}_{u^\perp}K|_{d-1}\quad (|u|=1).
\]
[Brannen, *Volumes of projection bodies*, Mathematika **43** (1996), 255–264](https://doi.org/10.1112/S002557930001175X) conjectures in the published abstract both the simplex upper bound for **all** convex bodies and, separately, that the largest centrally symmetric subset of a simplex gives the upper bound for **centrally symmetric** bodies. [Saroglou 2015, §1](https://www.sciencedirect.com/science/article/pii/S0196885815000354) specifies the centered-simplex candidate. We disprove this second conjecture: for the four-dimensional cross-polytope \(C_4=\operatorname{conv}\{\pm e_i:1\le i\le4\}\) and the proposed \(E_4\),
\[
 \boxed{P_4(C_4)=20>\frac{1472}{75}=P_4(E_4).}
\]
The ratio is \(375/368\). The construction below also gives counterexamples in dimension five and every dimension at least nine. No claim is made here about the symmetric optimum, about the missing dimensions, or about the separate nonsymmetric maximum or Petty minimum questions.

## 1. The candidate and its exact value

Use the Euclidean hyperplane \(H=\{\sum_{i=1}^{d+1}x_i=0\}\). The centered regular simplex is \(\Delta=\{x\in H:x_i\le1\}\) and \(E_d=\Delta\cap(-\Delta)=[-1,1]^{d+1}\cap H\). To see that this is the unique largest-volume symmetric subset, at any fixed proposed center \(p\) the largest is \(\Delta\cap(2p-\Delta)\); after subtracting \(p\) this is \(D_p=\{x\in H:|x_i|\le1-p_i\}\). Nonzero volume requires \(1-p_i>0\). Average the \(d+1\)-coordinate permutations of \(D_p\) by Minkowski addition with equal weights: the average is contained in \(D_0\) since the averaged coordinate bound is 1. Brunn–Minkowski gives \(|D_p|\le |D_0|\); if equality holds, all the permuted bodies are translates by the equality characterization (their volumes agree), hence coincide since each has center 0. The average then equals \(D_p=D_0\). Since each coordinate achieves 1 on \(D_0\), every \(1-p_i\ge1\), so \(p=0\). Any proper compact convex subset of this full-dimensional convex body has smaller volume. Affine covariance of \(\Pi\), namely \(\Pi(AK)=|\det A|A^{-T}\Pi K\) for invertible \(A\), makes \(P_d\) affine invariant.

For a polytope with facet areas \(a_F\) and outward unit normals \(u_F\), Cauchy's projection formula is \(h_{\Pi K}(u)=\frac12\sum_F a_F|\langle u,u_F\rangle|\). An antipodal pair of facets of common area \(a\) therefore contributes a centered segment \([-au_F,au_F]\). For generators \(w_i\) the zonotope volume is \(2^d\sum_{|I|=d}|\det(w_i:i\in I)|\), by the standard zonotope determinant formula.

In \(E_d\), for \(d\ge2\), the \(2(d+1)\) facets all have area \(a\), and their distances from 0 are \(1/\sigma\) where \(v_i=e_i-\mathbf 1/(d+1)\) and \(\sigma=|v_i|=\sqrt{d/(d+1)}\). Summing their pyramids gives \(2(d+1)a/\sigma=d|E_d|\). The projection body has generators \((a/\sigma)v_i\); for every \(d\) of the \(v_i\), the Gram matrix is \(I-\mathbf1\mathbf1^T/(d+1)\), so the determinant in \(H\) is \(1/\sqrt{d+1}\) in absolute value. Thus
\[
 p_d:=P_d(E_d)=\sqrt{d+1}\left(\frac d{d+1}\right)^d |E_d|
 =\frac{d^d}{(d+1)^{d-1}d!}\sum_{j=0}^{\lfloor(d+1)/2\rfloor}(-1)^j{d+1\choose j}(d+1-2j)^d. \tag{1}
\]
For the last equality, if \(f_m\) is the density of a sum of \(m=d+1\) independent uniforms on \([-1,1]\), then \(|E_d|=2^{d+1}\sqrt{d+1}f_{d+1}(0)\) by the coarea formula (the linear sum has gradient norm \(\sqrt{d+1}\)). For independent uniforms on \([0,2]\), inclusion–exclusion for the upper bounds \(x_i\le2\) in the simplex \(\{x_i\ge0,\ \sum_i x_i\le t\}\) gives the cumulative distribution \(2^{-m}(m!)^{-1}\sum_j(-1)^j{m\choose j}(t-2j)_+^m\). Differentiate at \(t=m\) to obtain (1). In dimension four the sum is \(5^4-5\cdot3^4+10=230\), giving \(1472/75\).

## 2. Four-dimensional cross-polytope and hand certificate

For \(C_d=\operatorname{conv}\{\pm e_i:i=1,\ldots,d\}\), its volume is \(2^d/d!\) by orthants. The facets indexed by sign vectors \(v\in\{\pm1\}^d\) have unit normals \(v/\sqrt d\) and areas \(\sqrt d/(d-1)!\) (the facet in the positive orthant is the simplex on \(e_i\), and the height from 0 is \(1/\sqrt d\)). Thus \(\Pi C_d\) has centered generators \(v/(d-1)!\) for sign vectors with first coordinate 1.

In \(d=4\), the last three coordinates describe an affine image of the 0–1 cube. The four-column sign determinant is \(2^3\) times the determinant of three difference columns in the unit cube in absolute value. By cube reflections it suffices to count tetrahedra at one cube vertex, say 0, and multiply the summed determinants there by \(8/4\). The three nonzero columns are chosen from \(e_i,b_i=\mathbf1-e_i\) and \(c=\mathbf1\) in \(\mathbb R^3\). If \(c\) is present, determinant 0 occurs for the three equal-index pairs \(\{e_i,b_i\}\); the other twelve are determinant 1 in absolute value (replace \(b_j\) by \(-e_j\) modulo the column \(c\)). If \(c\) is absent but an index is repeated, all twelve choices have absolute determinant 1. For the eight choices with three distinct indices, selecting \(t\) of the \(b_i\)'s gives absolute determinant \(|1-t|\), by the determinant formula for a rank-one update of the diagonal sign matrix. This yields counts \((6,28,1)\) for absolute determinant \((0,1,2)\) at 0. The weighted sum there is \(30\); over the whole cube it is \(60\). Consequently
\[
 |\Pi C_4|=2^4(8\cdot60)/6^4=160/27,\quad
 |C_4|=2/3,\quad P_4(C_4)=20.
\]

## 3. Other dimensions and rate

For products of polytopes in orthogonal spaces, the facets are \(F\times L\) and \(K\times G\). In Cauchy's formula the respective areas are \(a_F|L|\) and \(|K|a_G\); this proves
\[
 \Pi(K\times L)=|L|\Pi K\times |K|\Pi L,\qquad P_{d+e}(K\times L)=P_d(K)P_e(L). \tag{2}
\]
This standard identity is included in the recent nonsymmetric counterexample below and is not new. It includes a one-dimensional factor with \(\Pi[-1,1]=[-1,1]\) (using counting volume in dimension zero). For example (1) gives \(p_5=6875/162\), \(p_{10}=216916543750000/121541485527\), and \(p_5^2/p_{10}=181561972207/179919258048>1\).

The same cross-polytope computation in dimension five counts unordered sets of 4 distinct nonzero vertices of \(\{0,1\}^4\) by absolute determinant, at the root 0. The counts for \(0,1,2,3\) are \(425,835,100,5\), a total of \({15\choose4}=1365\). An exact reproducible small certificate is: write \({\rm bit}(x,j)=\lfloor x/2^j\rfloor\bmod2\); for each \(1\le a_0<a_1<a_2<a_3\le15\) increment bucket \(\bigl|\sum_{\pi\in S_4}\operatorname{sgn}(\pi)\prod_{i=0}^3{\rm bit}(a_i,\pi(i))\bigr|\). As above, multiply the summed unit-cube determinant at 0 by \(16/5\) (all 16 roots and 5 vertices per simplex), and multiply by \(2^4\) for the sign determinants. Their sum is \(53760\). It follows that \(P_5(C_5)=21875/512>6875/162=p_5\), and \(P_9(C_4\times C_5)/p_9=299072265625/298820771244>1\).

For a compact tail check put \(r_d=p_d/2^d=2(d+1)(d/(d+1))^d f_{d+1}(0)\). Convolutions of centered uniform densities are even and nonincreasing on \([0,\infty)\): convolution with one uniform differentiates to \(\frac12(f(t+1)-f(t-1))\le0\) for \(t\ge0\), with the derivative understood a.e. Thus \(f_{m+1}(0)\le f_m(0)\). Since \((d/(d+1))^d\) is decreasing, for \(d\ge15\)
\[
 \frac{r_{d+5}}{r_d}\le\frac{d+6}{d+1}\le\frac{21}{16}<r_5.
\]
A witness in dimension \(d\ge15\) therefore multiplies by \(E_5\) to give a witness in dimension \(d+5\). The base dimensions 10 through 19 have \(E\)-factor sizes as follows; the second line gives the integers \(\lfloor1000\prod_i p_{d_i}/p_d\rfloor\) from (1), all strictly above 1000:
\[
\begin{array}{c|rrrrrrrrrr}
d&10&11&12&13&14&15&16&17&18&19\\
(d_i)&(5,5)&(5,6)&(6,6)&(6,7)&(7,7)&(5,5,5)&(5,5,6)&(5,6,6)&(6,6,6)&(6,6,7)\\
\lfloor1000\cdot{\rm ratio}\rfloor&1009&1036&1067&1094&1124&1121&1165&1212&1264&1309
\end{array}
\]
Every displayed entry uses integer arithmetic: take the numerator and denominator from (1), multiply the factor numerators and the dimension-\(d\) denominator, then perform Euclidean division by the factor denominators times the dimension-\(d\) numerator.

Finally \(f_m(0)\le1/2\), hence \(p_d\le(d+1)2^d\), whereas \(P_{\rm sym}^{\max}(d)\) is at least \(2^{d-7\lfloor d/7\rfloor}p_7^{\lfloor d/7\rfloor}\) by (2), where \(p_7=17764999/92160\) and \(p_7^{1/7}=2.120468\ldots\). Thus the ratio over the proposed candidate grows exponentially. The exponential gap, without our rate improvement, already follows from the known Henk lower bound once the candidate estimate is inserted.

## 4. Priority and scope

[Henk, Acta Math. Sci. **45** (2025), 96–103](https://doi.org/10.1007/s10473-025-0107-9) explicitly gives the earlier centrally symmetric lower bound \(2^d(9/8)^{\lfloor d/3\rfloor}\), with exponential base \(9^{1/3}\). This work credits that construction and does not claim that exponential antiextremality itself is independent of it. The publisher abstract was accessible; the full Henk text was subscription restricted, and we did not verify whether it also states the centered-simplex comparison. No matching four-dimensional comparison was found in the accessible literature checked. [OpenAI's September 2026 product of simplices](https://github.com/openai/math/tree/main/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026) and [Feng–Hu–Liu–Xu, *On the Reverse Projection Inequality*, arXiv:2610.13953](https://arxiv.org/html/2610.13953v1) refute the different nonsymmetric simplex maximum. Feng et al. explicitly say their present inequality is for arbitrary convex bodies in the introduction, and credit Henk's symmetric lower bound. Our benchmark and witnesses are genuinely centrally symmetric.