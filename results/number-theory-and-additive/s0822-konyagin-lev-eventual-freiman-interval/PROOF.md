# Konyagin–Lev's sharp Freiman-isomorphism interval for every \(n\ge64\)

**Theorem.** For every \(n\ge64\), every \(n\)-element set of integers is Freiman-isomorphic of order two to a set in \([0,2^{n-2}]\cap\mathbb Z\), and the interval length is best possible. The upper bound also holds for an \(n\)-element subset of any torsion-free abelian group. This proves the eventual sharp conclusion of [Konyagin–Lev (2000), §5.1 Conjecture 1](https://doi.org/10.1112/S0025579300015709), repeated with \(n\ge7\) in [Croot–Lev, §7.15, printed p.26](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=26). The cardinalities \(7\le n<64\) are not disposed of here. This is not the unrelated restricted-sumset conjecture also called Freiman–Lev.

The determinant bound below distinguishes Freiman rank from the number of points. A short transverse lattice frame lets all but one coefficient of the final integer projection be used for collision avoidance, without multiplying the large longitudinal width by a polynomial in \(n\).

## 1. The canonical lattice and its largest simplex

Label the input \(A=\{a_0,\ldots,a_{n-1}\}\) and normalize \(a_0=0\). A Freiman isomorphism of order two is a bijection onto its image preserving **and reflecting** all equalities between two unordered pair sums, with repeated indices permitted. Let \(e_0=0\), and let \(e_i\) for \(1\le i<n\) be the coordinate rows in \(\mathbb Z^{n-1}\). Take a matrix \(B\) of \(k\) linearly independent rows spanning the real space of the true relation rows \(e_i+e_j-e_u-e_v\). Put \(r=n-1-k\). The lattice \(L=\ker B\cap\mathbb Z^{n-1}\) is saturated of rank \(r\). Choose an integral lattice basis as the columns of \(Z\in\mathbb Z^{(n-1)\times r}\). Let \(z_i\in\mathbb Z^r\) be the \(i\)-th row of \(Z\), and \(z_0=0\), identified with columns when pairing with linear forms. The \(z_i\) span \(\mathbb R^r\) and have exactly the original two-sum relations. Indeed, every imposed relation vanishes on these columns. Conversely, for integers the original value vector belongs to \(L\), so a false relation cannot vanish on every column. In a torsion-free ambient group, clear the rational coefficients of a relation lying in the rational span of the imposed rows; the resulting equation is an integer multiple of its evaluation, hence the evaluation is zero. The rational and real row spans agree on rational vectors. This also proves the needed injectivity, by comparing the two sums with a common summand. Thus \(r\ge1\) for \(n\ge2\).

Put
\[
 D=\max_{i_0,\ldots,i_r}|\det(z_{i_1}-z_{i_0},\ldots,z_{i_r}-z_{i_0})|.
\]
Then
\[
 1\le D\le 2^k=2^{n-r-1}.
 \tag{1}
\]
For any such simplex, append to \(B\) the \(r\) signed incidence rows \(E\) with rows \(e_{i_j}-e_{i_0}\). A lattice basis of the saturated \(L\) can be extended to a basis of \(\mathbb Z^{n-1}\); let \(Y\) be the first \(k\) columns of such a basis with last \(r\) columns \(Z\). Unimodular block elimination gives
\[
 |\det[B;E]|=|\det(BY)|\,|\det(EZ)|\ge|\det(EZ)|.
\]
An empty determinant is one. Each row of \(B\) splits as a sum of two signed incidence rows, for instance \((e_i-e_u)+(e_j-e_v)\). Expand the full determinant in these rows. Each of the \(2^k\) determinants is \(0,\pm1\): a square minor of an oriented graph incidence matrix (rows transposed relative to the usual vertex-by-edge normalization), including deletion of the vertex-zero column. Directly, a row with at most one nonzero entry allows induction, and if every row has two the column sum vanishes. This proves (1). For \(r=1\) the canonical set itself has integer diameter at most \(D\le2^{n-2}\), in every cardinality.

## 2. All but one coordinate are cheap

For \(r\ge2\), fix a site simplex achieving \(D\), and write \(T\) for the \(r\times r\) matrix of its vectors based at one vertex. Every site minus that vertex belongs to \(T[-1,1]^r\) by the maximal determinant property (replace one other simplex vertex). For any integer linear form \(\ell\), its width on the sites is thus at most \(2r\|T^\top\ell\|_\infty\), interpreting \(\ell\) as a column in this norm. By Minkowski's second theorem the successive minima of the lattice \(T^\top\mathbb Z^r\) with respect to \([-1,1]^r\) have product at most \(D\). Every minimum is at least one since the lattice is integral, so \(\mu_{r-1}\le\sqrt D\). Choose \(r-1\) independent integer forms \(\ell_1,\ldots,\ell_{r-1}\) of widths at most \(2r\sqrt D\).

Let \(Q\) be the matrix with these forms as rows. The signed maximal minors give the integer vector \(\delta v\) perpendicular to its rows, where \(\delta>0\) is the gcd of those minors and \(v\) is primitive. Choose an integer form \(x\) with \(x(v)=1\). In particular \(|\det[Q;x]|=\delta\). Choose \(r-1\) site vectors \(w_1,\ldots,w_{r-1}\) based at \(z_0=0\) so that the determinant \(\Delta=\det(Qw_1,\ldots,Qw_{r-1})\) is nonzero; this is possible by the spanning property. Cauchy–Binet shows that \(\delta\mid\Delta\).

Subtract a real combination \(\sum_i\beta_i\ell_i\) from \(x\) to give the real form \(u\) vanishing on these \(w_j\). For each site \(z\),
\[
 |\Delta u(z)|=\delta|\det(w_1,\ldots,w_{r-1},z)|\le\delta D.
\]
Consequently \(u\) has width at most \(2D\). After rounding each \(\beta_i\) to a nearest integer we obtain an integer form \(x_0\) with \(x_0(v)=1\) and width at most
\[
 2D+\tfrac12\sum_{i<r}\operatorname{width}(\ell_i).
 \tag{2}
\]
There is no requirement that the chosen transverse forms generate the whole saturated dual sublattice: the gcd comparison \(\delta\mid\Delta\) is what handles a possible index.

### The two-dimensional refinement

If \(r=2\), choose one transverse form \(\ell_1=y\) as above and divide by the gcd of its coefficients so that it is primitive. Its integer width \(h\) satisfies \(1\le h\le4\sqrt D\). Complete it to unimodular coordinates with the other form \(x\) (so \(x(v)=1\)), and translate the site coordinates so that \(\min y=0\). Pick one bottom point and one top point. If \(h\ge2\), subtract the real linear interpolation of their \(x\) values from the horizontal coordinate; each site's resulting horizontal value has absolute value at most \(D/h\), because the determinant of its triangle with the two anchors is bounded by \(D\). Rounding only the slope costs at most \(h/2\) in width (a constant translation never matters). Thus the chosen integer linear form has width at most \(2D/h+h/2\le D+h/2\), and still has \(x_0(v)=1\). If \(h=1\), each layer has horizontal span at most \(D\) by taking a triangle consisting of a pair in that layer and one site in the other layer. An integer shear aligns the two layer minima, giving total width at most \(D\). So in rank two, (2) improves to \(D+h/2\) in all cases.

## 3. Avoid every false equality within the remaining space

Let \(N_2=\binom{n+1}{2}\) count unordered indexed pairs with repeats, and set \(m=\binom{N_2}{2}\). Independently choose each \(t_i\) from \(\{0,1,\ldots,m\}\), and use the projection \(x_0+\sum_{i<r}t_i\ell_i\). If a nonzero difference \(w=z_a+z_b-z_c-z_d\) of two indexed pair sums is killed by every \(\ell_i\), it is a nonzero multiple of \(v\) and is not killed by \(x_0\). Otherwise, condition on all coefficients except one with \(\ell_i(w)\ne0\); at most one choice of that coefficient yields a collision. There are at most \(m\) distinct tests if one fixes an order of the indexed pairs and takes their unordered pairs, so the union bound is at most \(m/(m+1)<1\). At least one resulting projection is the required Freiman isomorphism; translation puts its smallest output at zero.

Its diameter for \(r\ge3\) is at most \(2D+2r(r-1)(m+1/2)\sqrt D\), and for \(r=2\) at most \(D+(m+1/2)h\). These estimates hold in every cardinality. For \(n\ge64\), \(m+1/2\le n^4/4\), and \(r(r-1)\le16\cdot 2^{(r-3)/2}\) for \(r\ge3\) (check \(3\le r\le6\) and then use the decreasing ratio after normalization). Thus (1) gives
\[
 \begin{array}{ll}
 r\ge3:& \operatorname{diam}\le 2^{n-3}+2n^4\,2^{n/2}\le 2^{n-2},\\
 r=2:&\operatorname{diam}\le 2^{n-3}+n^4\,2^{(n-3)/2}\le 2^{n-2}.
 \end{array}
\]
Both numerical comparisons hold at \(n=64\) and thereafter since \(2^{n/2}/n^4\) increases for \(n\ge64\). In fact, the nonrank-one upper bounds are \((1/2+o(1))2^{n-2}\) uniformly over their ranks.

For sharpness, the original example \(\{0,1,2,4,\ldots,2^{n-2}\}\) has the relations \(0+2^j=2^{j-1}+2^{j-1}\) for \(1\le j\le n-2\). In any representation \(a_j-a_0\) of the powers these force an exact doubling chain beginning at a nonzero integer difference, so its diameter is at least \(2^{n-2}\).

**Prior/scope.** The rank-one bound and sharp linear example were already proved in the original paper's references and are not new. [Lev's 2015 answer](https://mathoverflow.net/a/225776) explicitly restates the conjecture as open up to small-size exceptions and gives an \(8^n\) lattice argument with asymptotic improvements, not the optimal interval. [Grynkiewicz, *Structural Additive Theory*, Ch.20](https://doi.org/10.1007/978-3-319-00416-7_20) supplies important universal-group and geometry-of-numbers compression precedent; the rank-dependent bound from its Theorem 20.10 is reproduced explicitly in [Walk et al., Eq.(18) and Appendix D](https://arxiv.org/pdf/1409.6874#page=6) and is not the sharp uniform interval. [Lev's January 2015 slides, slide 4/20](https://static.uni-graz.at/fileadmin/veranstaltungen/additive2016/Talks/lev_vf_slides.pdf#page=15) distinguish compact multidimensional boxes (their Conjecture 2) from this one-dimensional question. We do not claim their full box conjecture, the unhandled finite interval \(7\le n<64\), or any classification of all extremal rank-one classes. Targeted searches did not locate an earlier optimal all-large-cardinality result.
## Earlier related ordered problem

Enkai Zhang, [arXiv:2609.08915, Theorems 3.2 and 4.1 and §1.3](https://arxiv.org/abs/2609.08915), studies the distinct order-preserving model and explicitly contrasts it with the original unordered interval problem. We do not claim priority for that order-preserving theorem.
