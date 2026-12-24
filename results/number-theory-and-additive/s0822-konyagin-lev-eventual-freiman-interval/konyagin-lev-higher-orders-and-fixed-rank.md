# Sharp eventual Freiman intervals in every fixed order, and sharp rank dependence

**Theorem.** Fix an integer \(h\ge2\). Every \(n\)-point set in a torsion-free abelian group has a Freiman-isomorphic copy of order \(h\) in \([0,h^{n-2}]\cap\mathbb Z\) when \(n\ge64h\). The endpoint is optimal. More precisely, if its Freiman rank of order \(h\) is \(r\ge2\), its least integer diameter is at most
\[
 D_*+2r(r-1)(m+\tfrac12)\sqrt{D_*},
 \qquad D_*=h^{n-r-1},\qquad
 m=\binom{\binom{n+h-1}{h}}{2}.
 \tag{1}
\]
For \(r=1\) the upper bound is \(D_*=h^{n-2}\) without any cardinality cutoff. For every fixed \(h\ge2\) and fixed rank \(r\ge1\), the worst least diameter among \(n\)-point integer sets of that rank is
\[
 h^{n-r-1}(1+o(1)) \quad(n\to\infty),
 \tag{2}
\]
with exact equality for \(r=1\). The same asymptotic holds for varying \(r\) whenever \(r^2 n^{2h} h^{-(n-r-1)/2}\to0\).

This is an extension and simpler uniform argument for [the original order-two theorem](PROOF.md): [Konyagin–Lev (2000), Conjecture 1](https://doi.org/10.1112/S0025579300015709) is specifically order two. At that order the estimates below also give the original interval as soon as \(n\ge64\), as shown in the companion; no claim is made here for every \(7\le n<64\) or for the compact multidimensional box conjecture. We did not locate an exact antecedent for (1)–(2) in the higher-order modeling literature. The usual Ruzsa modeling lemma and the rank-dependent compression estimates of [Grynkiewicz, Ch.20](https://doi.org/10.1007/978-3-319-00416-7_20) serve different scopes; see the precise order-two comparison in the companion. This uses jointly developed arbitrary-pair determinant and higher-order observations.

## 1. Relations and determinants of arbitrary site pairs

As in the order-two proof, anchor one point at zero, form \(B\) of \(k=n-1-r\) independent true \(h\)-sum relation rows, and take columns \(Z\) generating the saturated solution lattice \(\ker B\cap\mathbb Z^{n-1}\). The rows \(z_1,\ldots,z_{n-1}\), with \(z_0=0\), give the faithful lattice model in \(\mathbb Z^r\). In the torsion-free case a false relation cannot lie in the rational span of the imposed rows: clearing denominators would kill a nonzero group element by a nonzero integer. Equality of elements is a special \(h\)-sum equality after adding repeated copies of a fixed summand, so the model is injective. The dimension of this anchored solution space is the Freiman rank used here.

For **any** \(r\) site-pair differences \(w_j=z_{a_j}-z_{b_j}\), not necessarily with a common anchor, one has
\[
 |\det(w_1,\ldots,w_r)|\le h^k=D_*.
 \tag{3}
\]
To prove this, append the \(r\) incidence rows \(e_{a_j}-e_{b_j}\) to \(B\) as a matrix \(E\), with the anchored coordinate omitted. Complete \(Z\) to an integer unimodular basis \([Y\ Z]\) and use
\(\left|\det[B;E]\right|=\left|\det(BY)\det(EZ)\right|\).
Each row of \(B\) comparing two sums of length \(h\) is the sum of \(h\) signed incidence rows, by pairing the summands arbitrarily. Expanding the determinant gives at most \(h^k\) terms, each \(0,\pm1\) by incidence total unimodularity. Thus (3) follows, since \(\det(BY)\) is a nonzero integer. Rank one is finished by applying (3) to the largest site diameter.

## 2. Control the longitudinal width before rounding

For \(r\ge2\), the largest absolute determinant \(D\) of a common-anchor site simplex is positive and at most \(D_*\). Choose its site-difference matrix \(T\). Maximality places all sites in a translate of \(T[-1,1]^r\), so the \(r-1\) independent transverse forms \(\ell_i\) obtained from Minkowski's second theorem applied to \(T^\top\mathbb Z^r\) each have width at most \(2r\sqrt D\le2r\sqrt{D_*}\). Indeed the minima are all at least one by integrality, and the two largest are each at least the penultimate, whose square is therefore at most \(D\).

Let \(Q\) have the forms \(\ell_i\) as rows. Let \(\delta>0\) be the gcd of its maximal minors, so the signed-minors vector equals \(\delta v\) with \(v\) primitive and \(Qv=0\). Pick an integer \(x\) with \(x(v)=1\), so \(|\det[Q;x]|=\delta\). Choose \(r-1\) site differences \(w_1,\ldots,w_{r-1}\) with \(\Delta=\det(Qw_1,\ldots,Qw_{r-1})\ne0\), possible because the differences span, and \(\delta\mid\Delta\) by Cauchy–Binet. Subtract the unique real linear combination of the \(\ell_i\) from \(x\) such that the resulting form \(u\) vanishes on all the \(w_j\). For **any** site pair \(a,b\), (3) and row elimination give
\[
 |\Delta (u(z_a)-u(z_b))|=\delta|\det(w_1,\ldots,w_{r-1},z_a-z_b)|\le\delta D_*.
\]
Thus the width of \(u\) is at most \(D_*\), not twice the determinant bound. Round the subtracted coefficients to nearest integers, obtaining \(x_0(v)=1\) and adding at most \(\tfrac12\sum_i\operatorname{width}(\ell_i)\) to the width.

Independently choose \(t_i\in\{0,\ldots,m\}\) and project by \(x_0+\sum_i t_i\ell_i\). A false \(h\)-sum equality gives a nonzero \(w\) in the lattice model. If \(Qw=0\), the projection does not kill it since \(x_0(v)=1\); otherwise the equality excludes at most one choice of some \(t_i\) conditional on the others. The number of unordered pairs of indexed multisets of size \(h\) is at most \(m\), so the union bound is \(m/(m+1)<1\). At least one such projection reflects all false equalities while preserving every true one. Adding its projection cost proves (1).

For \(r\ge2\), (1) gives a uniform bound \(h^{n-3}+2n^{2h+2} h^{(n-3)/2}\): use \(m+1/2\le n^{2h}\), \(r\le n\), and \(D_*\le h^{n-3}\). This is at most \(h^{n-2}\) if \(2n^{2h+2}\le h^{(n-3)/2}\). At \(n=64h\), \(\log_h n\le7\) for \(h\ge2\), and hence \(1+(2h+2)\log_h n\le14h+15\le(64h-3)/2\). The required ratio is increasing thereafter since \((\log h)/2-(2h+2)/n>0\). This gives the claimed uniform \(64h\) cutoff. For \(h=2\) one can use \(m+1/2\le n^4/4\), \(r(r-1)\le16\cdot2^{(r-2)/2}\) for all \(r\ge2\), and then (1) gives \(\operatorname{diam}\le2^{n-3}+8n^4\,2^{(n-3)/2}\le2^{n-2}\) at \(n\ge64\).

## 3. Sharpness as a function of rank

In \(\mathbb Z^r\) take the sites
\[
 \{0,e_1,h e_1,\ldots,h^{n-r-1}e_1\}\ \cup\ \{e_2,\ldots,e_r\}.
\]
These are \(n\) distinct sites. The chain alone has \(n-r-1\) independent equalities \(h^j e_1+(h-1)0=h\,(h^{j-1}e_1)\), interpreted as comparisons of \(h\) summands. The displayed lattice model spans rank \(r\), so these impose exactly the codimension needed for Freiman rank \(r\); further relations cannot lower it, because the site coordinate vectors as functions of the index are \(r\) independent anchored solutions. The set also has an order-\(h\) isomorphic integer copy, by any integer linear projection avoiding its finite list of false equality hyperplanes. In all such copies the chain has diameter at least \(h^{n-r-1}\). This is the exact global lower for \(r=1\), and the lower in (2) for each \(r\); the upper (1) has relative remainder at most \(2r(r-1)(m+1/2)h^{-(n-r-1)/2}\), which gives both regimes in (2).

## Earlier related ordered problem

Enkai Zhang, [arXiv:2609.08915, Theorems 3.2 and 4.1 and §1.3](https://arxiv.org/abs/2609.08915), studies the distinct order-preserving model and explicitly contrasts it with the original unordered interval problem. We do not claim priority for that order-preserving theorem.
