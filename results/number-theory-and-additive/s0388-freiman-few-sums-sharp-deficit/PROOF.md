# Freiman's restricted difference problem: the sharp deficit exponent for every fixed number of sums

**Theorem.** Let \(k\ge2\) be fixed, \(r=\lceil\log_2 k\rceil\), and let \(M_k(n)\) maximize \(|A-_G A|\) over \(A\subset\mathbb Z\), \(|A|=n\), and \(G\subseteq A\times A\) with \(|A+_G A|=k\). Then
\[
 M_k(n)=kn-\Theta_k\!\left(n^{\,1-1/r}\right)\qquad(n\to\infty).
\]
This also holds with “at most \(k\)” in place of equality. In particular \(k=4\) has square-root deficit, \(k=5,\ldots,8\) have power \(2/3\), and the exponent changes each time the number of colors exceeds a power of two.

For every fixed \(k\ge5\) this gives the sharp order of the gap from the trivial \(kn\) in [Freiman's question in Croot–Lev (2007), §4.10](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=16), not the full sharp constant or extremizer classification. The low-color cases are included to show the common mechanism, not claimed as fresh. The same argument applies to any torsion-free abelian ambient group (integer examples already attain the order). No claim of a sharp joint estimate when \(k\) grows.

## 1. Near equality gives many almost-periods but forbids short half-differences

For a fixed set of sums \(S=\{s_0,\ldots,s_{k-1}\}\), we can enlarge \(G\) to all pairs whose sum lies in \(S\). This preserves the sumset and can only enlarge the difference set; we work with this maximal choice for the upper bound. Put
\[
 A_i=A\cap(s_i-A),\qquad D_i=2\mathbin{\cdot} A_i-s_i,\qquad
 \delta_i=n-|A_i|,\qquad h=kn-\left|\bigcup_iD_i\right|.
\]
Here \(2\mathbin{\cdot} A_i=\{2a:a\in A_i\}\), not a sumset. Multiplication by two is injective. Consequently the deficit is exactly \(\sum_i\delta_i+(\sum_i|D_i|-|\bigcup_iD_i|)\). In particular \(\sum_i\delta_i\le h\), and \(|D_i\cap D_j|\le h\) for each distinct \(i,j\): any point in that intersection contributes at least one to the second term.

Write \(b(x)=|A\setminus(A+x)|=|A\triangle(A+x)|/2\). It is symmetric and subadditive by the symmetric-difference triangle inequality and translation invariance. Composing the reflections \(s_i-({\cdot})\) and \(s_0-({\cdot})\), and using \(|A\triangle(s_i-A)|=2\delta_i\), gives \(b(s_i-s_0)\le\delta_i+\delta_0\le h\) for \(i>0\). Let \(u_0=0,u_i=e_i\) in \(\mathbb Z^{k-1}\) and define the homomorphism \(\Phi(e_i)=s_i-s_0\). Then \(b(\Phi(z))\le h\|z\|_1\) for all \(z\in\mathbb Z^{k-1}\).

If \(z\in\mathbb Z^{k-1}\) satisfies \(2\Phi(z)=s_i-s_j\) for distinct \(i,j\), equality of the corresponding differences \(2a-s_i=2b-s_j\) is equivalent to \(a=b+\Phi(z)\), by absence of two-torsion. Therefore
\[
 |D_i\cap D_j|=|A_i\cap(A_j+\Phi(z))|
 \ \ge\ n-h\|z\|_1-\delta_i-\delta_j\ \ge\ n-h(\|z\|_1+1).
\]
Together these imply
\[
 n\le h(\|z\|_1+2)\quad\text{for every such half-difference word }z. \tag{1}
\]
Also \(h\ge1\), since otherwise \(b(s_1-s_0)=0\) would make a nonempty finite set invariant under a nonzero translation of infinite order.

## 2. Short relations, saturation, and counting the almost-periods

We may assume \(h\le n/(64k)\), since the other case already implies the upper bound with a constant depending on \(k\). Set \(R=\lfloor n/(16kh)\rfloor\ge4\). Let \(W\) be the rational span of all \(z\in\ker\Phi\) with \(\|z\|_1\le R\), and let \(L=W\cap\mathbb Z^{k-1}\). This subgroup is saturated, and \(L\subseteq\ker\Phi\) because the ambient group is torsion-free: a positive integer multiple of each \(z\in L\) is an integral combination of the true short relations. Thus \(\Gamma=\mathbb Z^{k-1}/L\) is free abelian, of rank \(d=k-1-\dim W\).

If \(d<r\), the \(k\) colors \(u_i\) must collide in \(\Gamma/2\Gamma\), which has \(2^d<k\) elements. For distinct \(i,j\) there is a relation \(\ell\in L\) with \(\ell\equiv u_i-u_j\bmod 2\mathbb Z^{k-1}\). Choose a basis \(v_1,\ldots,v_t\) for \(W\) of true short relation vectors with \(\|v_j\|_1\le R\); it need not be an integral lattice basis. If \(\ell=\sum_j\alpha_j v_j\), subtract \(2\sum_jm_jv_j\) with integers \(m_j\) chosen so that \(|\alpha_j-2m_j|\le1\). The resulting \(\ell'\) is still integral, in \(L\), of the same coordinate parity, and has norm at most \(tR\). Now \(z=(u_i-u_j-\ell')/2\) is an integral word with \(2\Phi(z)=s_i-s_j\) and \(\|z\|_1\le1+tR/2\). This violates (1), since \(h(3+tR/2)\le 3n/(64k)+n/32<n\). Hence \(d\ge r\).

Choose \(r\) standard coordinate vectors independent modulo \(W\), and put \(J=\lfloor R/r\rfloor\). Their combinations with coefficients in \(\{0,\ldots,J\}\) give \((J+1)^r\) distinct images under \(\Phi\): any difference word of two such combinations has norm at most \(rJ\le R\), so a true relation between them would lie in \(W\) and would have all coefficients zero. Each image \(x=\Phi(z)\) has \(b(x)\le hR\le n/2\), so contributes at least \(n/2\) to \(\sum_x |A\cap(A+x)|=n^2\). It follows that \((J+1)^r\le2n\). Using \(R\ge n/(32kh)\) and \(J+1>R/r\) gives \(h\ge n^{1-1/r}/(32kr\,2^{1/r})\) in this case. For instance \(1/(64kr)\) works as a common lower constant for the deficit in both cases. This proof uses the parity quotient of the *short relation span*, not the rank of the final image in the integers (which could not detect the exponent).

## 3. Matching examples with exactly \(n\) sites

For \(\ell=\lfloor n^{1/r}\rfloor\ge2\) use \(A_0=\{0,\ldots,\ell-1\}^r\subset\mathbb Z^r\). Choose \(k\) distinct colors \(s=(\ell-1)\mathbf1+\eta\), \(\eta\in\{0,1\}^r\), and use all pairs from \(A_0\) with those sums. Each color is attained and has
\[
 |A_0\cap(s-A_0)|=\prod_{j=1}^r(\ell-\eta_j)\ge \ell^r-r\ell^{r-1}.
\]
The difference sets from the colors have disjoint coordinate parity classes, hence the combined difference count is at least \(k(\ell^r-r\ell^{r-1})\). Use the integer homomorphism \(\sum_j(4\ell+1)^{j-1}x_j\), injective on the box \([-2\ell,2\ell]^r\) that contains all the sites, sums and differences in question (shift digits by \(2\ell\) to see injectivity). Pad the embedded \(A_0\) to \(n\) arbitrary distinct integer sites without adding edges. Since \(n-\ell^r=O_r(\ell^{r-1})\), the difference deficit is \(O_k(n^{1-1/r})\). If instead fewer than \(k\) sums were allowed, they give at most \((k-1)n\) differences, which cannot compete for large \(n\); thus the same maximum is obtained, eventually.

## 4. Prior scope

[Croot–Lev §4.10](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=17) explicitly asks for the maximum under \(G\subseteq A\times A\), not two freely chosen summands; no prescribed popularity ordering on the allowed sums. [Freiman–Stanchescu, *On a Kakeya-type problem* (2007), Propositions 1–2 and Theorem 1](https://doi.org/10.7169/facm/1229618746) give the exact one- and two-color integer bounds with extremizers and the sharper planar three-color theorem for noncollinear sums. See [author copy, §4.2](https://www.math.tau.ac.il/~grisha/kakeya-type-5-12-06.pdf#page=17), which explicitly asks for the general \(s\ge4\) case. Their own \(R_s\) notation uses the most represented sums; the upper bound here covers those too, but our lower construction is for the literal Croot–Lev arbitrary-allowed-sums formulation and does not require the selected colors to be the most represented sums. The same authors' [2009 Part II](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-41/issue-2/On-a-Kakeya-type-problem-II/10.7169/facm/1261157808.full) develops the planar three-color stability theory. Their [*Sets with several centers of symmetry* (2011)](https://doi.org/10.1142/S1793042111004174) treats the planar four-center maximum and extremizers; the [publisher preview](https://www.researchgate.net/publication/260733520_SETS_WITH_SEVERAL_CENTERS_OF_SYMMETRY) explicitly allows arbitrary selected centers. The exact low-color results are not reproduced, superseded, or claimed as new. The separate same-package one-hole construction shows the matching power also under the top-popularity convention. The bounds discussed in the early papers from Bourgain and Katz–Tao concern regimes with the number of sums growing with \(n\), not the fixed-color deficit. A targeted search including the authors' later works found no prior sharp-power formula for fixed \(k\ge5\).
