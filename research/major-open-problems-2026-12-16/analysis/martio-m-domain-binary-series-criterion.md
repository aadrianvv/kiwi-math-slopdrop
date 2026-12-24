# Exact Martio criterion for strongly separated binary Cantor scales

Research companion, 17 December 2026. Independent audit pending. This upgrades the polynomial-gap family in *Complete modulus metrics with zero-dimensional boundary* but is the same research package.

Start with one unit interval in a line in \(\mathbb R^n\), \(n\ge2\), and replace each level-\(k\) interval by its two end intervals of length \(\ell_{k+1}\). Now allow an arbitrary sequence
\[
 g_k=\log(\ell_k/\ell_{k+1})\ge10,\qquad
 W_k=\sum_{j\ge0}2^{-j/(n-1)}g_{k+j}\in[10,\infty].
\]
Let \(E\) be the Cantor limit, \(G=\overline{\mathbb R}^n\setminus E\). Then the exact criterion is
\[
 G\text{ is an }M\text{-domain}\quad\Longleftrightarrow\quad
      \sum_{k\ge0} W_k^{1-n}=\infty,                            \tag{1}
\]
with \(\infty^{1-n}=0\). If the sum is finite the \(M\)-condition fails at every \(x\in E\). This gives the exact boundary test in an entire class of scale profiles, including arbitrarily irregular ones. For \(g_k=10+(k+1)^\alpha\) it reduces to \(\alpha\le1/(n-1)\), so in particular answers [Sugawa–Vuorinen–Zhang, Open Problem 3.12](https://arxiv.org/pdf/2009.06465#page=15) with the dimension-zero examples.

## 1. Refined annular lower bound for arbitrary tails

Fix \(x\in E\) and a nondegenerate continuum \(K\) with \(x\in K\subset G\cup\{x\}\). For each sufficiently large \(k\), normalize lengths by \(\ell_k\) around \(x\). The sibling \(E_k(x)\) (the other depth-\((k+1)\) child of the depth-\(k\) interval of \(x\)) and the part of \(K\) of radii in \([3/4,5/4]\) both lie in \(A_0=\{1/2\le|y|\le3/2\}\). Choose the fair binary measure \(\nu\) on the sibling and a measure \(\omega\) on \(K\) using a uniform radius in \([3/4,5/4]\). The fixed-shell polygonal-connector estimate in §§1–2 of *Complete modulus metrics with zero-dimensional boundary* gives, for every density admissible from \(K\) to \(E\) in \(G\),
\[
 \int_{x+\ell_k A}\rho^n\ge
 c_n(1+\|I_1\nu\|_{L^q(A)}+\|I_1\omega\|_{L^q(A)})^{-n},        \tag{2}
\]
where \(A=\{1/3<|y|<2\}\), \(q=n/(n-1)\), and \(I_1\nu(y)=\int |y-z|^{1-n}d\nu(z)\). The proof applies to arbitrary continua via the radial measurable selection, and any connector to the sibling pays via its prefix up to its first \(E\)-hit. Also \(\|I_1\omega\|_{L^q(A)}\le C_n\) independently of \(K,k\), by \(\omega(B(y,s))\le4s\) and the dyadic shell estimate in that proof.

We claim the sharper bound
\[
 \|I_1\nu\|_{L^q(A)}^q\le C_n W_k.                              \tag{3}
\]
Within the normalized sibling let \(r_j=\ell_{k+1+j}/\ell_k\) be relative-depth \(j\) cylinder length. Denote \(d(y)=\operatorname{dist}(y,E_k(x))\) in normalized coordinates. On \(r_{j+1}<d(y)\le r_j\), choose a nearest Cantor point \(z_*\). Its depth-\(j\) cylinder has mass \(2^{-j}\), contributing at most \(2^{-j}d(y)^{1-n}\). A point of any of the other cylinders that first splits from \(z_*\) just below depth \(i<j\) is at distance at least \((1-2e^{-10})r_i\) from \(z_*\), hence at least \((1-3e^{-10})r_i\) from \(y\). Its entire such sibling has mass \(2^{-i-1}\). Since \(2^{-i}r_i^{1-n}\) grows geometrically as \(i\) increases, summing \(i<j\) is \(O_n(2^{-j}r_j^{1-n})\), dominated by the same-cylinder bound. Thus
\[
 I_1\nu(y)\le C_n2^{-j}d(y)^{1-n}.
\]
For \(r_{j+1}\le u\le r_j\), the volume of \(d(y)\le u\) is at most \(C_n2^{j+1}u^n\), by the \(2^{j+1}\) intervals of length \(r_{j+1}\le u\). Dyadically integrating the preceding pointwise bound, with \(q(n-1)=n\), gives
\[
 \int_{\{r_{j+1}<d\le r_j\}\cap A}(I_1\nu)^q
 \le C_n 2^{-j/(n-1)}(1+g_{k+1+j}).
\]
For \(d>r_0\) apply the same tube argument with one interval, mass one, and upper distance \(4\); it gives \(C_n(1+g_k)\). The set \(d=0\) has \(n\)-dimensional measure zero. Summation proves (3); \(g_i\ge10\) absorbs additive constants and the index shift costs only a fixed factor. Consequently (2) costs at least \(c_n W_k^{1-n}\) on each shell. Since the physical shells are disjoint, divergence in (1) proves the full M-condition at every \(x\in E\).

## 2. Matching nested collars for the convergence direction

For a fixed \(x\) let \(K=\{x+t e_2:0\le t\le1\}\), the perpendicular segment meeting \(E\) only at \(x\). We give a sharp upper estimate for the family from \(K\) to each piece \(E_k(x)\). At relative depth \(j\ge0\) within \(E_k(x)\), surround each of its \(2^j\) interval cylinders by the concentric spherical collar with radii \(2\ell_{k+j+1}\) and \(\ell_{k+j}/4\), centered at the interval midpoint. Each child's outer collar ball lies wholly inside its parent's inner ball. Within a sibling pair the outer collar balls are disjoint by their interval separation, and at the same level distinct parent branches are disjoint as well. The root outer ball is disjoint from \(K\) by its first-coordinate separation from \(x\). Thus every curve from \(K\) to a point of \(E_k(x)\) crosses one collar at every depth along the ancestry of its endpoint.

For a finite depth cutoff \(J\), put a radial density of line-integral toll \(a_j\ge0\) across each level-\(j\) collar: explicitly \(a_j/[|z-c|\log(b/a)]\) on a collar of center \(c\), inner radius \(a\), outer radius \(b\). Require \(\sum_{j=0}^J a_j=1\). All collars are pairwise disjoint, so the energy is at most
\[
 C_n\sum_{j=0}^J 2^j a_j^n g_{k+j}^{1-n},
\]
because \(\log(b/a)=g_{k+j}-\log 8\ge g_{k+j}/2\). Take \(a_j\) proportional to \(2^{-j/(n-1)}g_{k+j}\) and then let \(J\to\infty\). The resulting upper bound on the modulus from \(K\) to \(E_k(x)\) is \(C_n W_k^{1-n}\), also valid when \(W_k=\infty\). The singleton endpoint family at \(x\) has zero modulus (use the integrable \(n\)-th power, nonintegrable radial line density \((|y-x|\log(1/|y-x|))^{-1}\) at a small radius). Because \(E\setminus\{x\}\) is the union of the sibling pieces, convergence of the series in (1) and modulus subadditivity give finite modulus for this \(K\). This disproves the \(M\)-condition at \(x\), and \(x\) was arbitrary.

The use of a weighted tail is essential to the **statement** for arbitrary scale sequences: a local large jump of \(g_i\) constricts paths to earlier siblings too. No comparability of neighboring \(g_i\), or a finite-capacity assumption on the full Cantor set, is needed in either implication.
