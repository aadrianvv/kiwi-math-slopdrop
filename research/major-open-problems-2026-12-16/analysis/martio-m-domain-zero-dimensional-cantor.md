# Complete modulus metrics with zero-dimensional boundary

Research draft, 17 December 2026. Independent audit pending.

**Theorem.** For every \(n\ge2\) there is a compact binary Cantor set \(E\) in a line in \(\mathbb R^n\) of Hausdorff dimension zero such that \(G=\overline{\mathbb R}^n\setminus E\) is a Martio \(M\)-domain. Equivalently the conformal modulus metric \(\mu_G\) is proper and complete. More precisely, the Cantor family below, with level lengths satisfying
\[
 \log(\ell_k/\ell_{k+1})=10+(k+1)^\alpha,\qquad \ell_0=1,
\]
is an \(M\)-domain if \(0<\alpha\le1/(n-1)\); if \(\alpha>1/(n-1)\), the \(M\)-condition fails at every point of its boundary. This answers [Sugawa–Vuorinen–Zhang, *Conformally invariant complete metrics*, Open Problem 3.12](https://arxiv.org/pdf/2009.06465#page=15) negatively. The boundary-dimension question was asked in the 2020 preprint/2023 journal article. The relevant \(M\)-condition is from [Martio, 1975](https://doi.org/10.1215/S0012-7094-75-04252-0), not a uniform-perfectness or boundary regularity test.

Here \(\overline{\mathbb R}^n\) is the one-point compactification and \(G\) contains infinity; its boundary is exactly \(E\). If one wants a domain in the Euclidean chart, send any point of \(E\) to infinity by a Möbius map. The \(M\)-condition is conformally invariant, and the new boundary remains zero-dimensional since the Möbius map is locally bi-Lipschitz away from its pole.

## 1. Setup and an annular modulus lower bound

Keep the two closed end intervals of length \(\ell_{k+1}\) in each level-\(k\) interval of length \(\ell_k\), starting with \([0,1]e_1\). The limit \(E\) is compact and perfect, and \(G\) is connected since the removed set is a totally disconnected subset of a line. For instance paths in the complement can be routed through the two half-spaces on opposite sides of a hyperplane containing the line, using a crossing point of that hyperplane outside the compact segment. The \(2^k\) level intervals cover \(E\); for each \(s>0\), \(2^k\ell_k^s\to0\) since \(-\log\ell_k\) grows faster than linearly. Thus \(\dim_H E=0\) in all the stated regimes.

Write \(\operatorname{Mod}_n\) for \(n\)-modulus, defined by \(\inf_\rho\int\rho^n\) over nonnegative Borel densities whose line integral is at least \(1\) on every rectifiable curve in the indicated family. Write \(q=n/(n-1)\) and \(I_1\nu(y)=\int |y-z|^{1-n}d\nu(z)\). Use the fixed annulus \(A=\{1/3<|y|<2\}\) and its compact subannulus \(A_0=\{1/2\le|y|\le3/2\}\). If \(u,v\) are independently sampled with laws \(\nu,\omega\) supported in \(A_0\), there is a random polygonal connector \(\gamma\subset A\) from \(u\) to \(v\) with
\[
 \mathbb E\int_\gamma\rho\,ds
 \le C_n\int_A \rho(y)\big(1+I_1\nu(y)+I_1\omega(y)\big)dy       \tag{1}
\]
for all nonnegative Borel \(\rho\).

To prove (1), cover \(A_0\) by finitely many balls of radius \(r=1/100\) with centers in \(A_0\), assigning endpoint balls by a fixed ordering. Join each pair of centers by a fixed chain of centers in \(A_0\) at successive distance at most \(r\); the chain lengths are uniformly bounded since points in \(A_0\) can be joined by radial arcs and a unit-sphere arc of bounded total length. At each chain center choose an independent uniform point in its radius-\(r\) ball. Consecutive segments stay in the radius-\(2r\) ball around one chain center and hence in \(A\); the endpoint segments also stay inside \(A\). For fixed endpoint \(u\) and a uniform random point \(Z\) in one of the balls, change variables \(y=u+t(Z-u)\) to bound the expected segment integral by
\[
 C_n\int_A \rho(y)
       \int_{|y-u|/4}^1 t^{-n}dt\,dy
 \le C'_n\int_A \rho(y)|y-u|^{1-n}dy .
\]
Here endpoints lie in the fixed bounded annulus, and the balls have fixed volume. For intermediate segments, integrate the same bound against the uniform density of the other endpoint, obtaining \(C_n\int_A\rho\), because the kernel \(|\cdot|^{1-n}\) is locally integrable. Applying the terminal estimate unconditionally over \(u,v\) proves (1). In particular if every such connector has line integral at least one, Hölder gives
\[
 \int_A\rho^n\ge c_n(1+\|I_1\nu\|_{L^q(A)}+\|I_1\omega\|_{L^q(A)})^{-n}. \tag{2}
\]

## 2. Each annulus costs a divergent harmonic-scale amount

The exact Martio condition is that for every \(x\in E\) and **every nondegenerate continuum** \(K\) with \(x\in K\subset G\cup\{x\}\), the family of curves from \(K\) to \(E\) with interior in \(G\) has infinite modulus; see [Sugawa–Vuorinen–Zhang, Definitions 3.6 and 3.8](https://arxiv.org/pdf/2009.06465#page=12). Fix such \(x,K\). Let \(E_k(x)\) be the Cantor subset in the level-\((k+1)\) sibling of the child containing \(x\), inside the level-\(k\) interval of \(x\). Thus in the normalized coordinates \(y\mapsto (y-x)/\ell_k\) its radii lie between \(1-2\ell_{k+1}/\ell_k\) and \(1\), inside \(A_0\).

By connectedness, for every sufficiently large \(k\) the normalized \(K\) meets all spheres of radii \(s\in[3/4,5/4]\): it contains \(x\) and a point a fixed positive distance from \(x\), with the extended distance at infinity allowed. Choose a point on each radial slice measurably and take its law \(\omega\) for uniform \(s\). The choice is possible, for example by recursively choosing the first closed ball in a finite cover of the relevant compact subannulus with radii tending to zero whose intersection with all prior chosen balls still meets the fiber. Each choice is measurable because the radial image of a compact set is compact. Then \(\omega(B(z,u))\le 4u\) for any \(z,u>0\), since the selected radius must be in an interval of length at most \(2u\). This gives \(\|I_1\omega\|_{L^q(A)}\le C_n\): the part from distances \(\sim 2^{-j}\) has \(L^1(A)\) norm at most \(C2^{-j}\) by Tonelli and \(L^\infty\) norm at most \(C2^{(n-2)j}\) by the ball bound; interpolation yields \(L^q\) norm at most \(C2^{-j/n}\), summable. Distances larger than \(1/2\) cost a constant.

On the normalized sibling Cantor take the fair binary cylinder measure \(\nu\). Its relative-depth \(j\) cylinders have length \(r_j=\ell_{k+1+j}/\ell_k\) and mass \(2^{-j}\). Put \(g_i=\log(\ell_i/\ell_{i+1})=10+(i+1)^\alpha\). At distances between \(r_{j+1}\) and \(r_j\) the kernel \(|y-z|^{1-n}\) has \(L^q(\mathbb R^n)\) norm \((|\mathbb S^{n-1}|g_{k+1+j})^{1/q}\). Applied within one relative-depth \(j\) cylinder, convolution against the cylinder measure thus has \(L^q\) norm at most \(2^{-j}(|\mathbb S^{n-1}|g_{k+1+j})^{1/q}\) by Minkowski. For distinct cylinders these contributions have disjoint supports: the gap between the intervals is at least \((1-2e^{-10})r_{j-1}\), much greater than \(2r_j\). Summing their \(q\)-th powers gives norm at most \(C_n2^{-j/n}g_{k+1+j}^{1/q}\). Distances from \(r_0\) up to \(4\) cost \(C_n(1+g_k)^{1/q}\), and no larger distances occur on \(A\). Consequently
\[
 1+\|I_1\nu\|_{L^q(A)}
 \le C_n\left((1+g_k)^{1/q}+\sum_{j\ge0}2^{-j/n}g_{k+1+j}^{1/q}\right)
 \le C_{n,\alpha}(k+1)^{\alpha/q}.                              \tag{3}
\]

Now let \(\rho\) be an admissible density for the curves from \(K\) to \(E\) with interior in \(G\), extended by zero on \(E\). Every polygonal connector in (1), drawn from the selected points of \(K\) to \(E_k(x)\), has a prefix from \(K\) to the first hit of \(E\) in \(G\). This prefix is an admissible-family curve regardless of whether the connector would later pass through other pieces of \(E\). Its line integral is at least \(1\). Apply (2)–(3) with density \(\ell_k\rho(x+\ell_k y)\); its \(n\)-energy equals that on
\(A_k=x+\ell_k A\). Hence
\[
 \int_{A_k}\rho^n\ge c_{n,\alpha}(k+1)^{-\alpha(n-1)} .
\]
The \(A_k\) are disjoint since \(\ell_{k+1}/\ell_k<e^{-10}\). Summing over all sufficiently large \(k\) gives infinity for \(\alpha(n-1)\le1\). This works for every \(x,K\) with the exact continuum quantifiers. The equivalence to completeness and properness is [Sugawa–Vuorinen–Zhang, Theorem 1.1](https://arxiv.org/pdf/2009.06465#page=2).

## 3. The other side of the same family

For \(\alpha(n-1)>1\) and every \(x\in E\), take the continuum \(K=\{x+t e_2:0\le t\le1\}\), which meets \(E\) only at \(x\). The pieces \(E_k(x)\) for \(k\ge0\) partition \(E\setminus\{x\}\). The level-\((k+1)\) sibling interval lies inside a ball of radius \(\ell_{k+1}\) about its midpoint, while \(K\) is outside the concentric ball of radius \(\ell_k/4\); the latter follows from their first-coordinate separation. Each family of curves from \(K\) to \(E_k(x)\) therefore has modulus at most the concentric annular modulus
\[
 |\mathbb S^{n-1}|\big(\log(\ell_k/(4\ell_{k+1}))\big)^{1-n}
 \le C_n g_k^{1-n}.
\]
The single-point endpoint family at \(x\) has modulus zero: an arbitrarily small constant multiple of \(\mathbf 1_{|y-x|<1/4}/[|y-x|\log(1/|y-x|)]\) has arbitrarily small \(n\)-energy and divergent integral on every nonconstant rectifiable path arriving at \(x\). Countable subadditivity and \(\sum_k g_k^{1-n}<\infty\) make the full modulus finite for this \(K\). Thus the \(M\)-condition fails at every boundary point in this regime.

**Priority.** Classical positive-capacity sets of dimension zero alone are not enough: [Vuorinen’s Wallin-based Example 2.5(3)](https://projecteuclid.org/journals/arkiv-for-matematik/volume-18/issue-1-2/On-the-existence-of-angular-limits-of-n-dimensional-quasiconformal/10.1007/BF02384688.pdf#page=9) gives positive capacity density at the single accumulation point of a union of scaled zero-dimensional Cantor copies. The claim here concerns **every** boundary point against **every** approaching continuum, and the explicit threshold for one zero-dimensional family. [Rainio–Sugawa–Vuorinen (2024)](https://link.springer.com/article/10.1007/s12220-024-01599-5) addresses uniform perfectness and capacity bounds; uniform perfectness forces positive dimension and does not cover these examples. Targeted searches of the exact Problem 3.12 and subsequent Martio/completeness work did not find an answer with these quantifiers.
