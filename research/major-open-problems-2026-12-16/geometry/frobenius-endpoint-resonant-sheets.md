# The finite-size Frobenius edge is a sum over rational two-planes

Research draft, December 18, 2026. This is the fixed endpoint-ratio companion to [the intermediate moving tail](frobenius-exact-moving-tail.md). At the endpoint the leading coefficient depends on the sampling region and is carried by arithmetic sheets, not by ambient Lebesgue measure. Both files belong to the same Frobenius project.

Fix \(d\ge2\), let \(A=(a_1,\ldots,a_d,m)\) be uniform among primitive positive integer tuples in \(T\mathcal D\), where \(\mathcal D\subset\mathbb R_{\ge0}^{d+1}\) is bounded Jordan measurable of positive volume. Put \(P=(m\prod_i a_i)^{1/d}\), write \(G\) for the classical Frobenius number (convention \(-1\) if all nonnegative integers are generated), and let \(G_+=G+m+\sum_i a_i\). Let \(D_d=\{u\in\mathbb R_{\ge0}^d:\sum_i u_i\le1\}\) and define
\[
 \operatorname{wid}(w)=\max(0,w_1,\ldots,w_d)-\min(0,w_1,\ldots,w_d).
\]
All measures below use the positive orthant in the ambient coordinates \(x=(x_1,\ldots,x_d,z)\), and \(p(x)=(z\prod_i x_i)^{1/d}\).

For each **unoriented ordinary primitive** vector \(v\in\mathbb Z^d\setminus\{0\}\) choose a sign and a unimodular \(U_v\in GL_d(\mathbb Z)\) with \(U_vv=e_1\). For each integer \(j\ge1\) and \(k\in\mathbb Z^{d-1}\) with \(\gcd(j,k_1,\ldots,k_{d-1})=1\), use the sheet
\[
       x=L_{v,j,k}(s,z)
          =\big(sv+(z/j)U_v^{-1}(0,k),\,z\big), \qquad s\in\mathbb R,\quad z>0 .
\]
On it use the measure \(ds\,dz/(j\zeta(2))\) in these coordinates. These measures do not depend on the choices of \(U_v\) and sign: changing the unimodular complement gives a bijection on the allowed \(k\), and changes \(s\) by a shear with determinant one in absolute value. Define the mark
\[
       \mathcal W_{v,j}(x)=
       \frac{z}{j p(x)\operatorname{wid}((v_i/x_i)_{i=1}^d)}.
\]
Assume each preimage \(L_{v,j,k}^{-1}(\mathcal D)\) is Jordan measurable on compact subregions of \(L_{v,j,k}^{-1}((0,\infty)^{d+1})\); precisely, its boundary **relative to the latter open set** has two-dimensional measure zero. Bounded convex regions, boxes, and bounded semialgebraic regions satisfy this condition. A set need not be transverse in the ambient boundary sense: a convex face can lie in a sheet, as long as the restriction as a subset of the sheet is regular.

**Theorem.** If \(R_T/T^{1-1/d}\to r\in(0,\infty)\), then
\[
 \begin{split}
 T^{d-1}\mathbb P(G/P>R_T)&\longrightarrow \mathcal C_{\mathcal D}(r),\\
 T^{d-1}\mathbb P(G_+/P>R_T)&\longrightarrow \mathcal C_{\mathcal D}(r),
 \end{split}                                                               \tag{1}
\]
where the (finite, possibly zero) coefficient is
\[
 \boxed{\displaystyle
 \mathcal C_{\mathcal D}(r)=
 \frac{\zeta(d+1)}{|\mathcal D|\zeta(2)}
 \sum_{\substack{v\ {\rm primitive}\\ \bmod\ \pm}}
 \sum_{j\ge1}\frac1j
 \sum_{\substack{k\in\mathbb Z^{d-1}\\\gcd(j,k)=1}}
 \int_{\mathbb R}\!\int_0^\infty
 \mathbf1\{x=L_{v,j,k}(s,z)\in\mathcal D\cap(0,\infty)^{d+1},
            \ \mathcal W_{v,j}(x)>r\}\, dz\,ds .}                            \tag{2}
\]
On compact positive-coordinate restrictions only finitely many terms contribute for a fixed \(r>0\). The theorem also gives convergence of the marked endpoint sample \(x=A/T,\mathcal W\) under \(T^{-2}\) times counting, tested on bounded continuous functions restricted to the endpoint event, to the specified sheet measures. In particular, if \(\mathcal C_{\mathcal D}(r)>0\), the conditional gap profile on \(G/P>R_T\) again tends weakly in probability to \((1-t)\mathbf1_{0<t<1}\,dt\) in the normalization \(G^{-1}\sum_{h\notin\langle A\rangle}\delta_{h/G}\). As \(r\downarrow0\), these generally region-dependent coefficients recover the universal law:
\[
          \mathcal C_{\mathcal D}(r)\sim\frac{d+1}{2\zeta(d)}r^{-d}.          \tag{3}
\]
Without relative regularity, even bounded ambient Jordan-measurable regions compactly inside the positive orthant can make the scaled probability in (1) fail to converge; see [the counterexample companion](frobenius-endpoint-jordan-nonconvergence.md).

The prior [Strömbergsson 2012, (1.10) and Theorems 2–3](https://arxiv.org/pdf/1104.0108#page=3) poses uniform two-parameter control, proves the coefficient for the iterated limit, and gives uniform order under the comparisons in that work. The [moving-tail companion](frobenius-exact-moving-tail.md) treats \(1\ll R_T\ll T^{1-1/d}\) for Jordan regions, not (1). [Ustinov 2010, pp. 1025 and 1044](https://doi.org/10.1070/IM2010v074n05ABEH002514) is an important fixed-scale effective precursor; Strömbergsson discusses its limitation for moving thresholds on his p. 4. Targeted searches found no matching fixed endpoint-ratio sheet law.

## 1. Exact primitive vectors on a prescribed line

For a primitive tuple \(A\), put
\[
 \Lambda(A)=\{u\in\mathbb Z^d: a_{1:d}\cdot u=0\bmod m\},\quad
 L=P^{-1}\operatorname{diag}(a_i)\Lambda(A),\quad
 \mathcal M=m\mathbb Z^d+\mathbb Z a_{1:d}.
\]
The unimodular lattice \(L\) has dual vectors \(y=(P/m)\operatorname{diag}(a_i)^{-1}b\), \(b\in\mathcal M\). This preserves lattice primitivity, not ordinary primitivity.

Fix \(v,U=U_v\) as above and write \(c=U a_{1:d}\). Set
\(h=\gcd(m,c_2,\ldots,c_d)\). A congruence multiple \(tc\bmod m\) is on the first-coordinate axis iff \(t\) is a multiple of \(m/h\); the first coordinate then generates all multiples of \(m/h\bmod m\), since primitivity of \(A\) gives \(\gcd(c_1,h)=1\). Therefore the positive generator of the intersection of \(\mathcal M\) with the line \(\mathbb R v\) is \((m/h)v\). This is exactly the unique unsigned primitive lattice vector on that line. Consequently \(b=j v\) is primitive in \(\mathcal M\) if and only if
\[
       m=j\ell,\quad c=(c_1,\ell k),\quad
       \gcd(j,k)=1,\quad \gcd(c_1,\ell)=1 .                                  \tag{4}
\]
Indeed the equality \(\gcd(m,c_2,\ldots,c_d)=\ell\) is exactly \(\gcd(j,k)=1\). Conversely the two gcd conditions ensure that \(\gcd(m,c_1,\ldots,c_d)=1\), with primes dividing \(\ell\) excluded by \(c_1\), and any prime dividing \(j\) but not \(\ell\) excluded by \(k\). No extra coprimality with \(j\) on \(c_1\) is required.

For fixed \(v,j,k\), (4) puts \(x\) on the sheet in (2) with \(s=c_1/T,\ z=j\ell/T\). A Jordan region in the \((s,z)\) plane, bounded and away from \(z=0\), is sampled by the coprime pair \(c_1,\ell\) with limiting density \(1/(j\zeta(2))\) after dividing by \(T^2\). For completeness, Möbius inversion on their gcd gives for each fixed divisor \(b\) a grid with mesh \(b/T,jb/T\). Its contribution tends to \(1/(jb^2)\) times planar Lebesgue measure. Since \(c_1,\ell=O(T)\) and \(0<\ell\), the grid count for \(b>B\) (including \(c_1=0\) if present) is \(O(T^2/b^2)\) or zero, uniformly. Summing the convergent tail and then \(B\to\infty\) yields the claimed \(1/(j\zeta(2))\). The same proof applies to continuous tests and to cutoffs with boundary of measure zero in sheet coordinates.

## 2. A single width is asymptotically exact, uniformly on comparable data

The covering identity from [Marklof, Theorem 9](https://arxiv.org/pdf/0902.3557) is \(G_+/P=\rho_{D_d}(L)\). For \(b=jv\) and its dual \(y\),
\[
     \frac{1}{\operatorname{wid}(y)}
                   =T^{1-1/d}\mathcal W_{v,j}(x).                           \tag{5}
\]
The lower bound by inverse width follows from the projection of \(L\) onto the circle of layers normal to \(y\). For the upper bound, write \(\lambda_2(L^*)\) for the second Euclidean successive minimum. For a shortest \(y\), the width and transverse erosion argument of [intermediate tail, §3](frobenius-exact-moving-tail.md) gives
\[
     1/\operatorname{wid}(y)\le \rho_{D_d}(L)
          \le 1/\operatorname{wid}(y)+C_d/\lambda_2(L^*) .                   \tag{6}
\]
Indeed \(L\cap y^\perp\) has transverse dual the projection of \(L^*\); lift and reduce along \(y\) to see its first minimum at least \(\sqrt3\,\lambda_2(L^*)/2\). Its Euclidean covering radius is then \(O_d(1/\lambda_2(L^*))\) by transference. A fixed inscribed ball in \(D_d\) yields (6) by ensuring enough transverse margin in every layer. The same argument gives a \(W_\infty\) error \(O_d(1/(\rho_{D_d}(L)\lambda_2(L^*)))\) from the uniform law for the normalized torus distance; see the same section for the direct two-sided distribution comparison.

Fix a bounded data range with every coordinate of \(x\) at least \(\eta>0\). Transference with a fixed ball in \(D_d\) implies that if \(\rho_{D_d}(L)>r'T^{1-1/d}\) with fixed \(r'>0\), then a shortest dual vector is of length \(O_{r',d}(T^{-1+1/d})\). Thus its integer \(b\) is bounded by a constant depending on the comparable range. Conversely, any vector with \(\mathcal W_{v,j}(x)>r'\) has bounded \(b\) in that range, since the simplex width is equivalent to Euclidean norm. There are finitely many such \(v,j\) and then finitely many \(k\) by (4) and comparability. The following strong exclusion applies uniformly: for \(b,b'\in\mathcal M\),
\[
                          b_i b_\ell'-b_\ell b_i'\equiv0\bmod m
                           \qquad(1\le i,\ell\le d).
\]
This is immediate from their residues being scalar multiples of the same vector. Thus if \(b\) is bounded and \(b'\) is independent of \(b\), one nonzero determinant forces \(|b'|\gg T\) on the comparable range. In particular, the primitive vector attached to a bounded \(b\) is necessarily the shortest vector in its two-sign pair and every vector of length no larger is parallel to it for large \(T\); another primitive parallel vector can only be its negative. It follows that \(\lambda_2(L^*)\gg T^{1/d}\). Equations (5)–(6) now show that the scaled \(\rho_{D_d}(L)/T^{1-1/d}\) differs from the unique bounded-\(b\) mark by \(O(T^{-1})\). The scaled difference between \(G/P\) and \(G_+/P\) is \(O(T^{-1})\) as well, by comparability.

On each sheet the mark is homogeneous of degree \(1-1/d>0\). For each ratio \(s/z\) in the positive orthant there is therefore at most one radial value \(z\) at which the mark equals \(r\). Hence every threshold surface has sheet measure zero, by Fubini in \((s/z,z)\). These facts and §1 prove (1)–(2) on comparable restrictions. In particular no double counting of the two signs or of distinct normals survives. The sample primitive count in the full region has leading term \(T^{d+1}|\mathcal D|/\zeta(d+1)\), explaining that normalization in (2). The same proof gives the asserted joint convergence with \(x\) and the mark.

## 3. The coordinate boundary does not carry an additional endpoint contribution

Use the sorted-coordinate dyadic argument of [uniform upper theorem, §§2–4](frobenius-uniform-product-tail-conjecture.md) and [intermediate tail, §4](frobenius-exact-moving-tail.md). The index of the largest coordinate may change here, which is harmless because \(P\) and \(G_+\) are symmetric. On \(\min a_i\le\eta T\) at scale \(R_T\asymp T^{1-1/d}\), the plane-spanning part of that count is
\[
           O_{r,\mathcal D,d}\!\big(T^2\eta(1+\log(1/\eta))^{d-2}\big).
\]
This is exactly its bin-summed small-coordinate gain: the short-normal witnesses whose coordinate-pair lattice spans the plane have the bounds in §4 of the latter paper without its separate proportional contribution. These estimates do not require \(R_T/T^{1-1/d}\to0\).

The proportional part admits a different endpoint estimate. With \(m\) largest, a short-vector witness of a tail tuple satisfies
\[
                              |b_i|\le C_d\,m a_i/(R_T P).
\]
If the coordinate pairs lie on a line, then \(b=(u/h)a_{1:d}\) with \(h=\gcd(a_1,\ldots,a_d)\) and \(u\in\mathbb Z\setminus\{0\}\). Hence
\[
             h\ge c_d R_T\,m^{1/d-1}(\textstyle\prod_i a_i)^{1/d}.
\]
Since \(m=O_{\mathcal D}(T)\) and \(R_T\ge (r/2)T^{1-1/d}\), this gives
\(\prod_i(a_i/h)\le C_{r,\mathcal D,d}\). There are only finitely many primitive integer patterns \(a_{1:d}/h\); and if a label is at most \(\eta T\), then \(h\le\min_i a_i\le\eta T\), because \(m\) is largest. For each of those patterns there are \(O(\eta T)\) choices of \(h\) and \(O(T)\) choices of \(m\). Thus the entire proportional contribution is only \(O_{r,\mathcal D,d}(\eta T^2)\), the missing endpoint estimate. The same bound applies to \(G/P\) because \(G\le G_+\).

Consequently the comparable-restriction result passes to all of \(\mathcal D\) by monotone convergence of the positive sheet terms and the uniform relative-small error just established. The sum in (2) is finite by the uniform order upper bound, or by the same dyadic estimate without a small-coordinate restriction. It also bounds loss when testing bounded continuous functions of the tuple and the mark. For (3), take any sequence \(r_j\downarrow0\), and choose \(T_j\to\infty\) so large that the fixed-\(r_j\) convergence in (1) has additive error \(o(r_j^{-d})\) and \(R_j=r_jT_j^{1-1/d}\to\infty\). The already proved intermediate moving theorem then gives
\[
 T_j^{d-1}\mathbb P(G/P>R_j)\sim (d+1)r_j^{-d}/(2\zeta(d)).
\]
Since the sequence \(r_j\) was arbitrary, this proves (3).

To verify the optional gap shape, first work on comparable tuples satisfying the endpoint event. Then \(\rho_{D_d}(L)\gg T^{1-1/d}\) and \(\lambda_2(L^*)\gg T^{1/d}\) by §2, so the normalized torus distance law has \(W_\infty\) error \(O(T^{-1})\) from the uniform law. The gap survival profile follows exactly as in [the intermediate tail, §4](frobenius-exact-moving-tail.md): the torus distance is the Apéry value of a uniform residue plus independent uniform cell coordinates, and bounded-Lipschitz progression-and-cell approximation at scale \(G\) costs \(O((m+\sum_i a_i)/G)=O(T^{-1})\). The cell normalization and all gap measures are finite; convergence is weak, not TV. If the coefficient in (2) is positive, the small-coordinate fraction under the event tends to zero as \(\eta\downarrow0\), proving the conditional statement.
