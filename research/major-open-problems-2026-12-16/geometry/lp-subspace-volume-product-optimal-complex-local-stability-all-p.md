# Optimal local volume-product stability at all complex Lp crosses

**Scope.** This is a local theorem about complex-linear subspaces of complex $L_p$, with volume and real-part Hermitian polarity on $\mathbb R^{2n}$. The proof also covers real subspaces; its new real scope is local stability for every fixed $p>2$. It does not assert global minimality for arbitrary complex $p$ or real $p>2$. The prior [R192](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md) is global in the real AIM range $1<p<2$; the [real optimal moduli](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/geometry/lp-subspace-volume-product-optimal-moduli.md) already give the entire real lower range (not counted again); the [real and complex global theorem near two](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/geometry/lp-subspace-volume-product-sharp-beyond-two.md) already provides their quantitative fixed-neighborhood-of-2 results. The new complex logarithmic seam is $p=4/3$, not the real $3/2$. Nearby results on individual volumes, [Lutwak–Yang–Zhang](https://math.nyu.edu/~yangd/papers/lp_subspaces.pdf) and [Li–Sun](https://www.mdpi.com/2075-1680/15/2/98), do not give local product deficits. Searches specifically for complex Lewis-position Mahler stability and the $4/3$ seam did not locate this result.

## 1. Statement

Let $\mathbb F=\mathbb R$ or $\mathbb C$, $d=\dim_\mathbb R\mathbb F$, $n\ge2$, and $1<p<\infty$, $p\ne2$, $q=p/(p-1)$. Write a subspace ball in Lewis position,
\[
 F(x)=\|x\|_K^p=\int|\langle u,x\rangle|^p\,d\sigma(u),\qquad \int uu^*\,d\sigma=I.
\]
Use probability $\sigma/n$ on the angular lines, distance $\min_{|\zeta|=1}|u-\zeta v|$ (sign in the real case), and let $\mathcal T_\psi$ be its least transport cost, with cost $\psi$(distance), to a uniform orthonormal cross of lines. Write $\Delta=|K||K^\circ|/(|B_{p,\mathbb F}^n||B_{q,\mathbb F}^n|)-1$. Put $r=p+d(p-1)$ and use the cost on $[0,4]$
\[
 \psi(s)=s^r\ \ (r<2),\qquad
 \psi(s)=s^2\log(100/s)\ \ (r=2),\qquad
 \psi(s)=s^2\ \ (r>2),
\]
with $\psi(0)=0$. Then in a sufficiently small Banach–Mazur neighborhood of $B_{p,\mathbb F}^n$,
\[
 c_{n,p}\,\mathcal T_\psi\le \Delta\le C_{n,p}\,\mathcal T_\psi . \tag{1}
\]
Banach–Mazur maps are $\mathbb F$-linear. In particular, with $b=d_{\rm BM}(K,B_{p,\mathbb F}^n)-1$, the optimal lower order in $b$ is $\psi(b^{1/p})$ for $p<2$, and $b$ for $p>2$. All constants are for fixed $n,p$. Equality locally holds only for linear copies of the reference ball.

## 2. Centering, polarity, and the directional score

Choose a minimizing cross for the squared-distance transport. Assign directions to a nearest axis $e_i$, and choose their representatives $\tilde u$ to have nonnegative real $i$-coordinate. Let $m_i$ be the cell masses, $\bar u_i$ their signed/phase-aligned means, and $S=\sum_i\int_{\mathrm{cell}\ i}|\tilde u-\bar u_i|^2d\sigma$. Work at small transport so every cell is nonempty. The same proof applies to a minimizing cross for $\psi$ whenever needed for an upper bound. In either case scattering to the chosen axes in squared distance is small. Isotropy gives
\[
 I-\sum_i m_i\bar u_i\bar u_i^*
   =\sum_i\int_{\mathrm{cell}\ i}(\tilde u-\bar u_i)(\tilde u-\bar u_i)^*d\sigma\ \succeq 0,
\]
with trace $S$. Thus the orthogonal/unitary polar factor of the matrix with columns $\sqrt{m_i}\bar u_i$ differs from it by $O(S)$; comparing column lengths gives $m_i=1+O(S)$ and the means differ from the new unit axes by $O(S)$. Moving to the new cross and rerouting the $O(S)$ mass discrepancy shows the squared transport is $O(S)$, while $S$ is bounded by the initial nearest-axis squared cost. Also
\[
 \mathcal T_\psi\ \le C\sum_i\int_{\mathrm{cell}\ i}\psi(|\tilde u-\bar u_i|)\,d\sigma + C S . \tag{2}
\]
Here use the doubling of $\psi$, $\psi(O(S))=O(S)$, and reroute directly at bounded cost. Conversely the mean-cost sum in (2) is bounded by $C\mathcal T_\psi$ if the initially selected cross minimizes $\psi$: the nearest-axis cost is at most that transport and comparing with the original axis uses convexity and Jensen for $\psi$.

Take the near-identity change $x\mapsto T x$ so that $T^*\bar u_i=m_i^{-1/p}e_i=:a_i$. For the transformed norm write $a=T^*\tilde u=a_i+B$ on the $i$th cell. Here the cell mean of $B$ vanishes and $\sum\int |B|^2\asymp S$. We record two elementary geometric comparisons. First,
\[
  \sum_i\int |B_{\hat i}|^2\asymp S,\qquad
  |B|\le C|B_{\hat i}|+C S_i,\qquad
  S_i=\int_{\mathrm{cell}\ i}|\tilde u-\bar u_i|^2d\sigma. \tag{3}
\]
Indeed $|B_{\hat i}|$ is comparable to the distance of $\tilde u$ from the line of $\bar u_i$ by the bounded linear change. The unit representative $v_i=\bar u_i/|\bar u_i|$ has its $i$-coordinate positive real and bounded below; any $\tilde u$ in the cell has $i$-coordinate at least $1/\sqrt n$. If $\zeta$ minimizes $|\tilde u-\zeta v_i|$, then $|1-\zeta|(v_i)_i\le2|\tilde u_i-\zeta(v_i)_i|$ because both aligned coordinates are nonnegative real. Thus ordinary distance to $v_i$ is bounded by projective distance; $1-|\bar u_i|=O(S_i)$. This proves the pointwise bound, and the integrated bound with no additive term follows from the least-squares property of the mean. Second, for two actual directions in the cell their ordinary difference is comparable to the difference after projecting $T^*(\tilde u-\tilde u')$ off coordinate $i$, and remains so after any additional sufficiently small linear change. Before changes use the fact that their real $i$-coordinate difference is the difference of the squared norms of the other coordinates, divided by the sum of their $i$ coordinates, so it is bounded by a constant times their transverse difference. If one direction is artificially replaced by the mean, the same comparison allows an additive $C S_i$ by using $v_i$ instead.

Put $\Phi=F(T\cdot)/p$, $\Phi_0=\sum |x_i|^p/p$, $G=\Phi^*$ and $G_0=\Phi_0^*$. Their exponential integrals, divided by the reference integrals, give the two relative volumes. Write $R=\Phi-\Phi_0=\sum_i\int r_i(B,x)d\sigma$ where
\[
 r_i(B,x)=\bigl(|z+w|^p-|z|^p-p\operatorname{Re}\langle j_p(z),w\rangle\bigr)/p,
 \quad z=\langle a_i,x\rangle,\quad w=\langle B,x\rangle.
\]
The real inner product is used in this scalar Taylor remainder and $j_s(z)=|z|^{s-2}z$. In particular $R\ge0$. For $p<2$,
\[
 0\le r_i\le C\min(|B|^p|x|^p,\ |B|^2|x|^2|x_i|^{p-2}), \tag{4}
\]
by Hölder continuity of $j_p$ and ordinary Taylor off the small-coordinate strip. For $p>2$ the upper bound is $C|B|^2|x|^p$ since the directions are bounded.

Let $X_i$ have iid $\mathbb F$ densities proportional to $e^{-|x|^p/p}$, let $Y_i$ have iid densities proportional to $e^{-|y|^q/q}$, and let $\Xi=j_q(Y)$ coordinatewise. The full directional first-variation score is
\[
 L(a)=p^{-1}\big(E|\langle a,\Xi\rangle|^p-E|\langle a,X\rangle|^p\big).
\]
It vanishes exactly on the coordinate axes and is strictly positive elsewhere. To prove this, $|X_i|^p$ and $|\Xi_i|^p=|Y_i|^q$ are gamma variables with the same mean $d$, of shapes $d/p$ and $d/q$. The normalized variable of smaller shape is a strict mean-preserving spread of that of larger shape: if $0<\alpha<\beta$, multiply a unit-rate $\Gamma(\beta)$ variable by an independent $\operatorname{Beta}(\alpha,\beta-\alpha)$ variable to obtain $\Gamma(\alpha)$, and rescale to common mean; conditional expectation is the larger-shape normalized variable. For fixed $s>0$ the function of $z=t^p$ given by $m_s(t)=E_{\omega}|s+t\omega|^p$ ($\omega$ uniform on the real unit sphere of $\mathbb F$) is strictly concave for $p>2$, strictly convex for $p<2$. Indeed the divergence theorem gives
\[
 m_s'(t)/t^{p-1}=\frac{p(p+d-2)}{|\mathbb S^{d-1}|}\int_{B_1}|s/t+w|^{p-2}\,dw.
\]
No singular point mass enters the Laplacian since $p+d-2>0$. By slicing two Euclidean balls into line intervals, their overlap decreases with center separation, strictly for some open interval of radii for any two distinct separations. Layer cake therefore makes this last integral strictly increasing in $s/t$ for $p>2$ and strictly decreasing for $p<2$. Replace independent coordinates one by one and apply strict conditional Jensen (the remaining sum is nonzero a.s. when there is another nonzero coefficient). This proves the claim. Moreover $E_\Xi r_i(B,\Xi)-E_X r_i(B,X)=L(a_i+B)$: the baseline and the linear terms cancel by symmetry and equality of the one-coordinate pth moments.

## 3. Uniform quadratic lower bound, including below the critical index

For $y$ put $x^0=j_q(y)$ and let $x^*$ optimize $G(y)$. The exact gap is
\[
 \delta(y)=G_0(y)-G(y)=D_{\Phi_0}(x^*,x^0)+R(x^*)\in[0,R(x^0)] .
\]
On the good band $\mathcal G_\eta=\{x:\min_i |x_i|\ge\eta |x|\}$ one has
\[
 0\le R(x^0)-\delta(y)\le C_\eta S^2 |x^0|^p
 \quad(x^0\in\mathcal G_\eta), \tag{5}
\]
for sufficiently small $S$ at each fixed $\eta$. Indeed $\sup_{|x|=1}R(x)=O(S^{\min(1,p/2)})$ by (4) and Jensen, so scalar Bregman losses force $|x_i^*-x_i^0|<\eta|x^0|/2$ uniformly there. The base Bregman loss on this segment bounds $c_\eta |x^0|^{p-2}|x^*-x^0|^2$. The gradient of $R$ throughout the segment is bounded by $C_\eta S |x^0|^{p-1}$: subtract the canceled linear Taylor term in the direction $B$ from the gradient, use its second derivative when $|B|$ is smaller than a fixed multiple of $\eta$, and use the bounded gradient times the mass $O_\eta(S)$ of the other directions. Thus maximizing the upper bound $R(x^0)-R(x^*)-D_{\Phi_0}(x^*,x^0)$ over the displacement gives (5). The relative primal loss is $\mathbb E_X R+o(S)$ by (4), integrability of $|x_i|^{p-2}$ and the uniform small norm bound. The polar excess is $o(1)$ as $S\to0$, and is at least $\mathbb E[\delta(Y)1_{\mathcal G_\eta}(\Xi)]$. Hence
\[
 \Delta\ge \sum_i\int L_{\eta,i}(B)\,d\sigma-o_\eta(S),\qquad
 L_{\eta,i}(B)=E[r_i(B,\Xi)1_{\mathcal G_\eta}]-E r_i(B,X). \tag{6}
\]

Here is the quantitative positivity needed in (6). The transverse quadratic coefficient of $L_{\eta,i}$ at $B=0$ is $(p+d-2)|a_i|^{p-2}/(2d)$ times
\[
 E[|\Xi_i|^{p-2}|\Xi_j|^2 1_{\mathcal G_\eta}]-E|X_i|^{p-2}E|X_j|^2 \quad(j\ne i).
\]
This follows by differentiating $|z|^p/p$ twice and averaging phases; mixed parallel-transverse terms vanish by sign/phase symmetry, and the parallel coefficients tend to zero as $\eta\downarrow0$, since the underlying pth moments agree. If the dual transverse moment is finite (equivalently $r>2$), the difference in the display tends to a strictly positive limit: both moments increase under the Gamma comparison, using the convex powers $(p-2)/p<0,2/p>1$ when $p<2$, and the strictly concave powers $(p-2)/p,2/p\in(0,1)$ when $p>2$. If $r\le2$ it tends to $+\infty$, since the $\Xi_i$ radial density near zero is comparable to $s^{d(p-1)-1}$. These expansions are uniform for $a_i=m_i^{-1/p}e_i$ in its fixed compact magnitude range: on the good band use ordinary Taylor, while for the full primal integral use (4) and dominated convergence (or the $p>2$ bounded Hessian). In particular $L(a)\ge c\,\min_j|P_{\ne j}a|^2$ on the fixed bounded annulus containing all transformed directions. Near any axis this follows from the positive transverse Taylor coefficient with $B$ purely transverse, using $L\ge L_{\eta,i}$ at a fixed small band cutoff; away from all axes use compactness and strict positivity.

Choose an initial $\eta_0$ retaining a positive transverse coefficient and making the loss on the parallel coefficient as small as desired. For all $|B|\le \rho_*$, with $\rho_*>0$ then chosen small, $L_{\eta_0,i}(B)\ge c_0|B_{\hat i}|^2-\epsilon_0|B|^2$. For $|B|\ge\rho_*$, (3) and small $S$ give $|B_{\hat i}|\ge c\rho_*$. Also the $i$ coordinate of $a=T^*\tilde u$ is bounded away from zero from the original nearest-axis assignment and $T$ near identity; thus $\min_j |P_{\ne j}a|\ge c|B_{\hat i}|$. Consequently the full score has a fixed positive lower multiple of $|B_{\hat i}|^2$ there. Enlarge the good band by lowering $\eta\le\eta_0$ to retain half that lower bound uniformly on the compact set of such moderate $B$: lost expectations are uniformly bounded by $C E[|\Xi|^p1_{\mathcal G_\eta^c}]\to0$. For small $B$ the truncation can only improve as $\eta$ decreases, by nonnegativity of $r_i$. First taking the parallel loss $\epsilon_0$ sufficiently small in comparison with (3), then the cutoffs as just described, gives $\sum\int L_{\eta,i}\ge cS$. Therefore $\Delta\ge cS$. When $r>2$, the domination (4) in the full dual reference law shows the omitted-band error in (5) is $o(S)$ after sending $\eta\downarrow0$; expanding both exponential integrals yields also the uniform exact first variation $\Delta=\int L(T^*\tilde u)d\sigma+o(S)$.

## 4. The singular lower modulus by sampling pairs

It remains to upgrade $\Delta\ge cS$ when $r\le2$ (hence $1<p<2$). Within each centered cell set $B'=B\,1_{|B|\le\rho_0}$ for a fixed sufficiently small $\rho_0>0$. The lost $\psi$-cost of outliers is $O(S)$ (all sizes bounded and $\rho_0$ fixed), and the sum of norms of the unnormalized means of $B'$ is $O(S)$. Replacing $B$ by $B'$ decreases the nonnegative Taylor remainder pointwise. Consequently $\Phi\ge (1-CS)\Phi_{\rm tr}$ where $\Phi_{\rm tr}=\sum_i\int|\langle a_i+B',x\rangle|^p/p\,d\sigma$; the only additional linear Taylor terms have total magnitude at most $CS |x|^p$, and $\Phi_{\rm tr}\ge c|x|^p$ since all retained deviations are uniformly small. By conjugation this costs only $O(S)$ in the reference integrated gap. In the $i$th cell independently sample two copies of $m_i^{1/p}B'$ under its normalized law, say $W_i,W'_i$. The average of the resulting pair potentials
\[
 \frac1{2p}\sum_i(|x_i+\langle W_i,x\rangle|^p+|x_i+\langle W_i',x\rangle|^p)
\]
is $\Phi_{\rm tr}$. Conjugate gaps are concave in the potential (the conjugate is a supremum of affine functions of it). Thus the integrated gap for $\Phi_{\rm tr}$ dominates the averaged integrated gaps of the pairs.

For a sampled potential remove its center by $z=A x$, where the $i$th coordinate of $Ax$ is $x_i+\frac12\langle W_i+W'_i,x\rangle$. Write its conjugate as $\widetilde G(A^{-*}y)$ with centered split coefficients $\zeta_i$, the rows $\frac12(W_i-W'_i)^*$ multiplied by $A^{-1}$. The expected change in the integrated reference term $G_0(y)-G_0(A^{-*}y)$ has absolute value $O(S)$, by the Taylor formula (here $q>2$), $E(A-I)=O(S)$ and $E\|A-I\|^2=O(S)$. The remaining nonnegative integrated gap dominates $c\int(G_0-\widetilde G)(y)e^{-C G_0(y)}dy$ by the near-identity Jacobian and reference norm comparison. The centered potential is above the potential keeping any single split, hence its gap dominates the average of these single-split gaps.

For clarity, a single centered split of axis $i$ with small total coefficient $\zeta$ and transverse size $\rho=|\zeta_{\hat i}|$ contributes at least $c\psi(\rho)$ to this last integral. Fix $x^0_{\hat i}$ in a bounded region of uniform positive reference measure where $|\langle\zeta_{\hat i},x^0_{\hat i}\rangle|\ge c\rho$. Such regions exist uniformly by compactness of the unit transverse directions and positive densities. Choose the half of phases/signs of $x_i^0$ making the two contributions to $\langle\zeta,x^0\rangle$ have nonnegative real cross term; put $b=|x_i^0|\ge \rho$, and restrict $b$ above by a small fixed constant. Then $s=|\langle\zeta,x^0\rangle|\ge c\rho$ and $s\le C b$. The gap is the minimum over $x$ of the base Bregman loss plus the split remainder. The latter is at least $c|\langle\zeta,x\rangle|^2(|x_i|+|\langle\zeta,x\rangle|)^{p-2}$ by the scalar/vector Hessian bound. The optimizer is uniformly bounded in this calculation by coercivity. If its $i$th displacement exceeds a small fixed multiple of $s$, the $i$th Bregman term is at least $c s^2 b^{p-2}$. If the other displacement exceeds a small multiple of $s/\rho$, their Bregman term is at least $c s^2/\rho^2\ge c s^2 b^{p-2}$. Otherwise the shifted linear form still has magnitude at least $s/2$ and the split remainder gives this same lower bound. Integrate $c\rho^2 b^{p-2}$ against the radial dual measure comparable to $b^{d(p-1)-1}db$ on this range. Use just $[\rho,2\rho]$ when $r<2$, and $[\rho,b_0]$ when $r=2$. This gives the stated $\psi(\rho)$.

Finally, by the two-direction phase comparison in §2 even after $A^{-1}$, the transverse split sizes control the corresponding total pair differences, up to $C S_i$ when a truncation used the artificial center. Doubling and $\psi(C S_i)=O(S_i)$ absorb that additive error. Replacing the pair of truncated draws by the original pair costs at most $O(S)$ in expected $\psi$-cost. By Jensen with one member of the pair averaged, the resulting pair costs bound the mean-cost sum in (2) from below up to constants. Thus $\Delta\ge c\mathcal T_\psi-CS$: the polar integrated gap gives this estimate since the full primal loss is $O(S)$ and the polar excess is bounded. Combine with $\Delta\ge cS$ to obtain the desired lower bound in (1). For $r>2$ that earlier quadratic bound already suffices.

The upper bound in (1) follows directly from (4) and evaluating the dual optimum at $x^0$: split the radial integral at $|x_i|=|B|\,|x_{\hat i}|$ and use the same radial power in the upper bound. This gives $\mathbb E_\Xi r_i\le C\psi(|B|)$, with the same estimate under an exponential weight made weaker by a fixed constant. Indeed below the split one integrates $|B|^p|x_{\hat i}|^p$, and above it the power $b^{r-3}$ if $p<2$; for $p>2$ the global ordinary quadratic bound suffices. The small uniform norm difference bounds the exponential remainder using this weaker weight. The primal does not increase by Jensen, and the mean-cost estimate at a $\psi$-minimizing frame finishes.

## 5. Body locality and Banach–Mazur sharpness

Transport-small locality applies to every Lewis law of a Banach–Mazur-near body. First any representation of a linear copy $\sum|\langle v_i,x\rangle|^p$ has support on the $n$ lines of the independent $v_i$. For $p>2$ evaluate the Hessian at a dual-basis point at which only the $i$th coordinate form is nonzero; its kernel consists of directions killed by $v_i$, and positivity forces every representing direction not orthogonal to that point to be parallel to $v_i$. For $p<2$ take a generic $x\in v_i^\perp$ on none of the other hyperplanes. Centered differences in a direction $z$, divided by $\varepsilon^p$, converge by dominated convergence to $\int_{u\perp x}|\langle u,z\rangle|^p d\sigma(u)$, using the uniform Hölder bound from (4); the reference value is $|\langle v_i,z\rangle|^p$. Testing $z\in v_i^\perp$ gives just that line with its required mass. The lines account for the entire reference norm, so no mass remains. Isotropy forces an orthonormal cross in both cases. Finally take a convergent subsequence of Lewis measures, using mass $n$ and the uniform Euclidean norm comparison; the Banach–Mazur comparison maps are uniformly conditioned after scaling and admit an invertible limit. Any limiting Lewis law is therefore a cross. This proves the asserted locality and equality.

For $p<2$, (4) and the affine centering give $b\le C\int |B|^p\,d\sigma$, so convexity of $z\mapsto\psi(z^{1/p})$ gives the lower modulus in $b$ (the large fixed 100 ensures convexity in the log case). For $p>2$, the uniform quadratic remainder gives $b\le CS$. Matching examples in either field split just the first axis into the two forms $x_1\pm\varepsilon x_2$ with equal weights and retain the other coordinate forms. Their near-cross transport cost is $O(\psi(\varepsilon))$, since the diagonal Lewis normalization of the two-plane is $I+O(\varepsilon^2)$ by the implicit function theorem. Their distances are $\asymp\varepsilon^p$ for $p<2$ and $\asymp\varepsilon^2$ for $p>2$, as follows. A putatively closer sequence of linear comparison maps approaches, along a subsequence, an isometry of $\ell_p^n$, which is a signed/phase permutation: it preserves the union of coordinate hyperplanes detected by the non-$C^2$ locus for $p<2$, by Hessian nullity for $p>2$. Normalize the map near $I$ and make its diagonals positive real by phase rotations. The derivative of the norm power in such a matrix direction is $p\sum_i |x_i|^{p-2}\operatorname{Re}\bar x_i(Hx)_i$, injective after this normalization: test axes for diagonals and vary relative phase and ratio on coordinate planes to separate off-diagonal entries. Finite evaluations away from the zero-coordinate hyperplanes retain injectivity. For $p<2$ those evaluations change by $O(\varepsilon^2)$, forcing $A-I=o(\varepsilon^p)$ if $b=o(\varepsilon^p)$, contradicted at $e_2$. For $p>2$ they give $A-I=O(\varepsilon^2)$, and if $b=o(\varepsilon^2)$ the second-order split variation would be a derivative in a limiting matrix direction. It vanishes on the axes but is strictly positive for real $x_1x_2\ne0$ in their two-plane, and is even under each real sign reversal there. The derivative with zero diagonal has zero sign-average in that plane, a contradiction. This proves sharpness.
