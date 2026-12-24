# Bounded displacement forced by a model-set Riesz basis, in arbitrary internal dimension

A necessary condition for a specified class of spectra, not a construction of bases nor a criterion for unrestricted spectra. The hypothesis on facet directions requires no quantitative Diophantine bound.

## 1. Statement

Let $L\subset\mathbb R^d\times\mathbb R^m$ be a full lattice, $d,m\ge1$, such that both coordinate projections $p_1,p_2$ are injective on $L$ and have dense images. The same holds for the dual lattice $L^*$. Write $\ell=(x_\ell,y_\ell)\in L^*$. Let $S\subset\mathbb R^d$ be bounded, of positive measure, with $|\partial S|=0$. Let $W\subset\mathbb R^m$ be a bounded polytope of positive measure, allowing finite unions and arbitrary boundary conventions. It suffices that $\partial W$ be contained in finitely many affine hyperplanes. For a choice of their unit normals $\eta$ suppose
\[
 \eta\cdot p_2\lambda\ne0\quad(0\ne\lambda\in L). \tag{NR}
\]
For every fixed such lattice this holds for almost every rotation of a given $W$, since a countable union of null conditions is avoided; for $m=1$ it is automatic.

Set
\[
 \Lambda_W=\{p_1\lambda:\lambda\in L,\ p_2\lambda\in W\},\quad
 \Xi_t=\{y_\ell:\ell\in L^*,\ x_\ell\in S+t\},\quad
 \rho=|S|/\operatorname{covol}(L^*).
\]
Call $t$ nonsingular when $(\partial S+t)\cap p_1L^*=\varnothing$, a conull condition.

**Theorem.** If the exponentials of frequencies $\Lambda_W$ form a Riesz basis of $L^2(S)$, every nonsingular $\Xi_t$ admits a bijection of uniformly bounded displacement to $\rho^{-1/m}\mathbb Z^m$. The bound may depend on $S,W,L$ and the basis bounds but not on $t$. Also $\rho=|W|$ by the usual density equality.

**Weaker directional hypothesis.** On $\mathbb T=(\mathbb R^d\times\mathbb R^m)/L^*$ let $H_\eta$ be the closure of the line in direction $(0,\eta)$ and let $D_\eta\subseteq\mathbb R^d$ be the first projection of its linear tangent space. In place of (NR) it suffices that
\[
 \partial S\cap(z+D_\eta)\text{ have zero relative Lebesgue measure in }z+D_\eta
 \quad\text{for every }z,\eta. \tag{R}
\]
In dimension zero use counting measure. Indeed $H_\eta$ is a subtorus annihilated precisely by the characters $\lambda\in L$ with $\eta\cdot p_2\lambda=0$. Thus (NR) gives $D_\eta=\mathbb R^d$. For polyhedral $S$ it suffices that no $D_\eta$ be contained in a facet direction of $S$.

## 2. Uniform dual bases

Use [Grepstad–Lev, Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/1602.00495#page=6), exchanging factors and using the exchanged lattice $L^*$. For any one nonsingular $t_0$, the given basis is still a basis on $S+t_0$, hence $\Xi_{t_0}$ gives a Riesz basis on $L^2(W)$. The required boundary avoidance is precisely nonsingularity of $S+t_0$, not an assumption on $\partial W$. The model-set density in their §2.3 and critical density for Riesz bases give $|S|=|W|/\operatorname{covol}(L)$.

At $t_0+x_{\ell_0}$ the dual spectrum is just $\Xi_{t_0}+y_{\ell_0}$. Approximate any nonsingular $t$ by these parameters. On each bounded frequency region the labels eventually agree exactly with the labels for $t$, by local finiteness and nonsingularity. Synthesis inequalities pass on finite coefficient vectors. For frame bounds, with bounded parameters all frequencies lie in the projection of a fixed bounded first-coordinate strip. This projection is uniformly separated, since bounded differences of both coordinates give finitely many lattice differences and $p_2$ is injective. For smooth functions compactly supported in the interior of $W$, Fourier tails are thus uniformly small by rapid decay. Density and the upper synthesis bound give the frame inequality on all functions. Consequently the synthesis maps $T_t:\ell^2(J_t)\to L^2(W)$ with $J_t=\{\ell:x_\ell\in S+t\}$ are isomorphisms with common bounds
\[
 a\|c\|\le\|T_tc\|\le b\|c\|,\qquad 0<a\le b<\infty. \tag{1}
\]

First restrict parameters to a large closed box $Q$ containing zero and the first projection of a bounded fundamental parallelepiped of $L^*$. Use one ambient label set $J=\{\ell:x_\ell\in B\}$ with $B$ a fixed closed bounded box containing $S+Q$. Distances of labels are measured in the $y$ coordinates. Write $P_D$ for restriction to or orthogonal projection onto a set of labels $D$, with zero extension understood. The full Gram matrix $G$ on $\ell^2(J)$ has entries
\[
 G_{\ell k}=\int_W e^{2\pi i(y_k-y_\ell)\cdot v}\,dv.
\]
It is bounded even here: on a large fixed box $B'$ containing $W$ in its interior, synthesis $T$ on $J$ is bounded by comparison with a nonnegative smooth compactly supported majorant of $\mathbf1_{B'}$. The majorant's Gram matrix has rapid decay and bounded absolute row and column sums by separation. We use $G=T^*\mathbf1_W T$.

## 3. Uniform directional sparsity

For a closed set $C$ write $C_\delta$ for its closed $\delta$-neighbourhood. For every normal $\eta$ and $\theta>0$ there are $\delta>0$, $R_0<\infty$ such that
\[
 \#\{\ell\in L^*:x_\ell\in z+(\partial S)_\delta,\quad
 y_\ell\in v+[-R,R]\eta+B_{\eta^\perp}(0,1)\}\ \le\theta R
 \quad(R\ge R_0) \tag{2}
\]
uniformly in $z\in\mathbb R^d$, $v\in\mathbb R^m$. Here $B_{\eta^\perp}(0,1)$ denotes the unit ball of the indicated hyperplane.

Take continuous $0\le\varphi_\delta\le1$ equal to 1 on $(\partial S)_\delta$, zero outside $(\partial S)_{2\delta}$ and decreasing to $\mathbf1_{\partial S}$ as $\delta\downarrow0$ (use a linear ramp in the rescaled distance). Take nonnegative continuous compactly supported $\psi$ at least 1 on $[-1,1]\eta+B_{\eta^\perp}(0,1)$. Periodize:
\[
 F_\delta(z,v)=\sum_{\ell\in L^*}\varphi_\delta(x_\ell-z)\psi(y_\ell-v).
\]
This is continuous on $\mathbb T$. For fixed $\delta$, averages over length-$2(R+1)$ segments parallel to $(0,\eta)$ converge uniformly in starting point to the Haar average over its coset of $H_\eta$. Check this first on characters by integration (zero error on annihilating characters), then use uniform trigonometric approximation.

The coset Haar averages tend uniformly to zero as $\delta\downarrow0$. They are continuous decreasing functions of the base point. For pointwise convergence, lift using a bounded fundamental cell for the tangent plane of $H_\eta$ modulo its lattice. Only finitely many summands matter on each bounded lift. A first-coordinate boundary condition has zero measure in that plane by (R) and Fubini on the linear map onto $D_\eta$. Dominated convergence then Dini's theorem along a decreasing sequence of $\delta$'s give uniformity. Under (NR) the averages are simply $(\int\varphi_\delta)(\int\psi)/\operatorname{covol}(L^*)$.

Each label counted in (2) contributes at least 2 to the integral of $F_\delta(z,v+s\eta)$ over $-R-1\le s\le R+1$. Hence its count is at most $R+1$ times this normalized average. Choose $\delta$ first to make all Haar averages less than $\theta/4$, then $R_0\ge1$ to bound uniform averaging error by $\theta/4$. This proves (2).

For $t,s\in Q$ with $|t-s|<\delta$, put $E=J_t\triangle J_s$. Its first coordinates lie in $t+(\partial S)_\delta$. More generally for any fixed $D<\infty$, labels in $J$ within distance $D$ of $E$, written $E^{+D}$, have first coordinates in the union of the corresponding translates by $x_h$ for
\[
 h\in L^*,\qquad x_h\in B-B,\quad |y_h|\le D.
\]
This is a finite list depending only on $D$ and the fixed data. Applying (2) with $\theta$ divided by its size gives the same bound $\theta R$ on the count from $E^{+D}$ in every such tube for sufficiently close $t,s$ and all sufficiently large $R$, uniformly.

## 4. Anisotropic Schur estimate and finite propagation

Given $D<\infty$ and $\zeta>0$, there are a matrix $G'$ on $J$ of finite propagation with $\|G'\|\le\|T\|^2+1$, and $\delta>0$ such that
\[
 \|(G-G')P_{E^{+D}}\|<\zeta\qquad (t,s\in Q,\ |t-s|<\delta). \tag{3}
\]
Finite propagation means zero entries between labels farther apart than a common fixed width.

Smooth $\mathbf1_W$ by convolution with a nonnegative smooth approximate identity supported in the radius-$\epsilon$ ball. Write $h_\epsilon$ for the result, $0\le h_\epsilon\le1$, supported in $B'$ for $0<\epsilon$ small. The squared difference $|\mathbf1_W-h_\epsilon|^2$ is bounded by a sum, one term for each plane $\eta\cdot v=c$, of nonnegative smooth slab majorants
\[
 \Phi_{\eta,\epsilon}(v)=\phi((\eta\cdot v-c)/\epsilon)
 \chi(v-(\eta\cdot v)\eta).
\]
Take smooth compactly supported nonnegative $\phi,\chi$ at least 1 on $[-1,1]$ and the projection of $B'$ respectively, with the second factor 1 for $m=1$. Indeed the only nonzero difference is within $\epsilon$ of the boundary inside $B'$. By separating variables and rescaling the normal integral,
\[
 |\widehat\Phi_{\eta,\epsilon}(z)|
 \le C_N\epsilon(1+\epsilon|z\cdot\eta|+|z-(z\cdot\eta)\eta|)^{-N}. \tag{4}
\]

Put $F=E^{+D}$. In a row $\ell\in F$, sum (4) at $z=y_k-y_\ell$, $k\in F$. Partition $\mathbb R^m$ into boxes in the normal and orthogonal coordinates, indexed by $j\in\mathbb Z^m$, with normal intervals $\epsilon^{-1}[j_1,j_1+1)$ and tangential intervals of side $1/\sqrt m$ indexed analogously. Each box lies in a translate of the tube in (2) with $R=\epsilon^{-1}$, so its count is at most $\theta/\epsilon$ by §3 whenever $\epsilon^{-1}\ge R_0(D,\theta)$ and $|t-s|$ is sufficiently small. In that box (4) is at most $C'_N\epsilon(1+|j|)^{-N}$. Thus for $N>m$ the row sum is bounded by $C''\theta$, independently of $\epsilon,t,s$. The column estimate is identical. By Schur's test and slab majorization, for finitely supported $c$ on $F$,
\[
 \int_{B'}|\mathbf1_W-h_\epsilon|^2 |Tc|^2\le C\theta\|c\|^2 .
\]
When using a majorant integrate its full-space quadratic form on the finite exponential sum; no rapid decay of a box-truncated smooth function is assumed. Thus
\[
 \|(G-T^*h_\epsilon T)P_F\|\le\|T\|\sqrt{C\theta}
\]
by density. Choose $\theta$ small for the requested tolerance, then obtain $\delta,R_0$ from §3 for all the normals, and only then take $\epsilon$ small. At this now fixed $\epsilon$, $T^*h_\epsilon T$ has rapidly decaying entries. By separation and Schur truncate at a sufficiently large width with norm error smaller than both 1 and the remaining tolerance. This proves (3); a full operator norm approximation to $G$ is not claimed.

## 5. The differing-label isomorphism and two Hall inequalities

For nonsingular $t,s\in Q$ put $A=J_t\setminus J_s$ and $B_1=J_s\setminus J_t$. The coefficient transition $T_s^{-1}T_t$ has norm and inverse norm at most $b/a$ by (1), and acts as the identity on common labels. Passing to the quotients by the common coordinate subspaces gives an isomorphism
\[
 U_{st}=P_{B_1}(G_s)^{-1} P_{J_s}G|_{\ell^2(A)}
 :\ell^2(A)\longrightarrow\ell^2(B_1),
 \qquad G_s=P_{J_s}G|_{\ell^2(J_s)} .
\]
Indeed this is the Gram formula for the inverse of an invertible synthesis map followed by compression. The quotient norms are orthogonal-complement norms. Both bounds remain $b/a$.

There are $\delta_*>0$ and $R_*<\infty$ independent of the pair such that for $|s-t|<\delta_*$ this quotient map is approximable to error $<a/(2b)$ by a matrix of propagation at most $R_*$. First uniformly approximate $1/x$ on $[a^2,b^2]$ by a fixed polynomial with error less than $a/(4b(1+\|G\|))$. This leaves a finite linear combination of words in $G$ and coordinate projections beginning on inputs supported in $A\subset E$. Let $M\ge1$ bound the number of Gram factors per word, $C_0$ the sum of absolute coefficients, and $B_0=\max(1,\|G\|,\|T\|^2+1)$. Choose $\zeta$ with $(1+C_0)M B_0^{M-1}\zeta<a/(4b)$. Replace Gram factors **from the input side**. For the first use (3) at $D=0$, obtaining width $w_1$ and a closeness threshold. For the second use (3) at $D=w_1$, then $D=w_1+w_2$, and so on up to $M$ factors. At each step every input produced by the already replaced factors is supported in the corresponding expanded set, since the intervening projections do not enlarge support. Each replacement costs at most $B_0^{M-1}\zeta$ in that word before applying its coefficient. Take the minimum of the finitely many thresholds for $\delta_*$ and the sum of the widths for $R_*$. The total error is as claimed, so the resulting operator is bounded below by $a/(2b)$.

For every finite subset of $A$, injectivity on its coordinate span forces at least as many labels of $B_1$ within $R_*$ of that subset. Interchanging $s,t$ gives the reverse inequality (not an assertion that the approximant has a banded inverse). Add the common labels matched to themselves, disjoint from the differing output labels. In geometric notation with $F_R$ the closed $R$-neighbourhood of $F$,
\[
 \# F\le\#(\Xi_s\cap F_{R_*})\quad(F\subset\Xi_t\text{ finite}),\qquad
 \# F\le\#(\Xi_t\cap F_{R_*})\quad(F\subset\Xi_s\text{ finite}). \tag{5}
\]
The locally finite bipartite graph of allowed edges thus has injections along edges in both directions by finite Hall and compactness, so Cantor–Bernstein gives a bijection using only these edges.

Given any two nonsingular points in $Q$, join them by a segment in $Q$ divided into a fixed number of pieces greater than $3\operatorname{diam}(Q)/\delta_*$. Perturb interior subdivision points within $Q$ by less than $\delta_*/4$ to be nonsingular, possible by full measure. Compose the bijections on successive pieces. This gives (5) with a common larger radius $R_1$ for all nonsingular pairs in $Q$.

## 6. From uniform matching to lattice matching

Fix one nonsingular $t\in Q$. Let $(z,v)$ vary with normalized Lebesgue measure in the bounded fundamental parallelepiped of $L^*$ used in §2, and write $Y_{z,v}=\Xi_z-v$. Almost every $z$ is nonsingular in this sampling. Thus $\Xi_t$ is matched to $Y_{z,v}$ within $R=R_1+\sup|v|$ almost surely. For every bounded Borel region $U\subset\mathbb R^m$,
\[
 \mathbb E\,\#(Y_{z,v}\cap U)
 =\frac1{\operatorname{covol}(L^*)}
 \int_{\mathrm{fund.}}\sum_{\ell\in L^*}\mathbf1_S(x_\ell-z)\mathbf1_U(y_\ell-v)\,dz\,dv
 =\rho\,\operatorname{vol}(U)
\]
by unfolding. No measurable choice of the matchings is necessary.

Partition space into half-open fundamental cubes centered at the points of $Z=\rho^{-1/m}\mathbb Z^m$, of volume $1/\rho$ and diameter $h$. For any finite $F\subset\Xi_t$, (5) and averaging give
\[
 \#F\le \rho\,\operatorname{vol}(F_R)\le\#(Z\cap F_{R+h}),
\]
by counting all cubes meeting $F_R$. Conversely for finite $D\subset Z$, let $U_D$ be the union of their cubes. Then
\[
 \#D=\mathbb E\,\#(Y_{z,v}\cap U_D)\le\#(\Xi_t\cap D_{R+h})
\]
by the other half of (5). This gives both Hall inequalities against the lattice, hence a bijection with displacement bounded by $R+h$. Finally any nonsingular parameter in $\mathbb R^d$ can be placed in $Q$ by subtracting a first-coordinate projection from $L^*$, since these projections are dense. This translates the corresponding spectrum; the displacement bound to the same lattice increases by at most one cube diameter by rounding that translation modulo $Z$, independently of its size. This proves the theorem.

## 7. Comparison and limitations

This argument extends the nearby-translate approach of [the interval proof](riesz-simple-full.md), replacing its one-dimensional Hilbert-transform estimates by anisotropic smoothing. [Grepstad–Lev](https://arxiv.org/pdf/1602.00495#page=6) already give the model-set duality in arbitrary internal dimension, but their §10.1 necessity question concerns **simple** quasicrystals. Neither duality alone nor uniform density imply the bounded matching conclusion. [Haynes–Kelly–Weiss, Theorem 1.2](https://arxiv.org/pdf/1211.2606#page=3) give bounded-displacement theorems for almost every acting plane with specified sections, and non-BD results for residual exceptional parameters. Here the lattice can be exceptional: there is no Diophantine rate requirement, only the stated relative boundary condition and the basis hypothesis. [Etkind–Grepstad–Kolountzakis–Lev, Theorems 5.1 and 5.8](https://arxiv.org/pdf/2511.21148#page=17) distinguish the one-dimensional and higher-dimensional passage from BD to polytopal dissection. We make no such dissection claim from BD, no converse, and no necessity assertion if (R) fails. A targeted literature search did not identify this higher-rank Riesz-to-BD statement; priority is provisional.
