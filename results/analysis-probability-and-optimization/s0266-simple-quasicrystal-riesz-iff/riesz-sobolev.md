# A positive Sobolev small-divisor condition for model-set Riesz spectra

This strengthens the individual small-divisor estimate for two regular windows to an $\ell^2$ statement with a positive power gain. It requires neither a quantitative Diophantine hypothesis nor directional nonresonance, including for polytopes with resonant walls. It is a necessary condition, not a bounded-displacement criterion.

## 1. Statement

Use the lattice, projections, Fourier convention and notation of [the Fourier–Bohr note](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/simple-spectrum/riesz-fourier-bohr.md), §3. In particular $L\subset\mathbb R^d\times\mathbb R^m$ is a full lattice with both projections injective and dense. Let $S,W$ be bounded sets of positive volume. Assume that each boundary is covered by finitely many bounded pieces of Lipschitz graphs in possibly different orthogonal coordinates. This holds, for instance, for bounded Lipschitz domains, finite unions of polytopes and convex bodies. Any convention at the boundary is allowed.

If $\Lambda_W=\{a:(a,b)\in L,\ b\in W\}$ is an exponential Riesz spectrum of $S$, there is a $t>0$ such that
\[
 \sum_{\substack{(a,b)\in L\\0<|b|\le1}}
 (1+|a|)^{2t}\frac{|\widehat{\mathbf1_S}(a)|^2}{|b|^2}<\infty. \tag{1}
\]
The same holds exchanging the two spaces, windows and the lattice with its exchanged dual. Here and below a dual assertion uses [Grepstad–Lev, Corollary 3.2](https://arxiv.org/pdf/1602.00495#page=6), translating the new internal window to a nonsingular parameter; a translate does not change Fourier moduli. One can decrease $t$ for a common exponent.

## 2. Uniform off-diagonal decay between dyadic shells

Fix any separated family $A\subseteq\mathbb R^d$. Let $T$ be exponential synthesis on $S$ and $G=T^*T$ on $\ell^2(A)$. On every fixed ball the analogous synthesis and analysis have a common bound depending only on that ball and the separation: majorize the indicator by a nonnegative smooth compactly supported function and apply the Schur test to the rapidly decreasing Gram kernel. Use dyadic shells
\[
 A_0=\{|a|<2\}\cap A,\qquad A_j=\{2^j\le |a|<2^{j+1}\}\cap A \quad(j\ge1)
\]
with projections $P_j$. We claim
\[
 \|P_jGP_k\|\le C2^{-|j-k|/2}. \tag{2}
\]

Let $M\ge N\ge1$. For $f=\sum_{a\in A,\ |a|\le N} c_a e_a$ a finite sum, the ball estimates on a suitably large fixed ball $B$ give
\[
 \|f\|_{L^2(B)}+N^{-1}\|\nabla f\|_{L^2(B)}\le C\|c\|_2 .
\]
For $U_\epsilon=\{x:\operatorname{dist}(x,\partial S)\le\epsilon\}$, $0<\epsilon\le1$, we have
\[
 \|f\|_{L^2(U_\epsilon)}^2\le C\epsilon N\|c\|_2^2. \tag{3}
\]
Indeed in a bounded cylinder covering the unit neighborhood of each graph piece, every vertical line meets its $\epsilon$-neighborhood in a set of length at most $C\epsilon$: all contributing graph points project within $\epsilon$ of the same base point. Along the fixed vertical interval $I$ of the cylinder use
$\sup_I |f|^2\le |I|^{-1}\int_I|f|^2+2\int_I|f|\,|\partial_{\rm vert}f|$.
Integrate over the base, use Cauchy–Schwarz, and sum the finitely many bounds. Take $B$ large enough to contain all cylinders. In dimension one the identical estimate uses the finitely many boundary points.

Set $\epsilon=M^{-1}$ and $p=\mathbf1_S*\psi_\epsilon$ with a nonnegative smooth unit-mass mollifier supported in the $\epsilon$-ball. The error $\mathbf1_S-p$ and $\nabla p$ are supported up to null sets in $U_\epsilon$, with respective suprema at most $1$ and $C/\epsilon$. By (3),
\[
 \|(\mathbf1_S-p)f\|_2\le C\sqrt{N/M}\|c\|_2,\qquad
 \|\nabla(pf)\|_2\le C(N+\sqrt{MN})\|c\|_2 .
\]
All products are supported in $B$. Sampling the Fourier transform of the error by the ball analysis bound, and sampling each component of $\nabla(pf)$ with the same bound, gives
\[
 \left(\sum_{\mu\in A,\ |\mu|\ge M}
    |\widehat{\mathbf1_S f}(\mu)|^2\right)^{1/2}
 \le C\sqrt{N/M}\,\|c\|_2 .
\]
Here the gradient bound gains $1/(2\pi M)$ in the indicated region. This proves (2) for $j>k$ with $M=2^j,\ N=2^{k+1}$. Reverse by self-adjointness and use boundedness on the diagonal.

## 3. Weighted tails of all dual vectors at zero

Use the separated strip
\[
 A=\{a:(a,b)\in L,\ b\in (W-W)\cup\overline{B(0,1)}\}.
\]
Separation follows by discreteness of $L$, injectivity of its first projection and boundedness of the second coordinates. For regular $u\in W$ let $E_u$ be coordinate projection onto $\Lambda_{W-u}\subseteq A$. On its range the compression $G_u=E_u G E_u$ has a uniform positive lower bound $\alpha$ by §3 of the Fourier–Bohr note. Its inverse applied to the unit coordinate vector $\delta_0$ gives coefficients $c_u$ (zero elsewhere) of the dual basis vector $h_u=T c_u$ at zero. Thus $(\widehat h_u(a))_{a\in A}=G c_u$.

For $s\in(0,1/2)$ and $J\ge1$ let $D_J$ act by $2^{s\min(j,J)}$ on $A_j$. By (2) and the scalar Schur bound on block norms,
\[
 \|D_J G D_J^{-1}-G\|
 \le 2C\sum_{r\ge1}2^{-r/2}(2^{sr}-1).
\]
The bound tends to zero with $s\downarrow0$, uniformly in $J$. Choose $s>0$ making it smaller than $\alpha/2$. Since $D_J$ commutes with $E_u$, the conjugated compression on its range is then invertible with norm of its inverse at most $2/\alpha$. The weight of $\delta_0$ is one. Consequently $\|D_J c_u\|_2$ and then $\|D_J G c_u\|_2$ are uniformly bounded. Let $J\to\infty$:
\[
 \sup_{u\in W\ {\rm regular}}
 \sum_{a\in A}(1+|a|)^{2s}|\widehat h_u(a)|^2<\infty. \tag{4}
\]

## 4. Counting very small internal scales, including Liouville lattices

For a given $j\ge0$, only $O(1+j)$ of the dyadic bands $2^{-k-1}<|b|\le2^{-k}$, $k\ge0$, can contain lattice pairs with $a\in A_j$. There are finitely many such pairs by boundedness. Take the largest residue class of occupied indices modulo three, and one lattice vector from each of its $q$ occupied bands. In order of decreasing size, their nonzero internal projections decrease in norm by a factor at least four at each step. The $2^q$ subset sums have distinct internal projections: the first differing vector dominates the sum of all smaller norms. The sums belong to $L$ in a ball of radius $O(q 2^j)$, containing at most $C(1+q2^j)^{d+m}$ lattice points. Taking logarithms and absorbing the $O(\log(1+q))$ term gives $q=O(1+j)$. This bounds the total number of occupied bands by $3q$. No lower bound on the smallest nonzero projection was used.

## 5. Summing the normalized Fourier coefficients

By (5)–(6) of the Fourier–Bohr note,
\[
 \operatorname{covol}(L)\,\widehat{\mathbf1_S}(a)
 =\int_{W\setminus(W-b)}\widehat h_u(a)\,du,\qquad (a,b)\in L\setminus\{0\}. \tag{5}
\]
If $\delta/2<|b|\le\delta\le1$ the domain of integration lies in
$V_\delta=\{u\in W:\operatorname{dist}(u,\partial W)\le\delta\}$,
whose measure is $O(\delta)$ by the graph bound. Cauchy–Schwarz in (5) thus gives
\[
 \sum_{\substack{(a,b)\in L,\ a\in A_j\\\delta/2<|b|\le\delta}}
 \frac{|\widehat{\mathbf1_S}(a)|^2}{|b|^2}
 \le \frac{C}{\delta}\int_{V_\delta}
   \sum_{a\in A_j}|\widehat h_u(a)|^2\,du
 \le C 2^{-2sj}
\]
by (4). Combine with §4 and sum $\sum_j(1+j)2^{-2(s-t)j}$ for any $0<t<s$. This proves (1).

## 6. An equivalent low-frequency content via toral divergence

For a smooth compactly supported $\psi$ on $\mathbb R^m$ of integral one, periodize $\mathbf1_S(x)\psi(y)$ by $L^*$ on $\mathbb R^{d+m}/L^*$ and subtract its Haar mean to obtain $F$. Then there exists a vector field $V\in H^t$ on that torus with $\operatorname{div}_y V=F$ distributionally. In fact the nonconstant coefficients of $F$ are $\widehat{\mathbf1_S}(a)\widehat\psi(b)/\operatorname{covol}(L^*)$ for $(a,b)\in L$. Use
$\widehat V(a,b)=b\widehat F(a,b)/(2\pi i |b|^2)$
and zero constant coefficient. For $|b|\le1$ the Sobolev summability is (1). For $|b|>1$ partition into unit internal cubes; the corresponding $a$-sets are uniformly separated. Adjoining $0$ to such a set need not preserve uniform separation; instead apply the smoothing-and-sampling argument of §2 with $f=1$, $N=1$, and the indicated separated target set to see that
$\sum_a(1+|a|)^{2t}|\widehat{\mathbf1_S}(a)|^2\le C_t$
uniformly per cube for $t<1/2$. The missing high internal frequencies are then summable by rapid decay of $\widehat\psi$. Conversely a solution with this regularity implies (1) near $b=0$ since $\widehat\psi(0)=1$; the same uniform separated sampling covers the compact annulus up to $|b|=1$. Positive Sobolev order does not mean bounded coefficients in physical space and no $L^\infty$ transfer is asserted.


## Comparison with earlier work

[Grepstad–Lev](https://arxiv.org/abs/1602.00495) relate simple model-set Riesz spectra to bounded-remainder sets; [Kozma–Lev](https://doi.org/10.1007/s00041-011-9172-7) analyze interval-window spectra using BMO discrepancy. Those settings are precedents for divisor conditions. The proof here obtains positive Sobolev order for Lipschitz windows in arbitrary physical and internal ranks from Riesz bounds, without directional nonresonance. Priority of the precise estimate is provisional.
