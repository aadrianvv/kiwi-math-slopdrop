# Kuperberg's filled-join maximum: products of planar bodies and balls, in every dimension

AI-generated research draft. It has not been peer reviewed.

**Source question.** G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, [arXiv:math/0610904](https://arxiv.org/abs/math/0610904), GAFA 18 (2008), §5.1, p. 9 (C_n is the cube): "In light of the Mahler conjecture, we conjecture that $K^\diamond$ has the most volume when $K=C_n$. (We do not even know this when $n=2$.)"

**Verdict: PARTIAL.** The conjecture is **not** decided here for any $n\ge3$. It is proved for the following class of bodies in every dimension.

**Theorem 1.** Let $\mathcal S$ be the smallest class of centrally symmetric convex bodies that contains all symmetric convex bodies in $\mathbb R^1$ and $\mathbb R^2$ and all ellipsoids of all dimensions, and is closed under linear isomorphisms, polarity, Cartesian products and $\ell_1$-sums. If $K\in\mathcal S$ has dimension $n$, then
$$|K^\diamond|\le \frac{4^n}{n!}=|C_n^\diamond| .$$

**Theorem 2.** For every symmetric convex body $L\subset\mathbb R^2$, with $P=|L||L^\circ|$ and $M=\int_{\partial L}\frac{\nu\nu^\top}{h_L(\nu)}\,d\ell$ ($\nu$ the outer unit normal, $h_L$ the support function):
$$P\le\det M\le16,\qquad 2P+\det M\le 32 .$$
Since $3|L^\diamond|=P+\det M$, Theorem 2 contains Kuperberg's case $n=2$, $|L^\diamond|\le8$ (average $\det M\le16$ and $2P+\det M\le32$).

**Not claimed.** The conjecture for a general body in $\mathbb R^n$, $n\ge3$ (not even for unconditional bodies in $\mathbb R^3$); the equality cases in Theorem 1. STATUS.md lists the numerical evidence and the failed routes.

**Credits.** The definition, the conjecture, and the sharp lower bound for $|K^\diamond|$ used in §4 are Kuperberg's. The planar identity $3|L^\diamond|=P+\det M$ and the vertex slide of §4 come from the earlier draft `research/kuperberg-planar-filled-join/PROOF.md` in this repository; everything used from it is re-derived below. The bound $\det M\le16$ is the planar case of a known inequality of Lutwak, Yang and Zhang (*A new ellipsoid associated with convex bodies*, Duke Math. J. 104 (2000)); a short proof is included.

## 0. Definitions

$K=-K\subset\mathbb R^n$ is a convex body, $\|\cdot\|_K$ its gauge, $\phi_K=\frac12\|\cdot\|_K^2$, and
$$K^\pm=\{(x,y)\in K\times K^\circ: x\cdot y=\pm1\},\qquad K^\diamond=\{\lambda u+\mu v:\ u\in K^+,\,v\in K^-,\ \lambda,\mu\ge0,\ \lambda+\mu\le1\}.$$
$K$ is called *regular* if $\partial K$ is $C^2$ with positive curvature; then $\phi_K$ is $C^1$, it is $C^2$ off $0$, and $H_K=D^2\phi_K$ is positive definite and $0$-homogeneous off $0$. Regular symmetric bodies are dense, and $K_j\to K$ implies $K_j^\circ\to K^\circ$ (Hausdorff distance).

**0.1. Continuity.** *$K\mapsto|K^\diamond|$ is continuous.* Given $(p,q)$ let $X$ minimise the coercive convex function $\phi_K(X)+\phi_K(X-p)-q\cdot X$, and put $Z=X-p$. By the subgradient sum rule there are $y\in\partial\phi_K(X)$, $w\in\partial\phi_K(Z)$ with $y+w=q$. As $y\in\partial\phi_K(X)$ means $\|y\|_{K^\circ}=\|X\|_K$ and $y\cdot X=\|X\|_K^2$, we get $(p,q)=(X,y)+(-Z,w)=\lambda u+\mu v$ with $\lambda=\|X\|_K$, $\mu=\|Z\|_K$, $u\in K^+$, $v\in K^-$. Conversely each representation $(p,q)=\lambda u+\mu v$ gives a minimiser in this way. If $X,X'$ are two minimisers, the midpoint shows that $\|\cdot\|_K^2$ is affine on $[X,X']$ and on $[X-p,X'-p]$, and strict convexity of $r\mapsto r^2$ gives $\|X\|=\|X'\|$, $\|X-p\|=\|X'-p\|$. So $N_K(p,q):=\lambda+\mu$ is well defined, $1$-homogeneous and positive off $0$, and $K^\diamond=\{N_K\le1\}$. If $K_j\to K$ and $(p_j,q_j)\to(p,q)$, the minimisers stay bounded and every limit point is a minimiser for $K$, so $N_{K_j}(p_j,q_j)\to N_K(p,q)$. Thus $N_{K_j}\to N_K$ uniformly on the unit sphere $S$, and $|K^\diamond|=\frac1{2n}\int_S N_K^{-2n}$ converges. $\square$

**0.2. Volume formula.** *For regular $K$,*
$$|K^\diamond|=\binom{2n}{n}^{-1}\int_K\int_K\det\big(H_K(X)+H_K(Z)\big)\,dX\,dZ. \tag{0.1}$$
By 0.1 the map $F(X,Z)=(X-Z,\nabla\phi_K(X)+\nabla\phi_K(Z))$ is a bijection of $\mathbb R^{2n}$ (the minimised function is now strictly convex and differentiable), and $F$ maps $\{\|X\|+\|Z\|\le1\}$ onto $K^\diamond$. Off the null sets $\{X=0\}$, $\{Z=0\}$, whose images are $n$-dimensional graphs, $F$ is $C^1$ with Jacobian $\det\begin{pmatrix}I&-I\\H(X)&H(Z)\end{pmatrix}=\det(H(X)+H(Z))>0$. So $|K^\diamond|=\int_{\|X\|+\|Z\|\le1}\det(H(X)+H(Z))$. The integrand is $0$-homogeneous in $X$ and in $Z$ separately. In gauge-polar coordinates its integral over $\{\|X\|+\|Z\|\le1\}$ is $n^2\int_{r+s\le1}r^{n-1}s^{n-1}drds=\frac{n^2(n-1)!^2}{(2n)!}=\binom{2n}n^{-1}$ times its integral over $K\times K$. $\square$

## 1. The polynomial $t_K$

For regular $K$ define $T_0(K),\dots,T_n(K)$ and $t_0,\dots,t_n$ by
$$\int_K\int_K\det\big(zH_K(X)+H_K(Z)\big)dXdZ=\sum_{k=0}^nT_k(K)z^k,\qquad t_k(K)=k!\,(n-k)!\,T_k(K),\qquad t_K(z)=\sum_k t_k(K)z^k .$$

**Lemma 1.** *(a) $T_k$, hence $t_K$, extends continuously to all symmetric convex bodies; $t_k\ge0$; $t_k=t_{n-k}$; $t_K$ is invariant under linear maps.*
*(b) $\displaystyle |K^\diamond|=\frac{n!}{(2n)!}\sum_{k=0}^n\binom nk t_k(K)$.*
*(c) $t_{K^\circ}=t_K$.*
*(d) $t_{K_1\oplus_1K_2}=t_{K_1}t_{K_2}$ and $t_{K_1\times K_2}=t_{K_1}t_{K_2}$.*

*Proof.* For a matrix $A$ and $I,J\subset[n]$ with $|I|=|J|=k$ let $A_{IJ}$ be the minor. By Laplace expansion
$$\det(zA+B)=\sum_k z^k\sum_{|I|=|J|=k}\varepsilon_{IJ}\,A_{IJ}\,B_{I^cJ^c},\qquad \varepsilon_{IJ}=\pm1. \tag{1.1}$$
So $T_k=\sum_{I,J}\varepsilon_{IJ}W_{IJ}W_{I^cJ^c}$ with $W_{IJ}(K)=\int_K(H_K)_{IJ}\,dx$.

We use one classical fact (weak continuity of Hessian minors): for a finite convex function $\psi$ on $\mathbb R^n$ the minors $(D^2\psi)_{IJ}$ are defined as signed Radon measures, agree with the pointwise minors if $\psi\in C^2$, and depend weakly continuously on $\psi$ under locally uniform convergence. For $k=n$ this is Alexandrov's theorem on the Monge–Ampère measure ($\det D^2\psi(E)=|\partial\psi(E)|$). For the other minors: for a positive semidefinite constant matrix $S$, $\det(D^2\psi+S)$ is the Monge–Ampère measure of $\psi+\frac12x^\top Sx$, and by (1.1) its part of degree $n-k$ in $S$ is $\sum\varepsilon_{IJ}(D^2\psi)_{IJ}S_{I^cJ^c}$. These linear functionals determine the matrix of $k$-minors of a symmetric matrix. Indeed let $U_k$ be the span of the $k$-th compounds of symmetric matrices; by Cauchy–Binet and the spectral theorem it is spanned by the $GL_n$-orbit of the compound of $\mathrm{diag}(1,\dots,1,0,\dots,0)$ ($k$ ones), a highest weight vector, so it is an irreducible $GL_n$-module. The pairing $U_k\times U_{n-k}\to\mathbb R$ given by (1.1) is equivariant up to the character $\det^2$ and nonzero, hence nondegenerate.

*Gauge form.* Let $\psi=\|\cdot\|_K$ and $A_{IJ}(K)=\int_{\mathbb R^n}e^{-\psi}\,d(D^2\psi)_{IJ}$. We claim
$$A_{IJ}(K)=(n-k)!\;W_{IJ}(K)\quad(|I|=|J|=k),\qquad K\text{ regular}. \tag{1.2}$$
The measure $m=(D^2\psi)_{IJ}$ satisfies $m(rE)=r^{n-k}m(E)$, since $D^2\psi$ is $(-1)$-homogeneous. Hence $\int e^{-\psi}dm=\Gamma(n-k+1)\,m(K)$ for $k<n$, and there is no atom at $0$. For $k=n$ the measure is $|K^\circ|\delta_0$, because $\partial\psi(0)=K^\circ$ and $\partial\psi(\mathbb R^n\setminus0)\subset\partial K^\circ$ is null; also $W_{[n][n]}=|\nabla\phi_K(K)|=|K^\circ|$, so (1.2) holds. For $k<n$ we must show $m(K)=W_{IJ}$. Up to sign, $(D^2f)_{IJ}dx=g_f^*\omega$, where $g_f(x)=(x,\nabla f(x))$ and $\omega$ is a constant-coefficient $n$-form on $\mathbb R^n_x\times\mathbb R^n_y$ with $n-k$ factors $dx$ and $k$ factors $dy$. Let $E=\sum x_i\partial_{x_i}$ and $\eta=\frac1{n-k}\iota_E\omega$. Then $d\eta=\frac1{n-k}\mathcal L_E\omega=\omega$. By Stokes, $\int_{K\setminus\delta K}g_f^*\omega=\int_{\partial K}g_f^*\eta-\int_{\delta\partial K}g_f^*\eta$ for $f=\psi,\phi_K$ (approximate $f$ near the shell by smooth functions in $C^2$). On $\partial K$ we have $\nabla\psi=\nabla\phi_K$, so the two outer terms agree. The inner terms are $O(\delta^{n-k})$ for $\psi$ and $O(\delta^{n})$ for $\phi_K$, so they vanish as $\delta\to0$. This proves (1.2).

If $K_j\to K$ then $\|\cdot\|_{K_j}\to\|\cdot\|_K$ locally uniformly, and the total variation of $(D^2\psi_j)_{IJ}$ on balls of radius $r$ is $O(r^{n-k})$ uniformly in $j$ (bounded near the unit ball by the weakly convergent positive measures $\det(D^2\psi_j+\dots)$, then use homogeneity). As $e^{-\psi_j}$ decays exponentially and uniformly, $A_{IJ}(K_j)\to A_{IJ}(K)$. So $A_{IJ}$, $W_{IJ}$ and $T_k$ extend continuously, and by (1.1), (1.2)
$$t_k(K)=\sum_{|I|=|J|=k}\varepsilon_{IJ}A_{IJ}(K)A_{I^cJ^c}(K) \tag{1.3}$$
for every $K$: the factors $(n-k)!$ and $k!$ from (1.2) are exactly those in the definition of $t_k$.

(a) Nonnegativity: the coefficients of $\det(zA+B)$ are nonnegative for $A,B\ge0$. Symmetry: exchange $X$ and $Z$. Linear maps: $H_{SK}(Sx)=S^{-\top}H_K(x)S^{-1}$, and the two Jacobians cancel the two determinants.

(b) Put $z=1$ in the definition and use (0.1): $|K^\diamond|=\frac{n!^2}{(2n)!}\sum_k\frac{t_k}{k!(n-k)!}$ for regular $K$; both sides are continuous.

(c) Let $K$ be regular. Then $y=\nabla\phi_K(x)$ maps $K$ to $K^\circ$ and $H_{K^\circ}(y)=H_K(x)^{-1}$. So
$$\iint_{K^\circ\times K^\circ}\det(zH_{K^\circ}(y)+H_{K^\circ}(w))\,dydw=\iint_{K\times K}\det\big(H_x(zH_x^{-1}+H_z^{-1})H_z\big)dxdz=\iint_{K\times K}\det(zH_z+H_x)\,dxdz .$$

(d) The gauge of $K_1\oplus_1K_2$ is $\psi(x_1,x_2)=\psi_1(x_1)+\psi_2(x_2)$. For convex $C^2$ functions, $D^2\psi$ is block diagonal, so a minor of $D^2\psi$ is the product of a minor of $D^2\psi_1$ and one of $D^2\psi_2$ if the row and column sets have equal sizes in each block, and is $0$ otherwise. By weak continuity this holds, with product measures, for all finite convex $\psi_1,\psi_2$. The weight $e^{-\psi}$ is also a product. Thus (1.3) says that $t_{K_1\oplus_1K_2}(z)$ is obtained by integrating the formal product of $\det(zD^2\psi_1(X_1)+D^2\psi_1(Z_1))$ and $\det(zD^2\psi_2(X_2)+D^2\psi_2(Z_2))$, i.e. it equals $t_{K_1}(z)t_{K_2}(z)$. The Cartesian case follows from (c) and $(K_1\times K_2)^\circ=K_1^\circ\oplus_1K_2^\circ$. $\square$

**Examples.**
- $n=1$: $\psi=|x|/a$ gives $t=4(1+z)$. By (d), $t_{C_n}=4^n(1+z)^n$, the same for every Hanner polytope, and (b) with $\sum_k\binom nk^2=\binom{2n}n$ gives $|C_n^\diamond|=4^n/n!$.
- Ball $B^n$: $H=I$, $T_k=\binom nk\omega_n^2$, so $t_k=n!\,\omega_n^2$ for every $k$, where $\omega_n=|B^n|$.
- $n=2$: $T_0=T_2=P$. In $\det(A+B)$ the mixed term is $\operatorname{tr}(\operatorname{cof}(A)B)$, so $T_1=\operatorname{tr}(\operatorname{cof}(M)M)=2\det M$ with $M=\int_LH$; and $\int_LD^2\phi=\int_{\partial L}\nabla\phi\otimes\nu\,d\ell=\int_{\partial L}\frac{\nu\nu^\top}{h_L}d\ell$, since $\nabla\phi=\nu/h_L(\nu)$ on $\partial L$. (Both sides are continuous in $L$: the surface area measure is weakly continuous.) Hence
$$t_L(z)=2P+2\det M\,z+2Pz^2,\qquad 3|L^\diamond|=P+\det M. \tag{1.4}$$

## 2. The class of good bodies

Call a sequence $u_0,\dots,u_n$ *SU* if it is nonnegative, $u_k=u_{n-k}$, and it is nondecreasing for $k\le n/2$. Such a sequence is a nonnegative combination of indicators of centred intervals $\{k:|k-n/2|\le r\}$. The product of two polynomials with SU coefficients has SU coefficients (check it for two centred intervals). Call $K\subset\mathbb R^n$ **good** if

1. $(t_k(K))$ is SU;
2. for every $r$: $\displaystyle\sum_{|k-n/2|\le r}t_k(K)\le4^n\sum_{|k-n/2|\le r}\binom nk$.

By the remark on intervals, 2 is equivalent to $\sum_kt_k(K)u_k\le4^n\sum_k\binom nku_k$ for all SU $u$.

**Proposition 3.** *(i) If $K$ is good then $|K^\diamond|\le4^n/n!$. (ii) Goodness is preserved by linear maps, polarity, products and $\ell_1$-sums.*

*Proof.* (i) $u_k=\binom nk$ is SU, so by Lemma 1(b) $|K^\diamond|\le\frac{n!}{(2n)!}4^n\binom{2n}n=\frac{4^n}{n!}$.
(ii) Linear maps and polarity: Lemma 1(a),(c). Let $K_1,K_2$ be good of dimensions $n_1,n_2$, $n=n_1+n_2$. The product polynomial $t=t_{K_1}t_{K_2}$ is SU. For SU $u$ of length $n+1$ write $\langle t_{K_1}t_{K_2},u\rangle=\langle t_{K_1},u'\rangle$ with $u'_i=\sum_jt_j(K_2)u_{i+j}=\sum_jt_{n_2-j}(K_2)u_{i+j}$. This is the coefficient of index $i+n_2$ in the product of the polynomials with coefficients $t(K_2)$ (degree $n_2$) and $u$ (degree $n$). That product is SU with centre $(n+n_2)/2$, and $i+n_2$ is the centre exactly for $i=n_1/2$. So $u'$ is SU. Hence $\langle t_{K_1}t_{K_2},u\rangle\le4^{n_1}\langle(1+z)^{n_1}t_{K_2},u\rangle$. The same step with $K_2$ in the first place and the SU polynomial $(1+z)^{n_1}$ in the second gives $\le4^{n}\langle(1+z)^{n},u\rangle$. $\square$

**Balls are good.** $t_k=n!\omega_n^2$ is constant, so 1 holds. The binomials decrease away from the centre, so the average of $4^n\binom nk$ over a centred interval is at least the average over all $k$. So 2 follows from its case of all $k$, i.e. $g(n):=(n+1)!\,\omega_n^2/8^n\le1$. Now $g(1)=1$, $g(2)=6\pi^2/64<1$, and $\omega_{n+2}=\frac{2\pi}{n+2}\omega_n$ gives $\frac{g(n+2)}{g(n)}=\frac{(n+3)\pi^2}{16(n+2)}\le\frac{\pi^2}{12}<1$ for $n\ge1$. $\square$

**Intervals are good**, with equality in 2.

**Planar bodies.** By (1.4), goodness of $L\subset\mathbb R^2$ says: $P\le\det M$, $\;2\det M\le32$, $\;4P+2\det M\le64$. This is Theorem 2. So Theorem 2 implies Theorem 1.

## 3. Planar polygons: notation

Let $K$ be a symmetric polygon with vertices $v_i$ in counterclockwise order, $i\in\mathbb Z/2m$, $v_{i+m}=-v_i$, $m\ge2$, no redundant vertices. Write $[a,b]=\det(a,b)$ and
$$d_i=[v_i,v_{i+1}]>0,\quad e_i=[v_{i-1},v_{i+1}],\quad \tau_i=d_{i-1}+d_i-e_i>0,\quad A=|K|=\sum_{i=1}^{m}d_i,\quad B=|K^\circ|,\quad P=AB .$$
($\tau_i$ is twice the area of the triangle $v_{i-1}v_iv_{i+1}$.) The edge from $v_i$ to $v_{i+1}$ has length $\ell_i$ and $h\ell_i=d_i$, so $M=\sum_i\ell_i\nu_i\nu_i^\top/h_i$ satisfies
$$Q(p):=p^\top Mp=\sum_{i\in\mathbb Z/2m}\frac{[v_{i+1}-v_i,\,p]^2}{d_i}. \tag{3.1}$$

**Lemma 4.** *With $\omega_i=\tau_i/(d_{i-1}d_i)$: $\ \sum_{i\in\mathbb Z/2m}\omega_i=2B$ and $\sum_{i\in\mathbb Z/2m}\omega_iQ(v_i)=2\det M$.*

*Proof.* The vertex $y_i$ of $K^\circ$ with $y_i\cdot v_i=y_i\cdot v_{i+1}=1$ is $v_{i+1}-v_i$ rotated by $-\pi/2$ and divided by $d_i$. So $[y_{i-1},y_i]=[v_i-v_{i-1},v_{i+1}-v_i]/(d_{i-1}d_i)=\omega_i$, which gives the first claim. For the second, $d_{i-1}d_i\big(v_{i-1}/d_{i-1}+v_{i+1}/d_i\big)=d_iv_{i-1}+d_{i-1}v_{i+1}=e_iv_i$. Expanding,
$$\sum_i\frac{(v_{i+1}-v_i)(v_{i+1}-v_i)^\top}{d_i}=\sum_iv_iv_i^\top\Big(\frac1{d_{i-1}}+\frac1{d_i}\Big)-\sum_iv_i\Big(\frac{v_{i-1}}{d_{i-1}}+\frac{v_{i+1}}{d_i}\Big)^{\!\top}=\sum_i\omega_iv_iv_i^\top .$$
By (3.1) the left side is the cofactor matrix of $M$. So $\sum\omega_iQ(v_i)=\operatorname{tr}(M\operatorname{cof}M)=2\det M$. $\square$

**The slide.** Let $m\ge3$. Fix $i$ and put $u=v_{i-1}$, $v=v_i$, $w=v_{i+1}$, $e=e_i$, $\tau=\tau_i$, $a=d_{i-1}$, $b=d_i$. We have $e>0$ (as $m\ge3$) and
$$v=\lambda u+\mu w,\quad\lambda=b/e,\ \mu=a/e,\quad s=\lambda+\mu=(a+b)/e>1 .$$
Moreover $|\lambda-\mu|<1$: if $\lambda\ge1+\mu$ then $u=\frac1\lambda v+\frac\mu\lambda(-w)$ lies in the convex hull of $0,v,-w$ and is not a vertex; similarly for $\mu$. Equivalently
$$0<\tau<2a,\qquad 0<\tau<2b . \tag{3.2}$$
Move $\pm v$ with $\lambda\mapsto\lambda+\theta,\ \mu\mapsto\mu-\theta$, all other vertices fixed. For $|\theta|$ small this is still a symmetric polygon with $2m$ vertices. Use coordinates in the basis $u,w$; areas are then divided by $e$, while $P$ and $\det M$ do not change.

- $A$ is constant.
- Deleting $\pm v$ gives a fixed polygon whose polar has the vertex $(1,1)$ dual to the edge $uw$. Restoring $\pm v$ cuts off from this polar two triangles with legs $(s-1)/\lambda,(s-1)/\mu$. So $B=B_0-\frac{(s-1)^2}{\lambda\mu}$.
- $\operatorname{cof}M=N+2(2-s)\begin{pmatrix}1&-1\\-1&1\end{pmatrix}+2(s-1)^2\begin{pmatrix}1/\mu&0\\0&1/\lambda\end{pmatrix}$, where $N$ is the sum over the edges not incident to $\pm v$. (The edges $uv$, $vw$ contribute $\frac1\mu\binom{\lambda-1}{\mu}(\lambda-1,\mu)+\frac1\lambda\binom{-\lambda}{1-\mu}(-\lambda,1-\mu)$, with diagonal entries $\frac{(s-1)^2}\mu+2-s$, $\frac{(s-1)^2}\lambda+2-s$ and off-diagonal entry $s-2$; double them.)

Expanding the determinant and using $\frac1{\lambda\mu}=\frac1s(\frac1\lambda+\frac1\mu)$: for $\beta\ge0$, along the slide,
$$f_\beta:=\beta P+\det M=\text{const}+\frac{(s-1)^2}s\Big(\frac{c_1}\lambda+\frac{c_2}\mu\Big),\qquad c_1=4+2sN_{11}-\beta A/e,\quad c_2=4+2sN_{22}-\beta A/e, \tag{3.3}$$
and $c_1,c_2$ do not depend on $\theta$.

The first coordinate of $p$ is $[p,w]/e$. So by (3.1), $Q(w)/e=N_{11}+2(2-s)+2(s-1)^2/\mu$. Substituting, and using $4-4s(2-s)=4(s-1)^2$ and $1-s/\mu=-\lambda/\mu$, then the same with $u$ and $w$ exchanged:
$$e\,c_1=2sQ(w)-\beta A-4e(s-1)^2\frac\lambda\mu,\qquad e\,c_2=2sQ(u)-\beta A-4e(s-1)^2\frac\mu\lambda. \tag{3.4}$$

## 4. Proof of Theorem 2

**$P\le\det M$.** Kuperberg's Corollary 1.5 says that $|L^\diamond|$ is at least its value for the disc. By (1.4), $P+\det M\ge2\pi^2$. By Blaschke–Santaló $P\le\pi^2$, so $\det M\ge\pi^2\ge P$.

**Set-up for the upper bounds.** Let $\beta\in\{0,2\}$ and suppose $\sup f_\beta>8\beta+16$ over symmetric polygons (this suffices: polygons are dense and $f_\beta$ is continuous). For some $m$ the supremum over symmetric polygons with at most $2m$ vertices exceeds $8\beta+16$. It is attained, since $f_\beta$ is $GL_2$-invariant and continuous and, after a linear map, all these polygons lie between two fixed discs. Take a maximiser $K$ and let $2m$ now be its exact number of vertices. For a parallelogram $P=8$ and $M=4I$ for the square, so $f_\beta=8\beta+16$. Hence $m\ge3$. For every $i$ the slide stays in the family for small $|\theta|$, so $f_\beta'=0$ and $f_\beta''\le0$ at $\theta=0$. By (3.3) this reads $c_1/\lambda^2=c_2/\mu^2$ and $c_1/\lambda^3+c_2/\mu^3\le0$. Therefore
$$c_1\le0\ \text{ and }\ c_2\le0\qquad\text{for every slide } i. \tag{4.1}$$

**$\beta=0$.** Here $c_1=4+2sN_{11}\ge4>0$, contradicting (4.1). So $\det M\le16$.

**$\beta=2$.** By (3.4) and (4.1), $sQ(w)\le A+2e(s-1)^2\lambda/\mu$. Insert $s=(a+b)/e$, $s-1=\tau/e$, $e=a+b-\tau$:
$$(a+b)\,(Q(w)-A)\le\tau\Big(\frac{2\tau b}a-A\Big),\qquad (a+b)\,(Q(u)-A)\le\tau\Big(\frac{2\tau a}b-A\Big). \tag{4.2}$$

*Case $m=3$.* Then $A/e=(d_{i-1}+d_i+e)/e=s+1$: the third edge up to symmetry is from $w$ to $-u$, with $[w,-u]=e$. The edges not incident to $\pm v$ are $\pm(w\to-u)$, so $N_{11}=2$. Hence $c_1=4+4s-2(s+1)=2+2s>0$, contradicting (4.1).

*Case $m\ge4$.* Fix $j$ and write $x=d_{j-1}$, $y=d_j$ (the two edges at $v_j$), $a=d_{j-2}$, $a'=d_{j+1}$. Since $m\ge4$, these are four different summands of $A$, so
$$a+a'+x+y\le A. \tag{4.3}$$
Use the first inequality of (4.2) for the slide of $v_{j-1}$ (there $w=v_j$, $a=d_{j-2}$, $b=d_{j-1}=x$) and the second for the slide of $v_{j+1}$ (there $u=v_j$, and $a,b$ of (4.2) are $d_j=y$, $d_{j+1}=a'$). The right side of (4.2) is a strictly convex function of $\tau$ that vanishes at $\tau=0$. By (3.2), $\tau$ lies in the open interval $(0,2a)$, resp. $(0,2a')$. So
$$Q(v_j)-A<\frac{\max\{0,\,2a(4x-A)\}}{a+x},\qquad Q(v_j)-A<\frac{\max\{0,\,2a'(4y-A)\}}{a'+y}. \tag{4.4}$$

*Claim: $x\le A/4$ or $y\le A/4$.* Suppose $x,y>A/4$. Scale so that $A=1$ (that is, divide $x,y,a,a',Q$ by $A$), and put $X=4x-1>0$, $Y=4y-1>0$, $\rho=X/Y$. In (3.1) for $p=v_j$ the two edges at $v_j$ contribute $d_{j-1}+d_j$, and so do their opposites. So $Q(v_j)\ge2(x+y)$ and $Q(v_j)-1\ge(X+Y)/2$. With (4.4), $(X+Y)(a+x)<4aX$ and $(X+Y)(a'+y)<4a'Y$, that is
$$a(3X-Y)>(X+Y)x,\qquad a'(3Y-X)>(X+Y)y .$$
So $\frac13<\rho<3$ and, as $x,y>\frac14$,
$$a+a'>\frac{1+\rho}4\Big(\frac1{3\rho-1}+\frac1{3-\rho}\Big)=\frac{(1+\rho)^2}{2(3\rho-1)(3-\rho)}\ge\frac12 .$$
The last step is $(1+\rho)^2-(3\rho-1)(3-\rho)=4(\rho-1)^2\ge0$. But (4.3) gives $a+a'\le1-x-y<\frac12$, a contradiction.

By the claim, one of the two maxima in (4.4) is $0$, so $Q(v_j)<A$ for every $j$. By Lemma 4,
$$2\det M=\sum_j\omega_jQ(v_j)<A\sum_j\omega_j=2AB=2P,$$
which contradicts $\det M\ge P$. So $2P+\det M\le32$. $\square$

## 5. A necessary condition for the full conjecture

**Proposition 5.** *If Kuperberg's conjecture holds in all dimensions, then for every symmetric $K\subset\mathbb R^n$, $\ \sum_{k=0}^nt_k(K)\le8^n$.*

*Proof.* Let $N=nm$ and apply the conjecture to $K^m$. By Lemma 1, $\sum_k\binom Nk[z^k]t_K(z)^m\le4^N\binom{2N}N\le16^N$. The normalised coefficients of $t_K$ form a probability distribution with mean $n/2$ and some variance $\sigma^2$, so those of $t_K^m$ have mean $N/2$ and variance $m\sigma^2$. By Chebyshev at least half of their mass $t_K(1)^m$ lies in $|k-N/2|\le\sigma\sqrt{2m}$, where $\binom Nk\ge c\,2^N/\sqrt N$ with $c>0$ independent of $m$. Hence $t_K(1)^m\le\frac{2\sqrt N}c8^N$. Take $m$-th roots and let $m\to\infty$. $\square$

For $n=2$ this is $2P+\det M\le32$ (true by Theorem 2). For $n=3$, with $A(K)=\int_{\partial K}\nu\nu^\top/h_K\,dS$, one has $T_1=T_2=\operatorname{tr}(A(K)A(K^\circ))$ and
$$|K^\diamond|=\tfrac1{10}\big(P+\operatorname{tr}(A(K)A(K^\circ))\big),$$
and the condition reads $3P+\operatorname{tr}(A(K)A(K^\circ))\le128$. (By the mixed term $\operatorname{tr}(\operatorname{cof}(H_x)H_z)$ of $\det(H_x+H_z)$ and $\int_K\operatorname{cof}H_K=\int_{K^\circ}H_{K^\circ}$.) A body in $\mathbb R^3$ violating it would disprove the conjecture in some higher dimension. None was found numerically.

## 6. Steps most likely to be wrong

1. Lemma 1(d) and (1.2): the factor $(n-k)!$ that turns $T_k$ into the multiplicative $t_k$, and the weak continuity used for non-smooth sums. Checked independently: hexagon × interval gives $|K^\diamond|=9.6$ from $t_K$ and from the facet formula for $n=3$; Monte Carlo with a direct computation of $N_K$ agrees for hexagon × interval and hexagon × hexagon.
2. The case $m\ge4$ of §4: which slide gives which inequality in (4.4), and that the four determinants in (4.3) are distinct.
3. The use of Kuperberg's lower bound for polygons in $\det M\ge P$. Kuperberg states Corollary 1.5 for all symmetric bodies, by continuity from the regular case; 0.1 above proves that continuity.

## 7. Scripts

Python with numpy and scipy. All are floating-point checks; the proof does not depend on them.
- `verify.py` (about 5 minutes): Lemma 4 and (3.3)–(3.4) on 3000 random polygons (relative error below 1e-8), Theorem 2 on the same polygons, the two Monte Carlo tests, $g(n)$ for balls.
- `table.py`: values for balls, cubes, $\ell_p$ balls. `n2.py`, `n3.py`, `n3s.py`: polygons and polytopes in $\mathbb R^3$ (random search, hill climbing).
- `lpgood.py`: the open inequality for $\ell_p$ balls mentioned in STATUS.md.
- `sect.py`, `sect2.py`, `defi.py`, `unc3.py`, `lpsec.py`: the experiments on sections described in STATUS.md.
