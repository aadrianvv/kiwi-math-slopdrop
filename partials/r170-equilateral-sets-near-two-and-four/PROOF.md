# The first dimension where the simplex bound fails near two and four

AI-assisted research draft. No external review or formal verification.

Write $e_p(n)$ for the maximum size of an equilateral set in real $\ell_p^n$, and for an integer $r\ge1$ put
$$
N_r(p)=\min\{n:e_p(n)\ge n+1+r\}
$$
with empty minimum infinity.

**Theorem.** For every fixed $r\ge1$,
$$
N_r(2-\delta)\asymp_r \delta^{-1},
\qquad N_r(4+\delta)\asymp_r \delta^{-1}
\quad(\delta\downarrow0).
$$
In fact the lower bounds for $r=1$ work for configurations whose affine span has dimension $n$ in an arbitrary real $L_p$ space. The constructions give the required excess for **every** $n\ge C(r+1)/\delta$ with an absolute $C$.

[Swanepoel, Corollaries 2 and 4](https://arxiv.org/abs/1304.7033) records dimension-dependent windows of order $1/(n\log n)$ at both endpoints, crediting the first to Smyth. [Ge, Xu and Zhou](https://arxiv.org/abs/2606.03987) prove the bound $n+1$ on the whole intervening interval $[2,4]$. The contribution here is the lower bound on witness dimension, equivalently a window of order $1/n$ on the outside of each endpoint. The matching upper estimates use [Swanepoel](https://arxiv.org/abs/math/0309317) and [Xiong](https://arxiv.org/abs/2609.14794). We include details on the dependence on the exponent.

## A homogeneous comparison

Let $q\in\{2,4\}$ and $|p-q|\le1/2$. For $q=2$ put
$$
B_p(x,y)=|x|^p+|y|^p-\big(xy|y|^{p-2}+yx|x|^{p-2}\big)
$$
where $t|t|^{p-2}$ is defined as zero at zero. For $q=4$ replace this formula by
$$
B_p(x,y)=|x|^p+|y|^p-4\big(xy|y|^{p-2}+yx|x|^{p-2}\big)+6|xy|^{p/2}.
$$
At $p=q$ these are precisely $|x-y|^q$. Uniformly for real $x,y$,
$$
\big||x-y|^p-B_p(x,y)\big|\le C |p-q|(|x|^p+|y|^p). \tag{1}
$$
Indeed, divide **both kernels** by $\max(|x|,|y|)^p$ and use the mean value theorem in $p$ on the resulting normalized pair, skipping the zero pair. The derivatives are bounded since $t^a\log t$ is bounded for $0<t\le2$, $1/2\le a\le9/2$, with continuous extension at zero. For example $C=40$ suffices by bounding the distance derivative by $2^{9/2}\log 2+1$ and each power derivative on $[0,1]$ by $2/e$. The normalization is local to the pair. The affine cancellation below survives because the unnormalized comparison has a single homogeneous degree $p$.

Suppose $f_1,\ldots,f_m$ are pairwise at distance one in real $L_p$. Translate so $f_1=0$. If they are affinely dependent, take real $c_i$ with
$$
\sum c_i=0,\qquad \sum c_i f_i=0,\qquad \sum c_i^2=1.
$$
Pointwise almost everywhere, the quadratic form $\sum_{ij}c_ic_j B_p(f_i,f_j)$ vanishes when $q=2$ and equals $6(\sum_i c_i|f_i|^{p/2})^2$ when $q=4$. Hölder's inequality ensures integrability. The corresponding integrated distance form is $-1$. Thus (1) gives
$$
1\le C |p-q|\sum_{ij}|c_i c_j|(\|f_i\|_p^p+\|f_j\|_p^p)
\le 2C |p-q|m.
$$
Taking $m=n+2$ proves the lower estimate. In particular every equilateral set with fewer than $1/(80|p-q|)$ points is affinely independent. This argument also applies directly to the scalar coordinates with counting measure.

## Matching witnesses

At $p=2-\delta$, [Swanepoel's Proposition 2 and proof of Theorem 2](https://arxiv.org/abs/math/0309317) supply $2k$ unit vectors at distance $2^{1/p}$ in dimension $2k-1$ whenever $k$ is a power of two and
$$
1/k\ge 1-2^{-\delta}\ge 1/(2k).
$$
Such a $k=O(1/\delta)$ exists. Place $r+1$ copies on disjoint coordinate blocks and fill unused dimensions by individual unit coordinate vectors. Distances between blocks have $p$th power two, giving the desired excess.

At $p=4+\delta$ we quantify [Xiong, equations (2.2)–(2.3) and Section 3](https://arxiv.org/abs/2609.14794). Put
$$
R=a^p+2,\quad A=(a+1)^p+(a-1)^p+2,\quad B=2a^p+2^p,
\qquad F_p(a)=\frac{2A-B}{2^{p-1}R}.
$$
Xiong's verification gives $8m$ points in dimension $8m-2$ whenever $m$ is a power of two, $a>1$ and $F_p(a)=1+1/m$. We may take $m=O(1/\delta)$. Indeed $F_p(1)<1$, $F_4(\sqrt2)=1$, and
$$
\left.\partial_p F_p(\sqrt2)\right|_{p=4}
=\frac{48\sqrt2\log(1+\sqrt2)-84\log2}{48}>0.
$$
For the sign one may use $\sqrt2>1.414$, $\log(1+\sqrt2)>0.88$ and $\log2<0.70$ from the positive series $\log x=2\sum_{j\ge0} t^{2j+1}/(2j+1)$ with $t=(x-1)/(x+1)$, summing four terms and bounding the tail by $2t^9/(9(1-t^2))$. Choose the smallest power of two $m\ge1/(F_p(\sqrt2)-1)$ and apply continuity.

The common distance has $p$th power $D=2^p mR$, and Xiong's coordinate magnitudes give common $p$th power of the norm
$$
T=mR+(4m-4)R/4+2m(A-B)/2^p.
$$
Convexity gives $(a+1)^p+(a-1)^p\le 2^p(a^p+1)$, hence $A\le2^p R$ and $T<4mR<D/2$. Append the same coordinate $(D/2-T)^{1/p}$ to each point, then scale to unit norm. This yields $8m$ unit points in dimension $8m-1$ at distance $2^{1/p}$. The disjoint block argument finishes the proof.

## A bound for variable excess and other even exponents

In the affine argument let $P$ project onto the space of dependencies, of dimension $h$. The distance matrix $J-I$ compresses to $-I_h$, while the integrated comparison compresses to a positive semidefinite matrix. Therefore the Frobenius norm of the compressed error is at least $\sqrt h$. By (1) its uncompressed norm is at most $2C|p-q|m$. Consequently
$$
m-n-1\le 4C^2 |p-q|^2m^2.
$$
In particular $N_r(p)\ge \sqrt r/(2C|p-q|)-r-1$ by taking exactly $n+1+r$ points.

For any fixed even $q=2s$, set $d=s$ for odd $s$ and $d=s-1$ for even $s$. For points in $\ell_p^n$ one likewise obtains
$$
m-dn-1\le C_q |p-q|^2m^2\qquad (|p-q|\le1/2).
$$
To see this, replace the scalar comparison by
$$
\sum_{j=0}^{s-1}(-1)^j\binom{2s}{j}
\left(x^j\operatorname{sgn}(y)^j|y|^{p-j}
+y^j\operatorname{sgn}(x)^j|x|^{p-j}\right)
+(-1)^s\binom{2s}s\operatorname{sgn}(xy)^s|xy|^{p/2}.
$$
Use zeroth powers equal to one. This agrees with $(x-y)^{2s}$ at $p=q$ and satisfies (1) with a constant depending on $q$ by the same normalization. For odd $s$ the central term as written is negative, so in that case **replace** $\operatorname{sgn}(xy)^s|xy|^{p/2}$ by
$(x^s\operatorname{sgn}(y)^s|y|^{p-s}+y^s\operatorname{sgn}(x)^s|x|^{p-s})/2$.
The derivative argument still works. Project off the constant and all individual coordinate powers through degree $d$ of the translated points. The comparison then vanishes or is positive semidefinite, proving the estimate. Applying this to a subset of $dn+2$ points shows the even-exponent bound $dn+1$ persists on both sides for $|p-q|<c_q/n$.

[Ge, Xu and Zhou, Theorem 1.2](https://arxiv.org/abs/2606.03987) already obtain $(2k+1)n+1$ throughout $[4k+2,4k+4]$. The additional window here is on the outside of that interval at each endpoint. Theorem 2 of the October preprint below also uses a comparison based on affine dependence, in a different regime.

## Prior-work boundaries

[Luojun, Zenodo 22272442](https://zenodo.org/records/22272442) already gives a linear excess for fixed $p>4$, an upper estimate $\delta^{-1}\exp(O(\sqrt{\log(1/\delta)}))$ near four, and asymptotic sharpness of the fourth-norm Schütte bound. See also [Zenodo 22272460](https://zenodo.org/records/22272460) on additive kernels and [Equilateral Sets in ℓₚⁿ Beyond n + 1](https://doi.org/10.20944/preprints202610.1360.v1) on linear excess and the large-$p$ dimension cost. We make no priority claim for amplification, for the matching constructions, or for the large-$p$ regime. Searches included arXiv, OpenAlex, Zenodo, GitHub repository names, the local comparison repository and Kiwi's index. They do not exclude an earlier proof of the endpoint estimates. Theorem 3 of the last preprint concerns $p\ge 6$.
