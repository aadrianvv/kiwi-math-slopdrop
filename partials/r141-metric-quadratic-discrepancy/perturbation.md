# Arbitrary perturbations of a random quadratic

Let $(c_n)$ be any fixed real sequence. Let $D_N$ be the discrepancy for all intervals on the circle of
$$
 x_n=c_n+\alpha n^2+\beta n\pmod1,\qquad 1\le n\le N.
$$
For Lebesgue-almost all $(\alpha,\beta)$ and all sufficiently large $N$, we have
$$
 \frac{\sqrt N}{\sqrt{\log N}\,(\log\log N)^{1+\epsilon}}
 \ll ND_N\ll\sqrt N\log N \qquad(\epsilon>0). \tag{1}
$$
In particular this holds for almost every real polynomial of any fixed degree at least two, by conditioning on the higher coefficients. Both coefficients are random and the perturbation must be fixed in advance. See also [the uniform result](PROOF.md) and [the one-coefficient version](onereal.md).

Put $S_I(h)=\sum_{n\in I}e(hx_n)$ and $T_I(H)=H^{-1}\sum_{h=1}^H |S_I(h)|^2$ for an interval of $Y$ consecutive indices. Orthogonality gives
$$
 \mathbf E T_I(H)=Y,\qquad
 \mathbf E|T_I(H)-Y|^2\ll Y^2\log(2H)/H. \tag{2}
$$
To check the latter, count coincidences of the nonconstant frequencies on squaring the Fourier expansion. With $h,k\le H$ a coincidence requires
$$
 h(n-m)=k(n'-m')\ne0,\qquad h(n^2-m^2)=k(n'^2-m'^2).
$$
Hence $n+m=n'+m'$, with at most $2Y$ choices. Writing $h=ga$, $k=gb$ with $a,b$ coprime, the two differences are $bq,aq$ with at most $2Y/\max(a,b)$ possibilities for $q$. Each pair of sums and differences determines the indices. Thus, ignoring phases, the variance is at most
$$
 \frac{4Y^2}{H^2}\sum_{a,b\le H}\frac{H}{\max(a,b)^2}\ll Y^2\log(2H)/H.
$$

Here is a maximal version preserving the summability in (2). Write $X=2^j$. Given $0<\eta<1$, outside a set of probability
$$
 O_\eta(\log(2H)/H)
$$
all dyadic subintervals $I\subseteq[1,X]$ with $Y=X2^{-r}$ satisfy
$$
 |T_I(H)-Y|\le\eta X2^{-r/4}. \tag{3}
$$
Indeed, the union bound at depth $r$ costs $O(\eta^{-2}2^{-r/2}\log(2H)/H)$. On this event the triangle inequality for $\sqrt{T_I(H)}$ as a Euclidean norm gives $\sup_{N\le X}\sqrt{T_{[1,N]}(H)}\ll\sqrt X$, by decomposing prefixes dyadically.

Also on this event, for $\eta$ a sufficiently small absolute constant, we have $\sqrt{T_{[1,N]}(H)}\gg\sqrt X$ for all $X/2\le N\le X$ and large $X$. To see this, choose a large fixed integer $r_0$ and round $N$ down to a multiple $N'$ of $X2^{-r_0}$. For the finitely many possible initial segments $[1,N']$ require in addition $|T_{[1,N']}(H)-N'|\le X/8$, with an additional exceptional probability $O_{r_0}(\log(2H)/H)$ by (2). Then the norm at $N'$ is at least $\sqrt{3X/8}$ and the omitted suffix costs at most
$$
 \sqrt X\sum_{r>r_0}(2^{-r/2}+\sqrt\eta\,2^{-r/8})\le \sqrt X/4
$$
by (3). This proves the claimed lower bound on the intersection.

Take $H_j=\lceil j(\log(2j))^{2+2\epsilon}\rceil$. With probability one these maximal conclusions hold eventually at each $H=2^a H_j$, $a=0,1,\ldots$, since the sum of exceptional probabilities over $a$ is $O(\log(2H_j)/H_j)$ and these are summable over $j$. For any $X/2\le N\le X$ Parseval in the interval origin $y$ gives
$$
 (ND_N)^2\ge
 \int_0^1\left|\#\{n\le N:x_n\in[y,y+1/(2H_j))\}-N/(2H_j)\right|^2dy
 \gg H_j^{-2}\sum_{h\le H_j}|S_{[1,N]}(h)|^2\gg X/H_j .
$$
Intervals are taken modulo one, using complements if necessary. This gives the lower bound of (1). For the upper bound apply Erdős–Turán through frequency $X$. Each block $H<h\le2H$ with $H=2^a H_j$ costs $O(\sqrt X)$ by Cauchy–Schwarz and the maximal upper bound at $2H$. There are $O(j)$ blocks.

Finally $\|\max_{N\le X}|S_{[1,N]}(h)|\|_{L^2(d\alpha\,d\beta)}\ll\sqrt X$ uniformly in $h\ge1$. Indeed the fourth moment of $S_I(h)$ is at most $2Y^2$, by the same equalities of sums and squares. At depth $r$ the maximum modulus among dyadic intervals has fourth norm at most $(2^r 2Y^2)^{1/4}\ll 2^{-r/4}\sqrt X$. Sum over depths to control all prefixes. Thus the low-frequency contribution $\sum_{h\le H_j}\max_{N\le X}|S_{[1,N]}(h)|/h$ has second norm $O(\sqrt X\log(2H_j))$. The probability this exceeds $j\sqrt X$ is summable, completing the proof.
