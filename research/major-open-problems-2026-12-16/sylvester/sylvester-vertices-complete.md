# Complete monotonicity after normalization, and an inverse-quadratic vertex increment

Separate strengthening of sylvester-vertices.md. Retain the explicit credit there to D. Aiger, [Monotonicity of Expected Face Numbers of Random Polytopes in $\mathbb R^3$](https://arxiv.org/pdf/2612.05819), §§4–6, for the cap-body strategy. The argument below does not modify the folded proof. It uses the dimensional estimates of §§3–6 of the companion for **every** cap fraction and removes the need for folding in proving positivity.

## Statement

For an arbitrary full-dimensional compact convex body $K\subset\mathbb R^d$, $d\ge4$, let $P_n$ be the hull of $n$ independent uniform points. For $n\ge d+1$ put
\[
 D_n=E f_0(P_{n+1})-E f_0(P_n),\qquad
 A_n=(n-d)\binom nd=(d+1)\binom n{d+1},\qquad a_n=D_n/A_n.
\]
Then $a_n$ is strictly completely monotone: for the forward difference $\nabla a_n=a_{n+1}-a_n$,
\[
 (-1)^k\nabla^k a_n>0\qquad(n\ge d+1,\ k\ge0).
\]
In fact
\[
 \boxed{\quad
 (-1)^k\nabla^k a_n >
 \frac{\mathrm B(d+k+3,n-d+1)}{4(25d+1)},\qquad
 D_n>\frac{(n-d)(d+1)(d+2)}
 {4(25d+1)(n+1)(n+2)(n+3)}.\quad} \tag{A}
\]
The second lower bound is polynomial in $n$ for fixed $d$, unlike the folded bound; keep the better of the two. This is not a claim of complete monotonicity of the unnormalized increments.

## 1. Ray estimates available on the whole interval

Normalize $|K|=1$ with centroid 0. Let $C_w$ be the body of centroids of fractional subsets of mass $w$, $v(w)=|C_w|$, $Q(w)=v(w)-wv'(w)$. Use the notation of §§3–6 of the companion. Specifically for each $0<w<1$ and unit $u$, $b=b(u,w)$ is the upper $w$-cap centroid with supporting value $h=u\cdot b>0$, $t$ the upper threshold, $\lambda b=z_*\in\partial K$, $x=1/\lambda\in(0,1)$, $\delta=1-x$, $\eta=(h-t)/(\lambda h)>0$. Set $a=w^{1/d}$ and $q=(1-w)^{1/d}$. The estimates (11)–(12) of the companion give
\[
 \frac{x}{\eta}\ge\frac{d(1-a)}a,\qquad
 \frac{x}{\eta}>\frac{x}{1-x}-R,\qquad
 R=(d-1)q^d\left(1-\frac{dq}{d+2}\right). \tag{B}
\]
For the second, substitute $\gamma=\delta+x/(1-w)$ and $\gamma-\tau=x/(1-w)-\eta$ in (12). Both estimates apply unchanged for $w>1/2$: in §§3–6 no condition on the sign of $t$ or relative sizes of the two masses was used. Both pieces have positive volume, $0<x<1$, $V$ in that derivation is nonnegative, and $\gamma>\tau$ is the strict mean/endpoint inequality on the bulk. The subsolution constants there satisfy $c>0$ and $\alpha-c<0$ for every $0<q<1$. The restriction $w\le1/2$ entered only the old final scalar comparison and folding. We now replace those steps.

The normalized ray gap is
\[
 D=1-\frac{(d+1)h-dt}{\lambda^d h}
  =1-x^d-dx^{d-1}\eta .
\]
By the first variation and radial area formulas of §3, $1-Q(w)$ is the average of $D$ under the probability $\lambda^d h\,dS_{C_w}/d$ on the unit sphere.

## 2. A scalar logarithmic derivative

For $0<z<1$ define
\[
 \psi_d(z)=\frac{z}{1-z}-\frac{d z^d}{1-z^d}
 =\frac{\sum_{k=0}^{d-1}k z^k}{\sum_{k=0}^{d-1} z^k}.
\]
For the random index $J$ with probabilities proportional to $z^k$, the derivative with respect to $\log z$ of $EJ=\psi_d(z)$ is $\operatorname{Var}J>0$. Furthermore
\[
 \frac{z\psi'_d(z)}{\psi_d(z)}
 \le \min\left\{1+\psi_d(z),\frac{2d-1}3-\psi_d(z)\right\}
 \le\frac{d+1}3\le\frac d2.
\]
Indeed putting $b_0=d z^d/(1-z^d)$, direct differentiation gives
$\psi_d(1+\psi_d)-\operatorname{Var}J=b_0(d-1-2\psi_d)\ge0$,
since $\psi_d$ increases to $(d-1)/2$. For the second bound, $EJ^2/EJ$ is a mean with weights $kz^k$; it increases with $z$ by the same variance calculation and tends to $(2d-1)/3$. Averaging the two bounds gives $(d+1)/3$. In particular
\[
 \psi_d(t z)\ge t^{d/2}\psi_d(z)\quad(0<t\le1). \tag{C}
\]

Put $z_d=d^{-1/d}$. We will use
\[
 \sqrt{24/25}\,\psi_d(z_d)>\frac{2(d-1)}{d+2}+\frac1{25}. \tag{D}
\]
One has $\psi_d(z_d)=z_d/(1-z_d)-d/(d-1)$, and $\sqrt{24/25}>39/40$. For $d=4$ use $\psi_4(z_4)=\sqrt2-1/3>16/15$; the product of $39/40$ and $16/15$ is exactly $26/25$. For $d=5,6$ use respectively $z_5>18/25,\ z_6>37/50$ by raising to powers. For $7\le d\le10$, $z_d\ge z_7>3/4$, so $\psi_d(z_d)>3-7/6=11/6$, while $2(d-1)/(d+2)\le3/2$. Finally $z_d\ge z_{11}>4/5$ for $d\ge11$, so $\psi_d(z_d)>4-11/10$. The monotonicity of $d^{-1/d}$ here follows from the derivative of $-(\log d)/d$.

## 3. A quantitative all-mass bound

We claim
\[
 D\ge \frac{(1-x^d)^2\sqrt{1-w}}{25d+1}. \tag{E}
\]
If $x^d\le(24/25)q^d/d$, note that $q^d/d=(1-a^d)/d\le1-a$. The first bound in (B) gives $D\ge1-x^d/(1-a)\ge1/25$, sufficient. Otherwise $x>(24/25)^{1/d}q z_d$ and (C)–(D) give
\[
 \psi_d(x)>q^{d/2}\left[\frac{2(d-1)}{d+2}+\frac1{25}\right]\ge R+\frac{q^{d/2}}{25}.
\]
For the last step $q^{d/2}(1-dq/(d+2))$ increases up to $q=1$, where its value is $2/(d+2)$. The second inequality of (B) now implies
\[
 \frac{x}{\eta}>\frac{d x^d}{1-x^d}+\frac{q^{d/2}}{25}.
\]
Solving for $\eta/x$ in the formula for $D$ yields
\[
 D>\frac{(1-x^d)^2 q^{d/2}}{25d x^d+(1-x^d)q^{d/2}},
\]
which proves (E).

For completeness $1-x=\delta\ge w/2$, uniformly in the ray. Choose a supporting normal $\nu$ at $z_*$ and let $H=(h_K(\nu)-\nu\cdot X)/h_K(\nu)$ for a uniform $X$. Its mean is one and its mean on the given cap is $\delta$, by $b=xz_*$. The survival of $H$ has concave $d$-th root from 1 to 0 by Brunn–Minkowski on the cuts. Its support endpoint is at most $d+1$ by comparison with that chord and the unit mean. Its survival therefore crosses $(1-s/(d+1))_+^d$ from above to below at most once for $s\ge0$, in the sense that the positive difference precedes the negative. Equal means imply $E(c-H)_+\le E(c-B)_+$ for every $c$, where $B$ has the comparison survival. For $c=(d+1)(1-(1-w)^{1/d})$, the $w$-quantile of the comparison variable $B$, the mean of $H$ on any subset of mass $w$ is at least
\[
 c-\frac1w E(c-H)_+
 \ge\frac{d+1}{w}\int_0^w(1-(1-p)^{1/d})\,dp
 \ge\frac{d+1}{2d}w.
\]
Applying this and $1-x^d\ge1-x$ in (E), and averaging with the probability specified above, yields
\[
 1-Q(w)\ge\frac{w^2\sqrt{1-w}}{4(25d+1)}
 \qquad(0<w<1). \tag{F}
\]

## 4. The exact moment measure, including the first sample size

By the volume identity (3) in the companion,
$M_n= A_n\int_0^1 w^d(1-w)^{n-d-1}v(w)\,dw$
for $n\ge d+1$, and $M_d=0$. Put $r=n-d-1\ge0$ and $G(w)=w^{d+2}(1-w)^r$. Using $n A_{n-1}=r A_n$ when $r>0$, and omitting the second term when $r=0$, gives
\[
 (n+1)M_n-n M_{n-1}
 =A_n\int_0^1G'(w)\frac{v(w)}w\,dw
 =A_n\int_0^1 w^d(1-w)^r Q(w)\,dw.
\]
Indeed $G'=w^{d+1}[(n+1)(1-w)^r-r(1-w)^{r-1}]$. Integrate by parts from the interior using $(v/w)'=-Q/w^2$. At zero the boundary term vanishes by $v\le1$; at one it vanishes **even for $r=0$**, by $w^d v(w)=(1-w)^d v(1-w)\le(1-w)^d$. The improper integrals converge: $Q\ge0$ by nesting of the $C_w$ (rescale the selecting weight downward), and $Q<1$ by (F).

Efron's identity gives $D_n=1-(n+1)M_n+nM_{n-1}$. Since $\int_0^1w^d(1-w)^r\,dw=1/A_n$, we have
\[
 (-1)^k\nabla^k a_n
 =\int_0^1 w^{d+k}(1-w)^{n-d-1}(1-Q(w))\,dw .
\]
Using (F) and $\sqrt{1-w}>1-w$ in the interior yields (A). In other words the normalized increments from $n=d+1$ onward are the moments of an absolutely continuous measure with strictly positive density on the entire open unit interval.
