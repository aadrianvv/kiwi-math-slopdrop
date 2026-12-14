# Karlin's endpoint conjecture: the finite-order completion

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r411.md). This is not peer review or formal verification.

Research draft, 14 December 2026. The proof includes an exact finite calculation; its [Python 3 replay](checks/karlin-finite.py) uses integer arithmetic.

## 1. Statement and dependencies

For $n\ge2$, $1\le k<n$, $0\le\sigma<\infty$ put
$$
 m_k(x,\sigma)=\sup\{|f^{(k)}(x)|:\ f\in W^{n,\infty}[-1,1],\
                  \|f\|_\infty\le1,\ \|f^{(n)}\|_\infty\le\sigma\}.
$$
The last norm is essential; use the $C^{n-1,1}$ representatives. We take real functions. A phased real part gives the same pointwise suprema for complex functions.

**Theorem.** In the full range above,
$$
 \max_{x\in[-1,1]}m_k(x,\sigma)=m_k(1,\sigma)=m_k(-1,\sigma).
 \tag{1}
$$

This is the conjecture of S. Karlin (*Oscillatory perfect splines and related extremal problems*, 1976, pp. 371–460) as formulated in A. Shadrin, [*Landau–Kolmogorov inequality revisited*, Conjecture 1.1](https://arxiv.org/pdf/1210.7708), [journal version](https://doi.org/10.3934/dcds.2014.34.1183). The characterization of the **endpoint** optimizer is prior work.

Write $\sigma_n=2^{n-1} n!$, $r=n-k$. The following are inputs, not new claims of this note:

* Shadrin, Theorems 1.3–1.4: all $\sigma\le\sigma_n$ and all $k=1,2$. His Theorem 1.5 gives further small orders. We do not need that theorem.
* The three previous proofs in this series: [$r=1$](PENULTIMATE.md), [$r=2$](N-MINUS-TWO.md), [$r=3$](N-MINUS-THREE.md).
* We use interpolation results and an elementary integral estimate from [the large-orders proof](LARGE-ORDERS.md), denoted by A, and the decaying modes of [the half-line proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/stechkin-half-line/PROOF.md), denoted by M. We will not invoke any nonquantitative cutoff for $n$.

We prove strict comparison at every interior point for
$$
 n\ge7,\qquad k\ge3,\qquad r\ge4,\qquad \sigma\ge\sigma_n .
 \tag{2}
$$
This suffices for (1). The proof compares two kinds of estimates. On the interior side we enlarge the endpoint neighborhood from A, use stationarity in the interpolation formula right after that neighborhood, and estimate a weighted square sum exactly in the oscillatory region. On the endpoint side we need quantitative lower tests on the half-line. A coefficient identity produces a monotone Laplace transform; its first derivative and a fractional difference give the two tests. The latter uses a uniform oscillatory integral estimate with an explicit constant.

### Normalization

Use A §1: change variables to $[0,L]$, $L=2(\sigma/\sigma_n)^{1/n}\ge2$, by $F(t)=f(-1+2t/L)$. On this interval impose
$$
 \|F\|_\infty\le1,\qquad \|F^{(n)}\|_\infty\le\sigma_n .
$$
Put
$$
 D_s=T_n^{(s)}(1),\qquad
 E_k=\sup |F^{(k)}(0)|,\qquad
 M_k=E_k/D_k,\qquad T_n(\cos v)=\cos(nv),
$$
and
$$
 \alpha=k/n,\qquad H=k(1-\alpha^2),\qquad j=\min(k,r).
$$
We have $0<M_k\le1$ by restriction to $[0,2]$ and the known Chebyshev case. If strict comparison fails, by compactness as in A §1, and reflection, some $F$ attains the global maximum of the derivative magnitude at $0<d\le L/2$. In particular
$$
 |F^{(k)}(d)|/D_k\ge M_k,\qquad F^{(k+1)}(d)=0 .
 \tag{3}
$$

## 2. Enlarging the endpoint neighborhood

Here is the precise variant of A §§2–4 we need. For $0<b\le0.48$ put
$$
 \xi_i=1-\cos(i\pi/n),\qquad P_b(X)=\prod_{i=0}^{n-2}(\min(b,\xi_i)-X).
$$
Suppose $0<d_0<b$ and
$$
 n(2b)^{n-1}<1,\qquad
 2 b^k \prod_{i=0}^{k-1}\frac{n+i}{2i+1}
       <1-(1-d_0/b)^r.
 \tag{4}
$$
If the smallest root of $P_b^{(k)}$ exceeds $d_0/2$, then (3) is impossible for $d\le d_0$.

Indeed A §§2–3 apply: their first-knot estimate $|1-K(t)|\le n(2t)^{n-1}$ uses just the first test in (4), and the number of indices with $\xi_i<b$ is at most $n/3+1\le n-1$. The polynomials in (A11) have degree at most $n-1$ and nonnegative roots. Their ordered roots are bounded below termwise by the corresponding roots of $P_b$, by (A6). This remains true after differentiation. To see it for equal degrees, a simple critical point between distinct consecutive roots increases weakly with any root, by implicit differentiation of the logarithmic derivative equation. Use continuity for multiple roots, then iterate. For smaller degrees append roots tending to $+\infty$ and normalize the extra factors to tend to one; the finite derivative roots converge, by polynomial convergence on compact sets. Terms whose $k$th derivative vanishes need no comparison.

Thus each nonzero $k$th derivative of a term (A11), divided by its value at zero, has the form $\prod_i(1-x/z_i)$ with $z_i>d_0/2$. Its absolute value is at most one on $[0,d_0]$. Since all those initial derivatives have a common sign within each expansion, we have the **absolute** comparisons of (A9); the signs at zero are unchanged, and signs away from zero are not needed. This factor two in the permitted distance is useful. Formula (A13) and the error estimate up to (A14) now give the claim at $d=d_0$ by (4). For $0<d<d_0$, multiply $b$ by $d/d_0$; the new capped roots are at least the old ones times this factor, so monotonicity and scaling prove the claim throughout.

For a uniform sufficient condition use
$$
 b=\frac{0.70\alpha}{1+\alpha/2},\qquad
 d_0=\begin{cases}
 0.25\alpha^2,& k\ge25,\\
 0.31\alpha^2,& k\ge50\quad\text{(optional stronger choice)}.
 \end{cases}
 \tag{5}
$$
It suffices to check $n(2b)^{n-1}<1$, automatic for $n\ge100$ since $b\le7/15$. In fact, (A7) is the barrier of $P_b$ at $-u$. With $u=0.08\alpha^2$, the bound from A §4 is
$$
 \alpha\Psi(u,b)/n\le\frac1{0.08k}+2.5+\frac1{0.70}.
$$
The derivative-root lower bound $k/\Psi-u$ of A §3 exceeds $d_0/2$ in both choices. Also the left side of the second test in (4) is at most $2(0.35e)^k<0.59$ by A §4, whereas the right side is at least $1-\exp[-(0.25/0.70)kr/(k+r)]>0.70$ for $k\ge25,r\ge4$. Clearly $d_0<b$.

## 3. Stationarity before the first node

Put $c=\max(0,d-1)$ so $[c,c+2]\subset[0,L]$. Use $f(x)=F(1+c-x)$ on $[-1,1]$; the point in question becomes $x=(1-d)_+$. Use the notation
$$
 B_s=\frac{n^2-s^2}{2s+1}=\frac{D_{s+1}}{D_s},
 \quad B=B_k,\quad t=B(1-x),\quad
 \beta=\frac{B_{k+1}}B,\quad \gamma=\frac{B_{k+2}}B ,
$$
$$
 Y(t)=f^{(k)}(x)/D_k,\quad
 V(t)=T_n^{(k)}(x)/D_k,\quad
 Q(t)=T_n^{(k+1)}(x)/D_{k+1}.
$$
Thus $V'=-Q$ and at our point $Y'=0$. Let $0<t_1<\cdots<t_m$ be the roots of $Q$, $m=r-1$. Call $0<t<t_1$ the near region, and $t_1\le t\le B$ the central region. We will have available in these regions respectively the bounds on $|Y|$
$$
 W=\frac{n-1}{(k+1)(n-1+k)}
       \left(4+\frac{2(k+1)}{r-1}\right)^\alpha,\qquad
 C=\frac3{2k+1}.
 \tag{6}
$$
These are [Shadrin, Proposition 2.5 and Corollary 7.2](https://arxiv.org/pdf/1210.7708#page=5) at cap $\sigma_n$, see also (6.4) there. Here $k\ge3$, $k\le n-4$, and we impose the required stationarity for $W$.

For sharper estimates, put
$$
 Q_i(t)=Q(t)/(1-t/t_i),\qquad
 d_i=\frac{2-t_i/B}{(2k+1)t_i}>0 .
$$
The interpolation in A §5, before absolute values, gives
$$
 Y(t)=aQ(t)-t\sum_i d_i a_i Q_i(t)-\frac tr Q(t)w(t),
 \qquad |a|,|a_i|,|w|\le1.
 \tag{7}
$$
Indeed $a=Y(0)$ and $a_i=Y(t_i)/V(t_i)$ have modulus at most one by Shadrin's nodal comparison (proof of Lemma 7.3); $V(t_i)=t_i(2-t_i/B)Q'(t_i)/(2k+1)$ by the differentiated Chebyshev equation. Finally $w(t)$ is the ratio of the divided differences of order $r$ of $Y,V$ at $0,t_1,\ldots,t_m,t$. By the simplex formula this is the average of $Y^{(r)}/V^{(r)}$, a function bounded by one in magnitude, evaluated at the randomly weighted sum of these nodes with weights uniform on the simplex. This holds at the indicated Sobolev regularity by the integral formula or smooth approximation. At a node we can just use nodal interpolation.

For $0<t<t_1$ we have
$$
 |w'(t)|\le 2/(t_m-t).
$$
Indeed condition on all simplex weights except those of $t,t_m$. The random argument is then uniform on an interval $[z+ht,z+ht_m]$ with $h>0$, $z,h$ fixed under the conditioning. Both $(t_m-t)(1\pm w(t))$ are nonincreasing, by integrating nonnegative functions over shrinking intervals. Now use differentiability of $w$ from (7).

At stationarity use $Y-(Q/Q')Y'$ in (7), eliminating $a$. Since $t_m\ge B$,
$$
 |Y|\le\frac{\sum_i d_i Q_i^2}{|Q'|}
       +\frac{Q^2}{r|Q'|}\frac{1+t/B}{1-t/B}.
 \tag{8}
$$
In detail the residual multiplier of $d_i a_i$ is $Q_i^2/Q'$, and that of $1/r$ is $(Q^2/Q')(w+tw')$. Suppose §2 excludes $d\le d_0$ and put $t_0=Bd_0$. If $t_0\ge t_1$ the near region is empty for (3); otherwise the following are bounds for the first term, **either** of which may be used:
$$
 \frac2{2k+1}e^{-(\beta-1/t_1)t_0},\qquad
 \frac2{2k+1}(1+\beta t_0)e^{-\gamma t_0}.
 \tag{9}
$$
In fact $\sum Q_i/t_i=-Q'$ and the largest $Q_i$ is $Q_1\le e^{-(\beta-1/t_1)t}$, since $\sum1/t_i=\beta$. Alternatively
$$
 \sum Q_i^2/t_i=-QQ'+t((Q')^2-QQ'')
 \le |Q'|(Q+t|Q'|).
$$
Here $Q''\ge0$ and $Q+t|Q'|$ is nonincreasing up to $t_1$. The root products give $Q\le e^{-\beta t}$ and $|Q'|\le\beta e^{-\gamma t}$ there, with $\gamma\le\beta$.

For the second term of (8) take
$$
 \min\left\{\frac{1+d_0}{1-d_0}\frac{e^{-\beta t_0}}{r\beta},
     \ \frac{B(1+d_0)(1-d_0)^{r-1}}{r(r-1)}\right\}.
 \tag{10}
$$
Indeed $\psi=-Q'/Q=\sum1/(t_i-t)$ is increasing and is at least $m/(B-t)$ by convexity, since the roots have mean $B$. The logarithmic derivative of the second term is at most $-\psi+1/(B+t)+1/(B-t)\le0$. Evaluate at $t_0$, using either $\psi\ge\beta$, $Q\le e^{-\beta t_0}$ or $\psi\ge m/(B-t_0)$, $Q\le(1-d_0)^m$ by arithmetic-geometric means.

## 4. The central region

We first give a bound for $k\ge25$. Set
$$
 D=n^2-(k+1)^2,\quad
 d_c=1-\sqrt{1-k(k+1)/n^2},\quad t_c=Bd_c,\quad
 \delta=\sum_i d_i=1-\beta-1/r.
$$
The last equality follows from $\sum1/t_i=\beta$ by substitution; $\delta\le2\beta/(2k+1)\le1/k$. We have $t_1\ge t_c\ge H/4$ by A §5: for $s=k+1$, $x=\cos v$, the function $z(v)=(\sin v)^s Q(B(1-\cos v))$ solves
$$
 z''+h(v)z=0,\qquad h(v)=n^2-s(s-1)/\sin^2 v ,
$$
and stays positive while $h\le0$ in the first quadrant. Define
$$
 \begin{aligned}
 P(t)&=Q^2+\frac{t(2-t/B)}{(2k+3)\beta}(Q')^2 ,\\
 F_0&=\frac{(2k+3)\beta}{2k+1}
       +\frac12\sqrt{\frac{(2k+3)\beta}{t_c(2-d_c)}},\\
 E(u)&=\sqrt{\frac{2-u/B}{(u/B)D}}
          \left(1-\frac{\beta u-1}{r-2}\right)^{r-2}
          \qquad(t_c\le u\le t_1).
 \end{aligned}
$$
We claim
$$
 |Y|\le \left[1+\min(B,4H)\left(\frac1r+\sqrt{\delta F_0}\right)\right] E(t_c)
 \qquad(t_1\le t\le B).
 \tag{11}
$$

In the $x$ coordinate, $P=Q^2+(1-x^2)Q_x^2/D$ is nondecreasing in $x\in[0,1]$ by (A18); it is thus nonincreasing in $t$. At $t_1$, $|Q'(t_1)|=Q_1(t_1)/t_1$, and
$$
 Q_1(t_1)\le\left(1-\frac{\beta t_1-1}{r-2}\right)^{r-2}
$$
by arithmetic-geometric means. Thus $\sqrt{P(t_1)}\le E(t_1)$. Logarithmic differentiation of the root product gives
$$
 \sum_i d_i Q_i^2
 =\frac{-2x QQ'+t(2-t/B)((Q')^2-QQ'')-mQ^2/B}{2k+1}
 =\frac{(2k+3)\beta}{2k+1}P+x QQ'-\frac{mQ^2}{B(2k+1)} .
$$
For the second equality use $t(2-t/B)Q''+(2k+3)xQ'+(2k+3)\beta Q=0$. The identities extend to the roots. Therefore $\sum_i d_i Q_i^2\le F_0 P$, since $t(2-t/B)\ge t_c(2-d_c)$. By Cauchy–Schwarz in (7),
$$
 |Y(t)|\le(1+Gt)\sqrt{P(t)},\qquad G=1/r+\sqrt{\delta F_0}.
 \tag{12}
$$
Both $E(u)$ and $uE(u)$ are decreasing on their defining range. Indeed the logarithmic derivative of the latter is at most $1/(2u)-\beta(r-2)/(r-1-\beta u)<0$: $\beta\ge(1-1/r)(2k+1)/(2k+3)>0.72$ and $H=k r(n+k)/n^2>6$ for $k\ge25,r\ge4$ (use monotonicity in both $k,r$). These estimates prove (11) when $B\le4H$.

For completeness we treat long intervals in $t$ without a loss growing like $B$. If $B>4H$ then $\alpha^2<1/8$. Put
$$
 t_a=B\left(1-\sqrt{1-2k(k+1)/n^2}\right)\le H,\qquad
 a=\max(t_a,t_1).
$$
The inequality follows by rationalizing the difference, using $2k(k+1)/n^2<0.26$. For $t\in[t_a,B]$, $n^2/2\le h\le n^2$, $D>0.85n^2$, and $s^2\cot^2 v/h\le(k+1)/k$. The energy $J=z^2+(z')^2/h$ is nonincreasing in $v$ since $h'\ge0$. Also
$$
 (\sin v)^{2s}P=z^2+(z'-s\cot v\,z)^2/D
$$
lies between $J/4$ and $4J$, by the preceding bounds and $(p+q)^2\le2(p^2+q^2)$. Consequently if $4a\le t\le B$, then
$$
 \sqrt{P(t)}\le4(2a/t)^{s/2}\sqrt{P(a)}
$$
by $\sin^2 v=(t/B)(2-t/B)$. Thus $(1+Gt)\sqrt{P(t)}\le (1+4Ga)E(t_1)$, using $(1+Gt)/(1+4Ga)\le t/(4a)$ and $s\ge26$. The same bound for $t_1\le t\le\min(B,4a)$ follows by monotonicity of $P$. If $a=t_a$ use $t_a\le H$; if $a=t_1$ use monotonicity of $uE(u)$ and $t_c\le t_a$. This proves (11).

Two useful simplifications are
$$
 \sqrt{\delta F_0}\le 1.5/\sqrt H,\qquad
 E(t_c)\le \sqrt{\frac{2-d_c}{d_cD}}e^{1-\beta t_c}.
 \tag{13}
$$
Indeed $t_c(2-d_c)=H(k+1)/(2k+1)$, so $F_0\le2.1\sqrt{k/H}$. For $r\ge50$, $D\ge0.98(n^2-k^2)$ and $d_c\ge k(k+1)/(2n^2)$, so in (13) the square root bounding the prefactor of $E(t_c)$ is at most $2.1/\sqrt{kH}$.

### An analytic small-order bound

For $3\le k\le5$ and $n-k\ge6$ we have $|Y|<1/5$ throughout the central region. Every $x$ there lies between adjacent roots $\xi'\le x\le\xi$ of $T_n^{(k+1)}$. Their gap is at most one: this is immediate for equal signs or if one root is zero. For a pair straddling zero, symmetry and the equation at zero give $\sum_\xi 1/\xi^2=n^2-(k+1)^2$ over all $r-1$ roots, so the nearest positive root has square at most $1/(n+k+1)$. Now apply nodal comparison to $f(x+\lambda(y-\xi))$ with $\lambda=(1+x)/(1+\xi)$, and likewise to $\xi'$ with $\lambda=(1-x)/(1-\xi')$. Both rescalings are admissible on $[-1,1]$, and the smaller reciprocal dilation is at most $1+(\xi-\xi')/2\le3/2$ by weighted averaging.

By [Naidenov–Nikolov–Shadrin, Theorem 1.3](https://arxiv.org/pdf/1710.06120#page=3), the magnitude of the largest interior critical value of $T_n^{(k)}$, divided by $D_k=T_n^{(k)}(1)$, is at most
$$
 \frac{1}{2k+1}\left(\frac{5}{k+5}\right)^2\frac{2+\sqrt{10}}5 .
$$
After nodal comparison and dilation, multiply this bound by $(3/2)^k$. Replacing $(2+\sqrt{10})/5$ by $1033/1000$ gives respective bounds below $0.195,0.180,0.179$, each strictly below $1/5$. The finite proof uses $1/5$ for $12\le n\le80$ and $3\le k\le5$.

## 5. Endpoint tests on the half-line

We recall the explicit formulas from M §§2, 3, 6. Set $\theta=\pi/(2n)$, $\omega_i=e^{i(2i-1-n)\theta}$,
$$
 p(z)=\prod_{i=1}^n(z+\omega_i)=\sum_{i=0}^n b_i z^i,\qquad
 b_i=b_{n-i},\quad b_0=1,\qquad
 \frac{b_{i+1}}{b_i}=\frac{\cos(i\theta)}{\sin((i+1)\theta)}.
$$
Also $|p(iv)|^2=1+v^{2n}$. Let $G_*$ be the exponential sum on the half-line with Laplace transform $1/p$ and $H_*=G_*^{(n)}$. Then (M15) gives
$$
 H_*^{(i)}(0)=(-1)^{i+1}b_{i+1}\ (0\le i<n),\qquad
 H_*^{(n)}=(-1)^{n+1}G_*.
$$
For $0\le i\le n-1$, $z>0$, define
$$
 U_i(z)=(-1)^{i+1}\int_0^\infty e^{-zy}H_*^{(i)}(y)\,dy,\qquad
 R=\frac{b_{k-1}}{b_k},\quad S=\frac{b_k}{b_{k+1}},\qquad
 \mathcal R=\frac{b_k\sigma_n^\alpha}{D_k}.
$$

**Coefficient identity.** We have
$$
 \frac{U_i(z)}{b_i}=
 \sum_{\ell=0}^{n-1}\frac{b_\ell z^\ell}{p(z)}
     \frac{\cos(i\theta)\cos(\ell\theta)}
          {\cos((i-\ell)\theta)} .
 \tag{14}
$$
Indeed $U_0=1-z^n/p(z)$ and $U_i=b_i-z U_{i-1}$ by integration by parts. In the numerator after multiplication by $p$, let $N_{i\ell}$ be the proposed coefficient including the factor $b_i$. Then $N_{i0}=b_i$ and $N_{i\ell}+N_{i-1,\ell-1}=b_i b_\ell$ for $1\le i\le n-1$, $1\le\ell\le n$, setting $N_{in}=0$. This follows immediately from the coefficient ratios and the cosine subtraction formula, proving (14).

The trigonometric factor is $1/(1+\tan(i\theta)\tan(\ell\theta))$; set its value at $\ell=n$ to zero. Thus $U_i/b_i$ is nonincreasing in $i$ and in $z$. For the latter statement differentiate the expectation with weights $b_\ell z^\ell/p(z)$ in $\log z$; the covariance with $\ell$ is nonpositive by opposite monotonicities. Applying the recurrence on either side of $k$ yields
$$
 \frac1{1+zS}\le \frac{U_k(z)}{b_k}\le\frac1{1+zR}.
 \tag{15}
$$

Use half-line tests $g(t)=\int_0^\infty w(y)H_*(t+y)\,dy$ with integrable real weights specified below. If $\|g\|_\infty\le F$ and $\|g^{(n)}\|_\infty\le G$ for $F,G>0$, dilate the argument by $(\sigma_n F/G)^{1/n}$, divide the values by $F$ and restrict to $[0,L]$. This gives
$$
 M_k\ \ge\ \mathcal R\,\frac{|g^{(k)}(0)|/b_k}{F^{1-\alpha}G^\alpha}.
 \tag{16}
$$
With $W(v)=\int_0^\infty e^{ivy}w(y)\,dy$, $g$ and $g^{(n)}$ are, up to sign, the inverse Fourier transforms on $t\ge0$ of
$$
 \frac{(iv)^n W(v)}{p(iv)},\qquad \frac{W(v)}{p(iv)}
$$
respectively, with factor $1/(2\pi)$. Indeed the zero extension of $H_*$ has transform $(iv)^n/p(iv)-1$, and the subtracted constant contributes zero since the weights, extended by zero, are continuous and vanish at nonpositive arguments. Both transforms after filtering are integrable. See also (A26).

**First test.** For $w(y)=zye^{-zy}$ the transform has modulus $z/(z^2+v^2)$, so we may take $F=G=1/2$. The jet magnitude is $-z U_k'(z)$. Apply the mean value theorem in $\log z$ between $1/(2R)$ and $2/R$, using (15). This gives
$$
 M_k\ge\mathcal R\,1.44\left(\frac1{1+S/(2R)}-\frac13\right),
 \tag{17}
$$
since $2/\log4>1.44$ (a negative bound is trivial). We will use
$$
 S/R\le(1+1/k)(1+1/r)
$$
by the sine ratios and concavity of sine on the first quadrant.

**Fractional test.** For $0<z\le1.5$ use $w(y)=2\sqrt{y/\pi}\,e^{-zy}$. Set
$$
 \begin{aligned}
 \Delta&=\frac{z(S-R)}{1+zS},\\
 F&=\frac1\pi\left(\frac{2.78}{\sqrt{2n/\pi-1.5z}}+\frac{2.3}{n}\right),\\
 G&=\min\left\{\frac1{\sqrt z},\frac{n}{\pi(n-1)z^{3/2}}\right\}.
 \end{aligned}
$$
For $n\ge11$ we claim
$$
 M_k\ge \mathcal R\,
 \frac{\sqrt R(1-4\sqrt\Delta/\pi)}
 {(1+zR)^{3/2}F^{1-\alpha}G^\alpha}.
 \tag{18}
$$
The point of this test is the gain $F=O(n^{-1/2})$.

First,
$$
 \frac{|g^{(k)}(0)|}{b_k}=
 \frac1\pi\int_0^\infty
     \frac{U_k(z)-U_k(z+x)}{b_k x^{3/2}}\,dx.
$$
Indeed use $\int_0^\infty(1-e^{-xy})x^{-3/2}dx=2\sqrt{\pi y}$, absolute integrability against the decaying modes, and monotonicity. By (15) the integrand before $x^{-3/2}$ is at least the positive part of
$1/(1+zS)-1/(1+(z+x)R)$. Substituting $u=xR/(1+zR)$ gives the lower bound
$$
 \frac{\sqrt R}{(1+zR)^{3/2}}\frac2\pi
 \left(\arccos\sqrt\Delta-\sqrt{\Delta(1-\Delta)}\right).
$$
Here the lower limit for the positive part is $u=\Delta/(1-\Delta)$. The last factor including $2/\pi$ is at least $1-4\sqrt\Delta/\pi$ by differentiation in $\sqrt\Delta$.

Next, $W(v)=(z-iv)^{-3/2}$. Absolute integration for the last derivative gives the bound $G$: for its first entry use $\int_0^\infty(1+v^2)^{-3/4}dv\le1+2<\pi$, and for its second use $\int_0^\infty(1+v^{2n})^{-1/2}dv\le1+1/(n-1)$.

### The uniform bound for the function itself

For the $g$ integral use $y=1/v$ on the positive half-axis. By reciprocity of $p$, writing $p(iy)=|p(iy)|e^{i\phi(y)}$, $\phi(0)=0$, we obtain
$$
 g(T)=\frac1\pi\operatorname{Re}\left[e^{3\pi i/4}
 \int_0^\infty \frac{e^{i(\varphi(y)+T/y)}}{\sqrt y}\,
 \frac{dy}{\sqrt{1+y^{2n}}(1+z^2y^2)^{3/4}}\right],
 \qquad
 \varphi(y)=\phi(y)-\tfrac32\arctan(zy).
$$
On $0\le y\le a=\sqrt{1-2/n}$ the function $\varphi$ is convex with
$\varphi'\ge p_0=2n/\pi-1.5z>0$. Indeed by M §3 at $v=y^2$,
$$
 \phi'(y)=\frac{\sum_{i=0}^{n-1} c_i v^i}{1+v^n},
 \qquad c_i=\csc((2i+1)\theta)=c_{n-1-i}.
$$
The weighted mean of $i$ in the numerator is at least $(n-1)v^{n-1}/(1+v^{n-1})$: in each reflected pair the share on the larger index is at least $v^{n-1}/(1+v^{n-1})$ and at most $1/2$. This lower bound on the mean is at least $nv^n/(1+v^n)$ since $n-1-nv-v^n\ge0$. Thus $\phi'$ is nondecreasing there and $\phi'(0)=\csc\theta\ge2n/\pi$. The integral beyond $a$ costs at most
$$
 2(1-(1-2/n)^{1/4})+\frac1{n-1/2}\le 2.3/n
$$
by splitting at one (use the mean value theorem and $n\ge11$).

For the remaining decreasing weight bounded by one, layer cake reduces matters to
$$
 \left|\int_0^b y^{-1/2} e^{i\Theta(y)}\,dy\right|\le 2.78/\sqrt{p_0},
 \qquad \Theta(y)=\varphi(y)+T/y,\quad 0<b\le a,\quad T\ge0.
 \tag{19}
$$
Write $s=\Theta(y)-\min_{[0,b]}\Theta$ with the natural extended value at zero. On each of at most two monotone branches, the change of variables gives density
$1/(\sqrt y\,|\Theta'(y)|)$ as a function of $s>0$, extended by zero past the branch. Each is nonincreasing: $\sqrt y\,\Theta'(y)=\sqrt y\,\varphi'(y)-T y^{-3/2}$ increases. The tangent line to $\varphi$ at $y$ gives
$$
 s\le\big(\sqrt{y\varphi'(y)}-\sqrt{T/y}\big)^2
$$
by minimizing the tangent line plus $T/u$ over all $u>0$. Hence the density is at most
$$
 \frac1{\sqrt{s}\,(\sqrt{p_0}+\sqrt T/y)}.
$$
If two points $y_-<y_+$ correspond to the same $s$, the secant slope of $\varphi$ is $T/(y_-y_+)\ge p_0$. Thus the sum of the two upper bounds is at most $1/\sqrt{p_0s}$, by $1/(1+p)+1/(1+q)\le1$ for $pq\ge1$. The same bound trivially holds for a single branch, including $T=0$.

The total density is decreasing, so integrate its superlevel intervals. At height $h$ the length is at most $1/(p_0 h^2)$, and the magnitude of the integral of $e^{is}$ over the interval is bounded by $2\sin(\tfrac12\min(\pi,1/(p_0 h^2)))$. The densities are integrable so the interchange is legitimate. After scaling $h$ by $\sqrt{p_0}$, the constant in (19) is bounded by
$$
 \frac2{\sqrt\pi}+2\int_{1/\sqrt\pi}^\infty\sin\left(\frac1{2u^2}\right)du
 \le \frac2{\sqrt\pi}+\sqrt\pi-\frac{\pi^{5/2}}{120}
       +\frac{\pi^{9/2}}{17280}<2.78 ,
$$
by the fifth-degree upper Taylor polynomial. This proves the bound $F$ and completes (18).

## 6. Explicit bounds without computation over orders

We record a uniform estimate on the common factor in (17) and (18):
$$
 \mathcal R\ge
 \sqrt{\frac{1-\alpha^2}{\pi j}}\,
 (\pi n/2)^{\alpha/2}
 \exp\left(-\frac1{12j}-\frac1{12k}-\frac1{12(n+k)}-0.0724H\right).
 \tag{20}
$$
Here are the details of the constants. Let $J(u)=\int_0^u\log\cot(\pi t/2)\,dt$. In $b_j=\sec(j\theta)\prod_{i=1}^j\cot(i\theta)$ split each logarithm into $-\log(i\theta)$ and $\log(i\theta\cot(i\theta))$. For the latter decreasing function the right sum differs from $n$ times the integral on $[0,j/n]$ by at least the final value minus the initial value. Since $\sec(j\theta)j\theta\cot(j\theta)\ge1$, Stirling's inequalities give
$$
 b_k=b_j\ge\frac{e^{nJ(\alpha)-1/(12j)}}{\sqrt{2\pi j}},
$$
using $J(1-u)=J(u)$. Apply the same factorial bounds, $\sqrt{2\pi s}(s/e)^s$ below and this times $e^{1/(12s)}$ above, to
$$
 D_k=\frac{n}{n+k}\frac{(n+k)!\,2^k k!}{r!(2k)!},
 \qquad \sigma_n=2^{n-1}n!.
$$
The exponential cost in $\mathcal R$ apart from the three indicated Stirling errors is
$$
 n\int_0^\alpha\left(1-\log4+\log\frac{1-t^2}{t\cot(\pi t/2)}\right)dt
 \le \tfrac12(\log\pi-1)H<0.0724H
$$
by the exact series argument in A §6 following (A24). The square-root factors give (20).

All decimal constants in the following bounds can be read as rationals. For example the numerical inequalities can be checked with $3.14159<\pi<3.14160$ and exponential series (for $0\le x\le10$, truncate at $60$ and bound the remainder by twice the next term).

### 6.1. Both $k,r\ge50$

Then $H\ge0.75j$ by considering $\alpha\le1/2$ and $\alpha\ge1/2$. In (20), if $\alpha\le1/2$ the leading factor is at least $\sqrt{0.75/(\pi j)}$. If $\alpha\ge1/2$, the two factors before the exponential together are at least
$\sqrt{1.5/\pi}\, n^{-r/(2n)}\ge\sqrt{1.5/\pi}\,(2r)^{-1/4}$,
using $n\ge2r$ and monotonicity of $(\log n)/n$. The three errors sum to at most $1/(4j)$. By (17), $S/R\le1.02^2$ and hence
$$
 M_k\ge 0.20\, j^{-1/2} e^{-0.073H}.
$$

Use $d_0=0.31\alpha^2$ from (5). We have $\beta\ge(1-1/r)(2k+1)/(2k+3)\ge0.96$ and $t_0=0.31kH/(2k+1)\ge0.153H$. In (9) the first exponential is at most $e^{0.62-0.146H}$ since $t_1\ge H/4$. Using the first entry of (10) bounds the total near contribution by $4j^{-1}e^{-0.146H}$. This is below $M_k$ since $(20/\sqrt{50})e^{-0.073\cdot37.5}<1$.

By (11)–(13), $H/r=\alpha(1+\alpha)\le2$, and $t_c\ge H/4$, the central contribution is at most
$$
 (9+6\sqrt H)\frac{2.1}{\sqrt{kH}}e^{1-0.24H}.
$$
Its ratio to the endpoint lower bound is at most $10.5(9/\sqrt H+6)e^{1-0.167H}<1$ since $H\ge37.5$.

### 6.2. $n\ge256$ and $3\le k\le49$

Use (18) with $z=1/10$. For transparency, the following bounds keep the factor $n^{\alpha/2}$ from (20) until it cancels. We have $\alpha\le49/256$, $H\ge0.963k$,
$$
 F\sqrt n\le1.156,\qquad G\le\sqrt{10},\qquad
 0.984\,\frac{k\pi}{2n}\le R\le\frac{k\pi}{2n\cdot0.954}.
$$
Indeed $\cos(k\theta)\ge0.954$ and $\sin(k\theta)/(k\theta)\ge0.984$ by quadratic lower bounds. Also
$$
 S-R=\frac{\sin(2\theta)}{2\cos(k\theta)\cos((k-1)\theta)}
 \le \frac{\pi}{512\cdot0.954^2},\qquad
 1-\frac4\pi\sqrt\Delta>0.966 .
$$
Substituting these estimates gives
$$
 M_k\ge
 \frac{\sqrt{0.963\cdot0.984/2}\cdot0.966}{1.156}\,
 e^{-1/18-1/3072}\,
 (1.156\sqrt{\pi/20})^{k/256}
 \exp\left(-0.0724 k-\frac{0.15\pi k}{512\cdot0.954}\right)
 >0.543 e^{-0.077k}.
$$
Here $j=k$, and $(1+zR)^{-3/2}\ge e^{-1.5zR}$. For the last comparison the prefactor including $e^{-1/18-1/3072}$ exceeds $0.543$, and $1.156\sqrt{\pi/20}>e^{-0.79}$.

For $k\le29$, (6) suffices: $W\le1.34/(k+1)<C$ using $r\ge207$, and $C<0.543e^{-0.077k}$ by checking $k=3,29$ and concavity of $\log(2k+1)-0.077k$.
For $k\ge30$ use $d_0=0.25\alpha^2$ from (5). Then $\beta\ge0.96$, $t_0\ge0.118k$, $t_0/t_1\le0.50$. The first entries of (9) and (10) sum to at most $3e^{-0.112k}/k$, strictly below the endpoint lower bound. For the central region use the same central estimate as in §6.1 (it needs $r\ge50$ and $\beta\ge0.96$). Its ratio to the new lower bound is at most
$$
 \frac{2.1}{0.543\sqrt{0.963}}\frac{9+6\sqrt{k}}{k}
 e^{1-(0.24\cdot0.963-0.077)k}<1
$$
by evaluating at $30$ and monotonicity.

### 6.3. $n\ge256$ and $4\le r\le49$

Here $j=r$, $k\ge207$, $\alpha>0.8$, $r\le B\le1.13r$, $r\le H\le2r$. In (20), the product of the factors before the exponential equals
$$
 \sqrt{(1+\alpha)/\pi}\,(\pi/2)^{\alpha/2}n^{-r/(2n)}
 \ge \sqrt{1.8/\pi}\,(\pi/2)^{0.4} e^{-r(\log256)/512}.
$$
The Stirling errors sum to less than $0.022$ and $S/R\le(1+1/207)(1+1/4)$. Thus (17) gives
$$
 M_k>0.35 e^{-0.156r}.
$$

Take $d_0=0.31\alpha^2>0.20$ by (5), so $t_0\ge0.20r$ and $\beta>0.746$. If the near region occurs, $t_0<t_1$; the first entry of (9) is at most $e^{1-0.149r}/207$. For $r\ge5$ the second entry of (10) is at most
$$
 \frac{1.13\cdot1.2}{r-1}\,0.8^{r-1},
$$
using decrease in $d_0$. The sum is below $0.35e^{-0.156r}$: after division by that lower bound the first term is below $0.054$ at $r=49$ and the second below $0.87$ at $r=5$, the respective worst ends. For $r=4$, $d_0\ge0.30$ and $B\le1.01r$; use $1.01\cdot1.30\cdot0.70^3/3$ instead for (10), again sufficient.

In the central region, for $r\le24$, $C\le3/415<0.35e^{-0.156\cdot24}$. For $r\ge25$, $d_c\ge0.40$, $D\ge0.96(n+k)r$, $\beta>0.95$. Thus (13) gives $E(t_c)\le0.107 e^{1-0.38r}/\sqrt r$, while the bracket in (11) is at most $2.13+1.695\sqrt r$. The product is at most $0.24 e^{1-0.38r}<0.35 e^{-0.156r}$.

This completes the analytic comparisons. The only orders not covered in (2) are $7\le n<256$, $\min(k,r)<50$.

## 7. The remaining finite inequalities

Here we use the [exact replay](checks/karlin-finite.py). The loops and integer tests are described explicitly below. In particular this is not numerical optimization over the function class or a check at sampled values of $\sigma$.

For every $7\le n<256$, $3\le k\le n-4$, $\min(k,n-k)<50$, the replay computes an upper bound for (3) and verifies a strictly larger lower bound on $M_k$.

**Upper bounds.** Start with (6) in the near and central regions. In each region take the better of the available bounds, then take the larger of the two regional bounds.

* For $n\ge16$, $n\le80$, $r\le7$, take $b$ from (5) capped at $0.39,0.42,0.46$ according as $n<20$, $20\le n<50$, $n\ge50$, except that $(n,r)=(16,4)$ uses $b=0.39$. Set $d_0=0.999b$ for $r=4$ and $0.8b$ otherwise. Check (4) and the derivative-root test of §2. To check the latter, put $y_i=\min(b,2\sin^2(i\theta))-d_0/2$ for $0\le i\le n-2$. The elementary symmetric polynomials of degrees $0,\ldots,r-1$ of these signed numbers are the coefficients at degrees $n-1,\ldots,k$ of $P_b(d_0/2-X)$. The code computes these symmetric polynomials for **lower** rounded values of $y_i$ by multiplying $\prod(1+y_i X)$ up through degree $r-1$. Their strict positivity makes the $k$th derivative in $X$ positive for $X\ge0$ for the polynomial with those rounded roots, hence gives the required root comparison for the true roots by monotonicity from §2.
* Otherwise, for $n\ge16$ and $k\ge25$ take the first choice in (5), checking $n(2b)^{n-1}<1$. In both collar cases the additional near estimate is the **second** entry of (9) plus (10).
* For $k\ge25$ use (11) as an additional central estimate. For $3\le k\le5$ and $12\le n\le80$ use the analytic bound $1/5$ from §4.

**Lower bounds.** For $7\le n\le15$ first try the same triples as in [the third terminal order proof](N-MINUS-THREE.md). For the triple $u<v<w$ in units of $10^{-6}$, form
$$
 A(y)=2^{n-1}\big(2(u-y)_+^n-2(v-y)_+^n+(w-y)_+^n\big),\qquad y\ge0.
$$
The replay independently checks oscillation less than two: subdivide each of $[0,u],[u,v],[v,w]$ into $32$ equal parts. On a part $[p,q]$, the Bernstein coefficients of $(z-y)_+^n$ are zero if $z\le p$, and $(z-p)^{n-i}(z-q)^i$ for $0\le i\le n$ if $z\ge q$, by the binomial theorem. The combined coefficients bound the range by convexity; include also zero beyond $w$. Thus a constant shift gives an admissible function since the last derivative has magnitude at most $\sigma_n$. The endpoint lower bound is
$$
 \frac{\sigma_n(2u^r-2v^r+w^r)}{r!D_k}.
$$
All $n\le11$ pass this spline test. For any pair not passing it, or with $n>15$, try (17), then (18) with $z=0.10,0.25,0.50,1,1.50,0.03$ in that order, stopping at the first strict success.

**Arithmetic.** All interval endpoints are integers in units $10^{-34}$. The basic operations round outward by integer division; square roots use integer square root. Machin's formula with alternating arctangent series encloses $\pi$. The sine series through degree $31$ with error between zero and the degree-$33$ term encloses $\sin(i\theta)$ for $0\le i\le n$. The integer bisection `nth` encloses $\sigma_n^{1/n}$; the $b_i$ are formed from their trigonometric ratios, and $D_k$ by exact division.

In (6) the exponent $\alpha$ of a base greater than one is rounded **up** to a multiple of $2^{-20}$; the value is enclosed by twenty square-root steps consuming the numerator bits from least significant to most significant. The decays $e^{-t}$ used for upper bounds are majorized by $(1+t/2^{24})^{-2^{24}}$. When choosing between bounds the code chooses by upper endpoints. In (18) it avoids fractional powers in the comparison: if $Y_*$ is the computed upper bound and $J_*$ is the numerator including $\mathcal R$, check positivity and compare $(J_*/Y_*)^n$ with $F^rG^k$, using a lower endpoint on the left, upper endpoints on the right. These last integer powers have equal scaling because $r+k=n$.

Run `python3 checks/karlin-finite.py` with assertions enabled. The replay gives:

| Test | Number |
|---|---:|
| Pairs | 18,879 |
| First strict success: spline | 40 |
| First strict success: (17) | 13,683 |
| First strict success: (18) | 5,156 |
| Additional collar checks by polynomial | 260 |
| Additional collar checks by barrier | 13,430 |

In particular every residual pair has a strict contradiction to (3). Together with §6 this proves (2)'s strict comparison, hence (1) by the cases cited in §1.

The optional independent [low-order rational replay](checks/karlin-low-orders.py) supplies a redundant check for the two low-order high-cap cases.
