# Sharp pointwise factors for diamond restrictions

Research draft; companion to the [global Markov theorem](PROOF.md). The gap between the real pointwise estimates for the zero-free diamond is described in [Erdélyi's slides, pp. 15–16](https://people.tamu.edu/~terdelyi/talks-online/slides_markov.pdf#page=15). The following theorem treats the number of exceptions and the aperture simultaneously. The analogous real and complex factors for a **disk** restriction, recorded on pp. 17–18 there, are prior work. In particular the orders at the limiting vertical strip agree with those disk factors. The slides' separate global summary on p. 15 includes $\alpha=1$ for complex polynomials; the explicit vertical-ray example in the companion global proof shows that the logarithm is needed at the strip limit.

## 1. Statement

Use the notation and zero restrictions of the global theorem on $[0,2]$. Thus $n\ge1$, $0\le k\le n$, $m=k+1$, $0<\alpha\le1$, $\theta=\pi\alpha/2$, $\lambda=2-\alpha$, $\beta=1/\lambda$. We write $\sigma=\sin\theta$. For a point at distance $y$ from the nearer endpoint define
$$
 Y=\min(1,(m/n)^\lambda),\qquad
 r=\max(y,Y),\qquad A=nr^\beta,\qquad
 T_r=\min(\log(e/r),1/(1-\alpha)).
$$
Use the same infinite-entry convention for $\alpha=1$ as in the global theorem. Write $B_{\mathbb F}(y)$ for the supremum of $|p'(y)|/\|p\|_{[0,2]}$ under the same restrictions: degree at most $n$, at most $k$ roots in the open diamond, coefficients in $\mathbb F$. Reflection takes care of the other half. Then
$$
 \boxed{\begin{aligned}
 B_\mathbb R(y)&\asymp
 \begin{cases}
 \min(m^2/Y,\ m/\sqrt{Yy}),&0\le y\le Y,\\[2pt]
 r^{-1}\min(A,\sqrt{mA/\sigma}),&Y<y\le1 ,
 \end{cases}\\
 B_\mathbb C(y)&\asymp B_\mathbb R(y)+ A T_r/r.
 \end{aligned}}
 \tag{1}
$$
The term with $y=0$ in the denominator is interpreted as infinite. All comparison constants are absolute. In particular, for fixed $0<\alpha<1$ and $k=0$ the real factor is of order
$\min(n^\lambda,\sqrt n\, y^{\beta/2-1})$ and the complex factor of order $\min(n^\lambda,n y^{\beta-1})$, with angle-dependent constants in these simplifications.

## 2. Local upper estimates

Normalize $\|p\|=1$. Take any real anchor $u\in[0,2]$ with $p(u)\ne0$, $L=-\log|p(u)|$. Use §§2–3 of the global proof at scale $h=r/100$, reflecting if $u>1$. Since $m\le2A$, $nh^\beta\le A$ and $\log(e/h)\lesssim\log(e/r)$, estimates (5) and (6) there give, with $v_a=h/|u-a|$,
$$
 \sum_a\log(1+v_a)\lesssim A T_r+L,\qquad
 \sum_{v_a\ge1/800}\log(1+v_a)
 +\sum_{v_a<1/800}\left(v_a^2+h|\operatorname{Re}(1/(u-a))|\right)
 \lesssim A+L.
 \tag{2}
$$
Changing the numerical threshold costs only an absolute factor since the quadratic term controls the intermediate range. Hence there is a real $B$ with $r|B|\lesssim A T_r+L$, zero for real polynomials, such that
$$
 f(z)=e^{-iB(z-u)}p(z),\qquad |f(z)|\le e^{-L}\exp(C(A+L))
 \quad (|z-u|\le4r).
 \tag{3}
$$
Indeed use the imaginary part of the logarithmic derivative contributed by $v_a<1/800$, just as in the global proof.

Recall the local slit estimate used there. If an analytic function has modulus at most $S$ on an interval $J$ and $Se^U$ in the disk centered at its midpoint of radius $|J|$, $U\ge1$, then on $J$,
$$
 |f'(t)|\lesssim S\min\left(\frac{U^2}{|J|},
 \frac U{\sqrt{(t-\inf J)(\sup J-t)}}\right).
 \tag{4}
$$
In the Joukowski parametrization of the global proof, the composed function is bounded by $Se^{C U|\log|w||}$ on $1/2\le |w|\le2$. The first estimate is the same square-root argument as there. The second follows by Cauchy's estimate at unit preimages with radius $1/(4U)$ and the chain rule. The same parametrization gives $|f(z)|\le S\exp(CU|\operatorname{Im}z|/|J|)$ for real part in the middle half of $J$ and $|\operatorname{Im}z|\le c|J|$: here the inverse branches have bounded derivative after normalization.

Take $J=[0,2r]$ and an anchor of maximum modulus on $J$. Apply (4) to (3) with $S=e^{-L}$, $U=C(A+L)$, and restore the phase. This proves both upper bounds for $y\le Y$, where $A\asymp m$, and gives $B_\mathbb C(y)\lesssim A T_r/r$, $B_\mathbb R(y)\lesssim A/r$ when $y=r>Y$.

Suppose now $y=r>Y$ and the polynomial is real. Call roots outside the diamond ordinary. Their distances from $r$ are at least $\sigma r$, by the four lines bounding the diamond (or the strip). Take a new anchor $u$ maximizing $|p|$ on $[r-\sigma r/16,r+\sigma r/16]$ and use its $L$ in (2) and (3). We claim
$$
 r^2\sum_{a\ {\rm ordinary}} |r-a|^{-2}
 \lesssim \frac A\sigma+\frac{L}{\sigma^2}.
 \tag{5}
$$
Roots at distance at least a fixed small multiple of $r$ already cost $O(A+L)$ by (2), using the distance comparison with $u$. For nearer ones apply the middle-interval growth estimate after (4) on $[0,2r]$ with $S=1$, using (3) and $B=0$. On $|z-u|\le 2tr$ for $0<t<c$ we have $\log|p(z)|\le C(A+L)t$. Jensen's formula centered at $u$ therefore bounds the number of roots in $B(u,tr)$ by $C(At+L)$. Sum over dyadic radii from $\sigma r/2$ up to a fixed fraction of $r$, using $|u-a|\asymp |r-a|\ge\sigma r$ for ordinary roots. This proves (5).

Write $p=P Q$ with $P$ the ordinary factors, $Q$ of degree $\le k$. Put
$$
 l=c_0 r\sqrt{\frac{m}{A/\sigma+(m+L)/\sigma^2}},
$$
where $c_0$ is a sufficiently small absolute constant. For $|z-r|\le l$ the Taylor expansion and (5) give
$$
 |P(z)|=|P(r)|\exp(D\operatorname{Re}(z-r)+O(m)),
 \qquad D=P'(r)/P(r)\in\mathbb R .
$$
The error is uniform since $l\le c_0\sigma r$. On the real interval of displacements from $r$ of size between $l/2$ and $l$ with the sign of $D$ (either sign for zero), we have
$|Q|\le |P(r)|^{-1}\exp(-L-|D|l/2+O(m))$.
By polynomial extrapolation this persists with adjusted $O(m)$ throughout $|z-r|\le l/4$: map that interval to $[-1,1]$ and use the Chebyshev expansion of the degree-$k$ polynomial on a fixed disk. Multiplying back shows $|p(z)|\le\exp(-L+O(m))$ on that disk. Use (4) on the centered interval of length $l/4$ to get
$$
 |p'(r)|\lesssim e^{-L}m/l
 \lesssim r^{-1}(\sqrt{mA/\sigma}+m/\sigma).
$$
If $m\le A\sigma$ the second term is absorbed by the first; otherwise use the earlier $A/r$ bound. This completes the upper estimates.

## 3. A movable peak

Use $P_N$ from (11) of the global proof, with all the same absolute constants. Write $q_N(u)=P_N(u/N^\lambda)$. For $N$ sufficiently large and $0\le u\le u_0$ with $u_0>0$ absolute, $g_N=-\log q_N$ satisfies
$$
 0<c\le g_N'(u)\le C,\qquad |g_N''(u)|\le C .
 \tag{6}
$$
Indeed at zero the lower derivative follows from (8) there. The upper follows from
$N^{1-\lambda}+\cos\theta\sum_{j\le 8N}j^{-\lambda}\lesssim1$,
and the log second derivative is bounded on a fixed neighborhood by $C(N^{1-2\lambda}+\sum j^{-2\lambda})$. The same product using one of the two rays twice as in §5 there has modulus $q_N$ on this interval and imaginary logarithmic derivative of magnitude
$$
 2\sin\theta \sum_{j=M_0+1}^{8N}
 \frac{j^{-\lambda}}{|1-e^{i\theta}u/j^\lambda|^2}
 \gtrsim \sigma \min(\log(eN),1/(1-\alpha)),
 \tag{7}
$$
where $M_0$ is the fixed starting cutoff and the sign is chosen consistently.

Take $N=\lceil N_0 r^{-\beta}\rceil$ with $N_0$ a large absolute integer, $v=t/r$ and $x=y/r\in[0,1]$. Let
$$
 E(v)=q_N(\delta v),\qquad d(v)=-\log E(v),\qquad b(v)=v d'(v).
$$
Here $\delta>0$ is a sufficiently small absolute constant, unrelated to the angle. As a polynomial of $t$, $E$ has degree at most $C_0 r^{-\beta}$ with $C_0$ absolute and all its roots are ordinary: the argument of $P_N$ is $\delta t/(r N^\lambda)$, a dilation by a factor less than one, so the roots are moved farther out on the same rays or beyond the far endpoint. Throughout $0\le v\le2/r$, we have $0<E(v)\le(1+c_*\delta v)^{-2}$ by (8) there.

Fix a sufficiently large absolute $V\ge4$ and then $\delta$ sufficiently small. On $[0,V]$, (6) gives $d'(v), b'(v)\in[c\delta,C\delta]$, with $c,C$ independent of $V$ if $\delta V$ is small. We may also arrange
$$
 2\log(1+c_*\delta v)\ge 10(C+1)\delta(1+\log v)
 \qquad(v\ge V).
 \tag{8}
$$
In fact first choose a small $\delta_0>0$ making this true for all sufficiently large $v$ with $\delta_0$ in place of $\delta$, then fix $V$ and decrease $\delta\le\delta_0$, using concavity.

Assume $A$ exceeds a sufficiently large absolute threshold. Put
$$
 M=\lfloor A/(4C_0)\rfloor,\qquad
 j=\lfloor M b(x)\rfloor,\qquad W(v)=v^j E(v)^M.
$$
Here $M\asymp A$, $j\le M$ and $\deg W\le n/2$ after enlarging $C_0$ if necessary. When $x=0$ take $j=0$, so $W(0)=1$. The powers $v^j$ cost no exceptional roots since the endpoint is outside the open diamond. We claim
$$
 \log\frac{W(v)}{W(x)}
 \le
 \begin{cases}
 C_1-c_1 M(v-x)^2,&0\le v\le V,\\
 -c_1 M\log v,&V\le v\le 2/r .
 \end{cases}
 \tag{9}
$$
Use the convention $\log0=-\infty$. On the first interval the maximizer $s$ is determined by $M b(s)=j$, so $0\le x-s\le C'/M$; the log derivative $(j-M b(v))/v$ gives loss at least $c\delta M(v-s)^2/(2V)$ from its maximum. The value at $x$ is within constant log loss of that maximum since $j\log(s/x)\le0$ and $M(d(x)-d(s))=O(1)$ (take the log term zero for $j=0$). The tail follows from (8), $j/M\le C\delta x$, $x\log(1/x)\le1$, and $d(x)\le C\delta$. For $x=1$ we may alternatively use $j=\lceil M b(1)+\sqrt M\rceil$: then $s-1=O(M^{-1/2})$ and the loss at $1$ is $O(1)$ by integrating the log derivative on $[1,s]$. The tail estimate still holds for $M$ sufficiently large, and $|W'(1)|\ge\sqrt M W(1)$ with this alternative.

We dispense here with bounded $A$. In that case $r\le (C/n)^\lambda$ with $C$ absolute. Use just $P_{N'}(\delta' t)$ for $N'$ a sufficiently small fixed proportion of $n$, and $\delta'>0$ fixed small enough that $\delta' y (N')^\lambda\le u_0$. By (6) the real derivative has magnitude $\gtrsim n^\lambda$ at $y$ and the norm is one; by (7) the complex version adds the order $n^\lambda T_r$ for $\alpha\ge1/2$ since $r\ge n^{-\lambda}$. For smaller angles $T_r$ is bounded. These suffice for (1) when $A$ is bounded. If $n$ itself is too small to take $N'$ this way, the linear polynomial $1-t/2$ suffices.

## 4. Endpoint regime and the complex term

Throughout the remaining proof $A$ is large. If $y\le Y$, then $A\asymp m$, so $k$ is large. Multiply $W(v)$ from (9) by
$$
 T_l(1-2v/B)-T_l(1-2x/B)
$$
with $l\asymp m$, $1\le l\le k$, and $B\in[V,4V]$. Take $l$ a sufficiently small fixed proportion of $m$, so that $l\le c_1 M/4$ and the degree fits. The factor has at most $k$ zeros; its growth on $v\ge V$ is bounded by $2(4v)^l$ and is absorbed by (9). Its derivative at $x$ can be made $\gtrsim\min(l^2,l/\sqrt x)$ by choosing $B$. Indeed the derivative in modulus is $(2l/B)|\sin(l\varphi)|/\sin\varphi$ with $\varphi=2\arcsin\sqrt{x/B}$. For $x>0$, as $B$ varies this phase $l\varphi$ covers an interval of length comparable to $l\sqrt{x}$ with fixed constants, on which the maximum absolute sine is at least a constant times $\min(1,l\sqrt x)$; at zero use $T_l'(1)=l^2$. Since the factor vanishes at $x$, the product derivative is exactly its derivative times $W(x)$. This proves the endpoint real lower bound after dividing by $r$ for the change of variable.

For $\alpha\ge1/2$ use the complex version of $E$ in $W$. By (7) the imaginary logarithmic derivative at $x$ has magnitude $\gtrsim M T_r$, and (9) controls the norm. For $\alpha<1/2$ we need only a complex derivative of order $M$ in the $v$ variable. Multiply $W(v)$ by $(1+i(v-x))^l$ with $l$ a sufficiently small fixed proportion of $M$. The additional root corresponds to $t=y+ir$, outside the open diamond since $r\ge y$ and $\tan\theta\le1$. The growth of the multiplier is absorbed by (9) on both intervals and its imaginary logarithmic derivative at $x$ is $l$. These constructions prove the complex contribution $A T_r/r$ in both regimes. The real lower bounds are of course available for the complex class too.

## 5. A finer peak for the real interior estimate

Now $y>Y$, $r=y$, $x=1$, $m<A$. To obtain constants independent of small apertures, we need an extra localization scale. For integers $J\ge2$ set
$$
 h_J(s)=\sum_{a=0}^{J-1} e^{-a/J}(1+i s)^a(1-i s)^{J-1-a},\qquad
 H_J(s)=\frac{h_J(s)\overline{h_J(\bar s)}}{h_J(0)^2}.
$$
Set $H_1=1$. Zeros of $h_J$ satisfy $|1+i s|=e^{1/J}|1-i s|$ by the geometric sum ($s=-i$ is not a zero), so every root of $H_J$ satisfies
$$
 |\operatorname{Im}s|=\tfrac12\tanh(1/J)(1+|s|^2)
 \ge \frac{1+|s|^2}{4J}.
 \tag{10}
$$
Thus $H_J(v-1+\Delta)$ as a polynomial of $t$ has only ordinary roots whenever $J\sigma$ is sufficiently small and $|\Delta|\le1$ is real: for a root, $\tan\theta\le 2\sigma$ and the real part of $v$ is at most $2+|\operatorname{Re}s|$.

For real $s$ and $J\ge2$ we have
$$
 \log H_J(s)\le (J-1)\log(1+s^2)
 -c_2\log(1+J^2s^2)\,\mathbf1_{\{|s|\le V\}} .
 \tag{11}
$$
Indeed after division by $(1+s^2)^{J-1}$ we have the squared modulus of the characteristic function of the probabilities $p_a=e^{-a/J}/\sum_{0\le b<J}e^{-b/J}$ on $0\le a<J$ at frequency $\varphi=2\arctan s$. It is bounded by one. For $J|s|$ small its deficit from one is comparable to $J^2 s^2$, by summing $p_ap_b(1-\cos((a-b)\varphi))$ and using $p_a\asymp 1/J$. For $|s|\le V$ and $J|s|$ large, the geometric sum bounds the modulus by $C_V/(J|s|)$. In between the modulus is bounded away from one: for bounded $J$ use compactness and strictness at nonzero $|\varphi|<\pi$; along $J\to\infty$ with $Js\to u\ne0$ the normalized sum tends to $\int_0^1 e^{-v}e^{2iuv}\,dv/\int_0^1 e^{-v}\,dv$ of modulus strictly less than one. This proves (11). The small-argument calculation also gives for $0\le s\le c_3/J$ and all sufficiently large $J$,
$$
 |\log H_J(s)|\lesssim J^2s^2,\qquad
 (\log H_J)'(s)\le -c_4 J^2s .
 \tag{12}
$$
In fact the derivative of the deficit just used is
$\sum p_ap_b (a-b)\sin((a-b)\varphi)\varphi'\gtrsim J^2s$,
and restoring $(1+s^2)^{J-1}$ adds at most $2Js$ to the log derivative.

In the following choices all small constants are fixed in order. Choose $\eta>0$ sufficiently small compared with $c_1$ in (9), and then $\eta'>0$ sufficiently small compared with $\eta$ and the requirement in (10). Put
$$
 J=\max\{1,\lfloor\eta'\min(1/\sigma,M/m)\rfloor\},\qquad
 D=\lfloor\eta M/J\rfloor .
$$
Thus $J\asymp\min(1/\sigma,A/m)$ and $D\asymp M/J$ (increase the large-$A$ threshold as needed). The extra degree is at most $2\eta M$. For $s=v-1$, let $Z(v)=W(v)H_J(s)^D$, taking $j=\lfloor M b(1)\rfloor$ in $W$. Combining (9) and (11) gives
$$
 \log\frac{Z(v)}{Z(1)}
 \le
 \begin{cases}
 C_2-c_5 (M/J)\log(1+J^2s^2),&0\le v\le V,\\
 -c_5 M\log v,&V\le v\le 2/r.
 \end{cases}
 \tag{13}
$$
The positive error is at most $\eta M\log(1+s^2)$, absorbed by (9); for $J=1$ use $\log(1+s^2)\le s^2$.

For $k\ge1$ choose an odd integer $l\le k$ with $l\asymp m$ and $l J/M$ sufficiently small compared to $c_5$. This is possible since $M/J\gtrsim m$ and can also be made larger than any fixed threshold by reducing $\eta'$ and increasing the large-$A$ threshold (the constants in (13) do not depend on $\eta'$). Multiply $Z(v)$ by
$$
 T_l(s/h_*),\qquad h_*=B_*\sqrt{l/(MJ)}
$$
with $B_*$ large and fixed. This stays within the degree budget and introduces at most $k$ exceptional roots. We check that the new norm is $O(Z(1))$. Write $\epsilon=lJ/M$, $u=J|s|$. On $[0,V]$ the log growth of the Chebyshev factor is at most $l\log^+(2u/(B_*\sqrt\epsilon))$. For $u\le1$,
$$
 \epsilon\log^+(2u/(B_*\sqrt\epsilon))\le C u^2/B_*^2;
$$
for $u>1$ the left hand side is at most $\epsilon(\log(2u)+\tfrac12\log(1/\epsilon))$. Thus both are bounded by $c_5\log(1+u^2)$ with these choices. For $v\ge V$ use $1/h_*=(M/l)\sqrt\epsilon/B_*\le M/l$ and
$l\log(2v M/l)\le c_5 M\log v$ since $l/M\le\epsilon$ is small. This proves the norm claim by (13). The factor vanishes at $v=1$ and its derivative there has magnitude $l/h_*\asymp\sqrt{mMJ}$.

Finally suppose $k=0$. For bounded $J$ the alternative $j$ in §3 already gives the required order $\sqrt M$. For larger $J$ use
$$
 W(v)H_J(v-1+\Delta)^D,\qquad
 \Delta=c_6/\sqrt{MJ},
$$
with small fixed $c_6>0$ and the original $j=\lfloor M b(1)\rfloor$. By (10) the roots are still ordinary. The positive log growth of the additional factor is at most $\eta M\log(1+(v-1+\Delta)^2)$, so (9) bounds the norm by $C W(1)$, using $M\Delta^2=O(1)$. At $1$ its value is bounded below by a fixed positive constant by (12), as $D J^2\Delta^2=O(1)$. Its logarithmic derivative is at most $-c D J^2\Delta\le -c'\sqrt{MJ}$, since $\Delta\le c_3/J$. The logarithmic derivative of $W$ there is nonpositive, so no cancellation occurs.

In both cases, converting derivatives back to $t$ gives order at least
$$
 \frac{\sqrt{m M J}}r\asymp\frac1r\min(A,\sqrt{m A/\sigma}),
$$
as required. This proves (1).
