# Sharp Bernstein growth under parity separation in the plane

Research draft. Proposed argument, not externally reviewed.

## Result

Write $D_x=(2\pi)^{-1}\partial_x$, $D_y=(2\pi)^{-1}\partial_y$. For positive integers $a,b,p,q$ with $p/a+q/b=1$, suppose that **$a,b$ are even and at least one of $p,q$ is odd**. Let $\mathcal D$ be any collection of pairs $(u,v)$ of nonnegative even integers with $u/a+v/b=1$, including $(a,0)$ and $(0,b)$. Then
$$
 \boxed{\quad
 \sup_f \frac{\|D_x^pD_y^q f\|_1}
 {\displaystyle\sum_{(u,v)\in\mathcal D}\|D_x^uD_y^v f\|_1}
 \asymp \frac{\log N}{\log\log N}\quad (N\longrightarrow\infty).\quad}
\tag{1}
$$
Here $f$ ranges over trigonometric polynomials of degree at most $N$ in each variable on the probability torus $\mathbb R^2/\mathbb Z^2$, with positive denominator. Constants may depend on the orders. The ordinary derivative convention gives the same order. It suffices to treat real $f$, by taking real and imaginary parts.

The conclusion still holds after multiplying all differential operators by a common monomial $D_x^iD_y^j$. Indeed the upper bound applies to the common derivative and our lower examples have spectra avoiding both axes. Thus this covers the planar interior case of the parity condition in [Kazaniecki and Wojciechowski, *Rev. Mat. Iberoam.* 40 (2024), Theorem 2.3, p. 903](https://ems.press/content/serial-article-files/47547#page=3), with [preprint in 2022](https://arxiv.org/abs/2206.13666). To see this, all multi-indices are collinear by weighted homogeneity. Subtract the coordinatewise minima of the two extremal denominator indices to reduce those to $(a,0),(0,b)$. All differences are integer multiples of the primitive lattice step on their line. A parity functional separating the numerator and agreeing on all denominators takes odd value on the primitive step, so the denominator differences are **even multiples** of that step and the numerator difference an odd multiple. This is precisely the displayed situation. We require the numerator strictly between the two extremal indices. This statement does not concern the different all-even balanced case $p=a/2,q=b/2$ with both $p,q$ even.

The upper bound uses only the pure derivatives. For unequal orders its main input is a local sign-sensitive estimate: a function concentrated spectrally near a genuinely curved characteristic set cannot be nearly one-signed and have large interior $L^2/L^1$. The argument uses the absence of three-wave resonances, including interactions of two very high frequencies and a much smaller one. Equal orders have actual resonances; we give their separate wave estimate below.

## 1. Local reduction

Put $Q_j=(-j,j)^2$ and let $\chi$ be a fixed nonnegative smooth cutoff equal to one on $Q_3$ and supported in $Q_4$. Use the dilations and quasi-radius
$$
 D_t^{\rm dil}(x,y)=(t^b x,t^a y),\qquad
 d(x,y)=(x^{2a}+y^{2b})^{1/(2ab)},\qquad Q=a+b.
$$
Write $m(\xi,\eta)$ for a smooth multiplier off zero, invariant under these dilations and supported where $1/2<|\eta|^b/|\xi|^a<2$. Denote its Euclidean operator by $T$. When $a=b$ suppose $m$ even under simultaneous reversal of both variables.

**Local lemma.** Let $\ell=(\ell_1,\ell_2)$ be any real unit vector. For smooth real $A,E$ on $Q_8$ satisfying
$$
 \mathcal P_\ell A=D_x^a E,\qquad
 \mathcal P_\ell=\ell_1D_x^a+\ell_2 D_y^b,
\tag{2}
$$
there is an integer $M$ depending only on the orders for which
$$
 \|T(\chi A)\|_{L^1(Q_1)}
 \le C\big(\|A\|_{L^1(Q_8)}+\|E\|_{C^M(Q_8)}
           +\min(\|A_-\|_{L^\infty(Q_8)},\|A_+\|_{L^\infty(Q_8)})\big).
\tag{3}
$$
The constant is uniform in $\ell$, with $m$ fixed. Normalize the parenthesis to at most one, and by sign reversal take $A\ge-1$ on $Q_8$.

Let $P(\xi,\eta)=\ell_1(i\xi)^a+\ell_2(i\eta)^b$. First consider the case without a characteristic direction of ratio $|\eta|^b/|\xi|^a\in[1/4,4]$. Then $m/P$ is uniformly smooth on $d=1$, extended by zero as needed. In fact whenever this smooth quotient exists with uniform bounds, (3) follows even without a sign restriction. Low frequencies $d\lesssim1$ are bounded by $\|\chi A\|_1$ and the volume of the frequency region. At high frequencies write the transform of $T(\chi A)$ as $m/P$ times the transform of
$$
 \mathcal P_\ell(\chi A)=\chi D_x^a E+[\mathcal P_\ell,\chi]A .
$$
The first term costs $O(1)$ in $L^2$ by Plancherel. The commutator is a finite sum of derivatives of products of $A$ with derivatives of $\chi$, and the outer derivative is of strictly smaller weighted order than $ab$. The resulting high-frequency multipliers have integrable kernels with uniform norm: each smooth dyadic annulus $d\asymp s\ge1$ has, after rescaling, smooth symbol bounds $O(s^{-\nu})$ for some $\nu>0$, giving the same $L^1$ kernel bound by integration by parts. Sum the annuli. This proves the claimed reduction. We next suppose a characteristic direction of the indicated ratio exists.

### 1.1. Unequal orders: control by a cubic integral

After interchanging the coordinate names assume $a>b$; in the interchanged case the source in (2) is a derivative in the other variable, which does not change any estimate below. Put $\theta=b/a<1$ and write
$$
 R(\xi,\eta)=|\xi|+|\eta|^\theta,\qquad
 D(\xi,\eta)=\big||\xi|-\tau|\eta|^\theta\big|,
$$
where $P$ vanishes precisely on $D=0$, with $\tau$ bounded above and away from zero. The two coefficients of $P$ have magnitudes bounded below by constants. We have
$$
 |P|\gtrsim D R^{a-1},\qquad
 |\partial^\alpha P|\lesssim R^{a-1}\quad(|\alpha|\ge1,\ R\gtrsim1)
\tag{4}
$$
by factoring the difference of the two powers and using $a>b$.

For $1\le u<v\le6$ take $0\le\psi\le1$ equal to one on $Q_u$, supported in $Q_v$, with all fixed-order derivatives bounded by the corresponding inverse powers of $h=v-u$ up to constants. Write $F=\widehat{\psi A}$, with Fourier convention $e^{-2\pi i x\cdot\xi}$. For any fixed integer $k$ and $H\ge1$ we have
$$
 \begin{split}
 \|1_{D\ge H} F\|_\infty &\le C h^{-C_k}H^{-k},\\
 \|1_{D\ge H} F\|_2 &\le C h^{-C_k}H^{-k}(1+\|A\|_{L^2(Q_v)}).
 \end{split}
\tag{5}
$$
Here $M$ in (3) is taken large enough in terms of this fixed $k$. To verify (5), for a cutoff $\phi$ equal to $\psi$ or a derivative of it, take the Fourier transform of $\mathcal P_\ell(\phi A)$. Besides the localized source, the commutator consists of terms
$C_\alpha(\partial^\alpha P)\widehat{(\partial^\alpha\phi)A}$, $1\le|\alpha|\le\max(a,b)$, by the product rule with outer derivatives. Divide by $P$ on the indicated region. By (4) each commutator coefficient gains $O(H^{-1})$. Iterate $k$ times for the terms still containing $A$, which only increases the finite number of cutoff derivatives. At the end use the $L^1$ bound on $A$ for the Fourier supremum or Plancherel for the $L^2$ bound. The localized source terms at all stages satisfy the same or better bounds by integration by parts or Plancherel with derivatives, since $D\ge H$ implies Euclidean frequency $\gtrsim H$. Constants cost only fixed powers of $h^{-1}$.

The key geometric observation is that if $z_1+z_2+z_3=0$ in frequency space, then
$$
 \max_i D(z_i)\ \ge\ c\min_i R(z_i).
\tag{6}
$$
Indeed put $T_0=\min_i R(z_i)$ and suppose all defects are less than $\varepsilon T_0$, with $T_0>0$. Then all $|\eta_i|^\theta\gtrsim T_0$. The largest of the three $|\eta_i|$ is the sum of the other two, say $s\ge t>0$. By concavity,
$$
 s^\theta+t^\theta-(s+t)^\theta
 \ \ge\ (2-2^\theta)t^\theta .
$$
This follows by monotonicity of the left side in $s\ge t$. Thus **every** signed sum of the three lengths $|\eta_i|^\theta$ has magnitude at least $c T_0$, without any lower bound on $t/s$. Approximating each $\xi_i$ by $\pm\tau|\eta_i|^\theta$ contradicts $\sum \xi_i=0$ for small enough $\varepsilon$. This proves (6).

Consequently
$$
 \left|\int(\psi A)^3\right|
 \le C h^{-C'}(1+\|A\|_{L^2(Q_v)}^2).
\tag{7}
$$
Indeed integrate the product of the three $F$'s over $z_1+z_2+z_3=0$. If $\min_i R(z_i)$ is bounded, put the smallest frequency in $L^1$ on a set of bounded volume using $\|F\|_\infty\le1$, and the other two in $L^2$ by Cauchy–Schwarz. Otherwise split by the **smallest** radius in $[T,2T)$, $T$ dyadic. Its frequency region has volume at most $C T^{1+1/\theta}$. By (6), one of the three terms has $D\ge cT$. If it is the smallest, use the supremum estimate of (5) there and unrestricted $L^2$ on the other two. If not, use the unrestricted supremum at the smallest and the $L^2$ estimate of (5) on the defective factor paired with the remaining $L^2$ norm. This gains $T^{-k}$ in either case, and the sum converges for $k>1+1/\theta$. In particular no count of the possible sizes of the two largest frequencies occurs.

Since $A\ge-1$, (7) bounds $\int|\psi A|^3$ up to an additive constant. Interpolation with $\|\psi A\|_1\le1$ gives, writing $Y(u)=1+\|A\|_{L^2(Q_u)}$,
$$
 Y(u)\le C h^{-C''}Y(v)^{1/2}.
$$
Iterate with $u_j=6-2^{1-j}$, $j\ge0$, using $v=u_{j+1}$. The logarithms of the constants are summable with weights $2^{-j}$ and $Y(6)<\infty$ for each smooth input. Thus $Y(4)\le C$. Plancherel now proves (3).

### 1.2. Equal orders: the wave case

Here $a=b$ and the two characteristic lines are $\eta=\pm t\xi$ with $1/2\le t\le2$. Put $U=\chi A$ and write $X,Y,Z$ for the three transforms of $U$ with symbols $\xi^2/(\xi^2+\eta^2)$, $\eta^2/(\xi^2+\eta^2)$ and $\xi\eta/(\xi^2+\eta^2)$. In particular $X+Y=U$. The multiplier for $Y-t^2 X$ vanishes on the characteristic lines and its quotient by $P$ is smooth off zero, uniformly on the unit circle because the line roots are simple and separated. The localized-source argument after (3) gives
$$
 \|Y-t^2 X\|_{C^2(Q_2)}\le C .
$$
For clarity, the bounded-frequency part admits any two derivatives by $\|U\|_1\le1$. For the high-frequency source term take $M$ large enough to integrate the differentiated transform absolutely. The commutator inputs are supported outside $Q_3$ and have $L^1$ norm bounded before their outer derivatives; the high-frequency kernels after these derivatives are smooth with bounded derivatives of each fixed order at distances $\ge1$, by summing the rescaled annuli with integrations by parts. This gives the stated interior bound.

Thus $\|X\|_{L^1(Q_2)}\le C$. Moreover
$$
 Z_x=X_y,\qquad Z_y=t^2 X_x+\partial_x(Y-t^2X).
$$
These equations bound $Z$ in $L^1(Q_1)$ as follows. Around any center in $Q_1$ take translated coordinates. On $Q_{1/4}$, integrating along the characteristics gives
$Z+tX=p_+(x+ty)+O(1)$ and $Z-tX=p_-(x-ty)+O(1)$,
where $p_\pm$ are the respective traces on $y=0$. The integrations remain within $Q_2$ in the original coordinates. On a fixed small product $|x+ty|,|x-ty|<1/16$, the difference $p_+(x+ty)-p_-(x-ty)$ has bounded integral. These are independent coordinates with Jacobian $2t$ bounded above and below. Integrating out one coordinate gives a common constant up to which both traces have bounded $L^1$ norm there. Hence the oscillation of $Z$ modulo a constant is bounded in $L^1$ on a smaller fixed square. The constant itself is bounded by testing $Z$ against a translated smooth bump of integral one in that square: the adjoint multiplier on the bump is bounded by the Fourier $L^1$ norm of the bump, and $\|U\|_1\le1$. A fixed finite cover suffices.

Finally subtract from $m$ a linear combination of $1$ and $\xi\eta/(\xi^2+\eta^2)$ matching its values on both lines, possible by evenness and the uniformly separated values of the second symbol. The residual divided by $P$ is uniformly smooth on the unit circle, so the first reduction applies. This proves the local lemma.

## 2. Passing from one cone to a block of scales

Normalize $A=D_x^a f$, $B=D_y^b f$ by $\|A\|_1+\|B\|_1=1$, and write $\beta=q/b$. Choose $\varphi\in C_c^\infty(1/2,2)$ with $\sum_{r\in2^\mathbb Z}\varphi(t/r)=1$ on $t>0$. For dyadic $0<r\le1$ put
$$
 m(\xi,\eta)=\frac{(i\eta)^q}{(i\xi)^{a-p}}\,
     \varphi(|\eta|^b/|\xi|^a),\qquad
 m_r(\xi,\eta)=m(\xi,\eta/r^{1/b}),
$$
zero on both axes. These are smooth off zero and homogeneous for $D_t^{\rm dil}$; when $a=b$ they are even. Let $T_r$ be the periodic multiplier with symbol $m_r$. The corresponding cone of $D_x^pD_y^q f$ is $r^\beta T_r A$. Larger $r$ are handled by exchanging coordinates and using $\varphi(1/t)$. It is enough to prove
$$
 \sum_{r\le1} r^\beta \|T_r A\|_1\le C\log N/\log\log N .
\tag{8}
$$

For a fixed $r$ put $S_t(x,y)=(t^b x,t^a y/r^{1/b})$ and let $P_t$ be convolution with the periodized pushforward by $S_t$ of a fixed nonnegative smooth probability density $\omega$ supported in $Q_1$. For a dyadic $\delta=2^{-k}\le1/2$ let $\omega_\delta$ be the pushforward by $D_\delta^{\rm dil}$. We first give a localization bound. In physical coordinates rescaled about $z$ by $S_t$, put $A^*(X)=A(z+S_t X)$ (periodically extended before rescaling), $A_\delta=\omega_\delta*A^*$. Then
$$
 \int_{Q_1} |((P_{t\delta}-P_t)T_r A)(z+S_t X)|\,dX
 \le \|T(\chi A_\delta)\|_{L^1(Q_1)}
       + C\int_{\mathbb R^2}(1+d(Y))^{-Q-1}|A^*(Y)|\,dY .
\tag{9}
$$
In fact the rescaled operator is convolution of $A^*$ with the Euclidean kernel $T(\omega_\delta-\omega)$. This kernel is integrable: its symbol is rapidly decaying at infinity for fixed $\delta$, and on $d\asymp s\le1$ it is $O(s)$ with any fixed number of derivatives in rescaled frequency coordinates. Thus the low annuli are summable in kernel $L^1$, and the identity follows by testing the individual exponential modes. Subtract $T(\chi A_\delta)$ and add $T(\chi(\omega*A^*))$, whose $L^1(Q_1)$ cost is bounded by $C\int_{Q_6}|A^*|$ by Plancherel. The remaining kernel at input $Y$ and output $X$ is
$$
 \int K(X-V)(1-\chi(V))
      [\omega_\delta(V-Y)-\omega(V-Y)]\,dV ,
$$
where $K$ is the inverse transform of $m$ off zero. This subtraction can be done at each $Y$ before integrating in $Y$, since the subtracted localized convolutions use only a bounded input region and the original difference kernel is integrable. The distribution $K$ is smooth off zero with $|\partial^\alpha K(Z)|\le C_\alpha d(Z)^{-Q-b\alpha_1-a\alpha_2}$ there: split $m$ on homogeneous annuli, estimate the inverse at $d=1$ by rescaled integrations by parts, and dilate. Here $V$ is separated from $X$ whenever $1-\chi(V)\ne0$. For bounded $Y$ this bounds the integral uniformly; for large $Y$ subtract $K(X-Y)$ by the difference of the equal masses. The derivative estimate gains at least one power at infinity. This proves (9).

Write
$$
 F(X)=\left(A^*(X),\, B(z+S_t X)/r\right).
$$
It satisfies $D_y^b F_1=D_x^a F_2$ since both derivatives produce the scale $t^{ab}/r$. The same holds after convolution with $\omega_\delta$. Set $Q_*=Q_{16}$ and define
$$
 M_*=\int_{Q_*}|F|,\qquad M_A=\int_{Q_*}|A^*|,\qquad
 D_*=\sum_{Q'}\left|\int_{Q'}F\right|-\left|\int_{Q_*}F\right|,
$$
where the children $Q'$ tile $Q_*$ by translates of $D_{\delta^H}^{\rm dil}Q_*$ for a large fixed integer $H$. Let $v$ be a unit vector in the direction of $\int_{Q_*}F$, arbitrary if zero, and let $\ell\perp v$ be unit. The identity $\|w-|w|v\|^2=2|w|(|w|-v\cdot w)$, with $v|w|$ denoting a vector, gives
$$
 \sum_{Q'}\left|\int_{Q'}F-v\left|\int_{Q'}F\right|\right|
 \le \sqrt{2M_*D_*}.
$$
In the convolution at $X\in Q_8$ replace the kernel on each child by its value at the center. For derivatives through order $M$ in the local lemma, all kernel suprema and first derivatives in the input are bounded by $C\delta^{-C_0}$ for some fixed $C_0$, and the child diameters are $O(\delta^H)$. With $H>C_0+1$ the result differs in $C^M(Q_8)$ by at most
$$
 C(\delta M_*+\delta^{-C_0}\sqrt{M_*D_*})
$$
from $v$ times a **nonnegative** scalar function, namely the sum of kernel values weighted by the lengths of the child integrals. Take $E=\ell\cdot(\omega_\delta*F)$ in (2) and use (3) with $A_\delta$, whose $L^1(Q_8)$ norm is bounded by $M_A$. Both the error norm and the one-sided defect are controlled by the preceding estimate.

For clarity, let
$$
 V(t)=\int_{\mathbb T^2}\left|\fint_{Q_*}(A,B/r)(z+S_t X)\,dX\right|\,dz .
$$
Averaging in $z$ gives $\int D_*\,dz=|Q_*|(V(t\delta^H)-V(t))$, since each child center is just a translate of $z$ after rescaling. This is valid even for rectangles wrapping around the torus. Also $\int M_*\,dz\le|Q_*|/r$, $\int M_A\,dz\le|Q_*|$, and the tail in (9) averages to a constant at most. Cauchy–Schwarz therefore yields
$$
 \|(P_{t\delta}-P_t)T_r A\|_1
 \le C\left[1+\delta/r+
   \delta^{-C_0}r^{-1/2}\sqrt{V(t\delta^H)-V(t)}\right].
\tag{10}
$$

## 3. Upper bound

Put $L=\log(2N)$. It suffices to consider $r\ge N^{-a}/2$, as smaller cones miss the spectrum. The coarse term $P_1T_r A$ has bounded norm by summing its Fourier coefficients using the rapid decay of $\widehat\omega$. At the fine end $\|T_r A-P_{t_J}T_r A\|_1\le C$ if $t_J=\delta^J\le(2N)^{-C_1}$ for a fixed sufficiently large $C_1$: there are $O(N^2)$ coefficients each bounded by a constant before applying $I-P_{t_J}$, and the dilated frequencies have size at most $C t_J(2N)^{1+a/b}$. Take the least such $J$.

The crude estimate $\|T_r A\|_1\le C L$ follows by using $\delta=1/2$ and the integrable difference kernel of (9) directly, of fixed norm at this value. Now choose
$k=\lfloor\gamma\log_2 L\rfloor$
for sufficiently small fixed $\gamma>0$, and $N$ sufficiently large. Thus $J\asymp L/\log L$. For $r\ge\delta$, sum (10) at $t=\delta^j$, $0\le j<J$. The nonnegative differences of $V$ sum to at most $H/r$ by telescoping. This gives
$$
 \|T_r A\|_1\le C(1+J+\delta^{-C_0-1}\sqrt J)\le C'J
$$
if $\gamma(C_0+1)<1/2$. For smaller $r$ the sum of the crude estimates weighted by $r^\beta$ costs $O(L\delta^\beta)=O(J)$. The geometric sum for $r\ge\delta$ proves (8).

## 4. Lower bound

Interchange coordinates so that $q$ is odd. Take $n$ stages, an integer $R=\lceil n^4\rceil$ and signs $\sigma_j\in\{-1,1\}$ to be chosen. Put
$$
 w_j=R^{bj}x+\sigma_j R^{aj}y,\qquad
 H_0=1,\quad H_j=\prod_{i=1}^j(1+\cos 2\pi w_i).
$$
Frequency separation in each coordinate ensures $\int H_j=1$ and that $H_n-1$ has spectrum off both axes. Prescribe $A=H_n-1$ and divide by $(i\xi)^a$ off the axes to obtain $f$. As $H_n-1=\sum_j(\cos 2\pi w_j)H_{j-1}$, the carrier values yield, for every $(u,v)$ in the denominator,
$$
 D_x^uD_y^v f=i^{u+v-a}(H_n-1)+O_{L^1}(n/R).
\tag{11}
$$
For the numerator they give
$$
 D_x^p D_y^q f=\sum_{j=1}^n \sigma_j g(w_j)H_{j-1}+O_{L^1}(n/R),
\tag{12}
$$
where $g=\pm\cos(2\pi\,\cdot)$ or $\pm\sin(2\pi\,\cdot)$, according to the phase $i^{p+q-a}$.

Here are the error details. After demodulating each of the two exponentials of $\cos 2\pi w_j$, the remaining frequencies $(\xi,\eta)$ of $H_{j-1}$ satisfy $|s|=|\xi|/R^{bj}\le C R^{-b}$ and $|t|=|\eta|/R^{aj}\le C R^{-a}$. The multiplier for $(u,v)$ relative to $A$ is
$$
 (i(l+s))^{u-a}(i(l\sigma_j+t))^v,\qquad l=\pm1 ,
$$
by weighted homogeneity. At zero its value is the same at both signs $l$ and independent of $\sigma_j$ for denominator orders, giving (11). The numerator value carries the factor $\sigma_j$ and the two conjugate phases giving (12). The error after subtracting the value at zero is $O(R^{-1})$ in each fixed smooth norm in variables $(R^b s,R^a t)$ on a fixed box containing the spectrum. Cut off smoothly on a slightly larger box. Integration by parts gives Euclidean kernel $L^1$ norm $O(R^{-1})$, preserved by dilation and not increased by periodization. Since $\|H_{j-1}\|_1=1$ the total errors follow.

To choose signs it is enough to treat independent uniform angles $w_j$ on the circle. Indeed for any **fixed** signs and fixed $y$, truncate the fractional part of $R^{bj}x$ to its first base-$R$ digit and add an independent uniform remainder in $[0,1/R)$ for each $j$. For uniform $x$ these replacements are independent uniform, and adding the indicated shifts in $y$ keeps that law. Each angle changes by at most $1/R$ in circle distance. Thus each cosine factor and $g$ change by at most $C/R$. The expected change in each product term is bounded by $C n(1+C/R)^n/R$, by telescoping and bounding each original nonnegative factor by its independent replacement plus $C/R$. The total error in the expected absolute value is $O(n^2/R)$ uniformly.

For independent uniform angles $\theta_j$, average also over independent fair signs. By the elementary Khintchine inequality the expectation of the absolute sum in (12) is bounded below by an absolute constant times
$$
 \mathbb E\max_{j\le n} Z_j,\qquad
 Z_j=|g(\theta_j)|\prod_{i<j}(1+\cos 2\pi\theta_i).
$$
We have $\mathbb E Z_j=\int |g|>0$ and for $i<j$,
$\mathbb E\sqrt{Z_i Z_j}\le\lambda^{j-i}$ with $\lambda=\int\sqrt{1+\cos 2\pi t}\,dt<1$, using $|g|\le1$. On a subset of indices at fixed spacing $K$ the maximum is at least their sum minus the sum of the pairwise geometric means (pair each other entry with a largest one). Choose $K$ so large that $\lambda^K/(1-\lambda^K)<\frac12\int |g|$. This gives $\mathbb E\max Z_j\ge c n$ for large $n$. Therefore one fixed sign choice gives numerator at least $c'n$ and bounded denominator by (11)–(12). The degree is at most $2R^{\max(a,b)n}$, so $n=\lfloor c''\log N/\log\log N\rfloor$ with small $c''>0$ suffices for all large $N$. This proves (1). $\square$
