# The unrestricted holomorphic Goldberg constant

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r400.md). This is not peer review or formal verification.

Research draft. This note extends [the one-zero, two-1-point argument](FIXED-COUNTS.md) to the other possible monodromies. It uses a short [exact integer certificate](checks/general.py), described in §§5–6.

## 1. Statement and reduction to two words

Write BE for [Bergweiler and Eremenko, *Goldberg's constants*](https://www.math.purdue.edu/~eremenko/dvi/goldbergconst.pdf). In their notation $F_2$ consists of the holomorphic functions in the unit disk with finite, positive and unequal numbers $N_0,N_1$ of zeros and 1-points, counted with multiplicities. Write $\rho(f)$ for the largest modulus of one of these marked points. The problem of minimizing this quantity goes back to Gorin and Goldberg (see BE p. 1). Here the conjecture is the one immediately before [BE Theorem 1.5](https://www.math.purdue.edu/~eremenko/dvi/goldbergconst.pdf#page=6).

**Theorem.** With $h$ the known two-puncture covering of BE pp. 5–6, extended at its double zero $-\mu$ and simple 1-point $\mu$,
$$
 A_2=\inf_{f\in F_2}\rho(f)=\mu\qquad(\simeq 0.0252896).
$$
The extremizers are exactly $h(e^{i\theta}z)$ and $1-h(e^{i\theta}z)$. Thus also $A_4=\mu$ by Goldberg's identity (BE (1.1)). This is not a determination of the separate constants for all prescribed pairs of counts.

We use $\mu<1/39$ from [the companion, §6](FIXED-COUNTS.md), not the accuracy of a floating-point value. In fact we prove that except for the pair $\{1,2\}$ there is no $f\in F_2$ with $\rho(f)\le1/39$. The companion gives the desired inequality and equality cases for $\{1,2\}$, in either order. If $\rho(f)=\mu$, zero must already be a minimizing center, since a better center would contradict the sharp pseudoradius bound.

Recall the reduction of BE §§2–5. Use the modular function $\lambda:\mathbb H\to\mathbb C\setminus\{0,1\}$ with deck group $\Gamma(2)$ in $\mathrm{PSL}_2(\mathbb R)$, with positive generators
$$
 A=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad
 B=\begin{pmatrix}1&0\\-2&1\end{pmatrix}.
$$
A positive circle surrounding the marked points has image with cyclic word $W$, whose exponent sums are $N_0,N_1$. This element is hyperbolic since the loop is nonperipheral (both indices are nonzero and unequal). Schwarz–Pick on the surrounding annulus, or BE (2.4) and the proof of Theorem 1.1, gives for the **actual word**
$$
 \rho(f)\ge \exp\big(-\pi^2/\operatorname{arcosh}(|\operatorname{tr}W|/2)\big).
$$
If $\rho(f)\le1/39$, then $|\operatorname{tr}W|<18$ since $\pi^2/\operatorname{arcosh}9<3.5<\log39$. Thus $|\operatorname{tr}W|\le14$ by the congruence modulo four. By BE Theorem 3.1 the cyclically reduced length is at most seven. After possibly interchanging the two values by $1-f$, the list is precisely
$$
 \begin{array}{c|rrrrr}
 W & A^2B&A^3B&A^4B&A^2BAB&A^2BABAB\\ \hline
 |\operatorname{tr}W| & 6&10&14&10&14 .
 \end{array}
$$
This is BE Corollary 5.1; for clarity the certificate replays the enumeration (all lengths 1 through 7, all four letters, rejecting inverse neighbors including wraparound, retaining positive unequal sums with the first larger, and keeping the lexicographically first cyclic rotation). There is no restriction to primitive words.

For the two words of trace magnitude 14 the counts are $(4,1)$ and $(4,3)$. For these pairs BE (1.5) gives $A_0=\exp(-\pi^2/\operatorname{arcosh}7)\in(0.023,0.024)$, also clear from the same minimum-trace list and BE §3. The number $q$ of distinct marked points is at most seven, so BE Theorem 1.3 gives
$$
 \rho(f)\ge A_0(1+\sqrt{1-16A_0^{2q}})^{2/q}
 >0.023\cdot 1.99^{2/7}>1/39 .
$$
The trace-six case belongs to the companion. Interchanging the two values in the second trace-ten case only, it remains to exclude
$$
 \begin{array}{c|cc}
 t & W & (N_0,N_1)\\\hline
 1 & A^3B & (3,1)\\
 2 & B^2ABA & (2,3).
 \end{array}                                                    \tag{1}
$$

## 2. A strip lift

Rescale $f$ to a holomorphic function on $|z|<39$ with the marked points $z_i$ in $|z|\le1$. Put
$$
 F=(f-1)/f,\quad M=F'/F=f'/[f(f-1)],\qquad
 z=\sqrt{39}\,e^w,\quad |\Re w|<a=\tfrac12\log39 .
$$
The poles of $M$ are simple at the distinct $z_i$, of residues $\sigma_i$ equal to the positive multiplicity at a 1-point and the negative multiplicity at a zero. Write
$$
 l=\operatorname{arcosh}5,\quad k=l/\pi,\quad b=\pi/(2k),\qquad
 s=\begin{cases}1&t=1,\\-1&t=2.\end{cases}
$$
For $|\Re v|<b$ put
$$
 u=e^{-iskv},\qquad \tau_s(v)=3+\sqrt6\,\frac{u+i}{u-i},
 \qquad g_s=\lambda\circ\tau_s,\qquad
 G_1=g_+,\quad G_2=(g_--1)/g_- .
$$
Each $\tau_s$ maps its strip biholomorphically onto $\mathbb H$. Translation by $2\pi i$ multiplies $u$ by $e^{2sl}$ and acts on $\tau_s$ by $(A^3B)^s$. Indeed $A^3B$ has fixed points $3\pm\sqrt6$ with multiplier $e^{-2l}$ at the larger one. For the second case let $S(\tau)=-1/\tau$, $T(\tau)=\tau+1$ and $U=TS$. Then
$$
 \lambda(S\tau)=1-\lambda(\tau),\qquad
 \lambda(U\tau)=(\lambda(\tau)-1)/\lambda(\tau).
$$
Conjugation by $S$ interchanges $A,B$; conjugation by $U$ takes them to $(AB)^{-1},A$, respectively. Thus $U(A^3B)^{-1}U^{-1}=A^{-1}(AB)^3=BABAB$, a cyclic permutation of the second word in (1). The simply connected strip in $w$ admits a lift through $\lambda$, and we can conjugate the lift by a deck transformation to match that representative exactly. Consequently
$$
 f(\sqrt{39}\,e^w)=G_t(\phi(w)),\qquad
 |\Re\phi|<b,\qquad \phi(w+2\pi i)=\phi(w)+2\pi i .                 \tag{2}
$$

For later use define $\mathcal A_t(v)=G_t'(v)/[G_t(v)(G_t(v)-1)]$, holomorphic, nonvanishing and $2\pi i$-periodic. In particular
$$
 zM(z)=\mathcal A_t(\phi(w))\phi'(w).                               \tag{3}
$$
In terms of theta constants at $\tau_s$ (nome $\mathfrak q=e^{i\pi\tau_s}$),
$$
 \mathcal A_1=-i\pi\tau_+'\theta_3^4,\qquad
 \mathcal A_2= i\pi\tau_-'\theta_2^4.                               \tag{4}
$$
Indeed $\lambda=\theta_2^4/\theta_3^4$ and $\lambda'=i\pi\theta_3^4\lambda(1-\lambda)$. For the latter identity the quotient of the two sides is invariant under $S,T$ by the theta transformations: $\theta_3^4$ transforms respectively to $-\tau^2\theta_3^4$ and $(1-\lambda)\theta_3^4$, and $\lambda(T\tau)=\lambda/(\lambda-1)$. The quotient is holomorphic and tends to 1 at the cusp by the series, hence is constant on the compactified modular quotient. See [DLMF §23.15](https://dlmf.nist.gov/23.15), [§20.7](https://dlmf.nist.gov/20.7) and [§20.5](https://dlmf.nist.gov/20.5).

## 3. The two estimates needed from the strip

Use the variables $Z=e^w$ and $r=39^{-1/2}<r_*:=0.161$. Write
$$
 \phi(w)=w+c+i\eta+p(w),\qquad p(w)=\sum_{n\ne0}p_n Z^n,
 \qquad c,\eta\text{ real}.
$$
Averaging real parts gives $|c|\le b-a<0.323=:d$. For $n\ge1$,
$$
 |p_{\pm n}|\le P_{\pm n}=
 \frac{2r_*^n}{1-r_*^{4n}}
 \left(d\mp c+(d\pm c)r_*^{2n}\right).                           \tag{5}
$$
Indeed for $0<x<a$ the nonnegative functions $b\mp\Re\phi(\pm x+i\theta)$ have means $b-x\mp c$. Thus
$|p_n e^{\pm nx}+\bar p_{-n} e^{\mp nx}|\le 2(b-x\mp c)$.
Solve the two linear relations for $p_n,\bar p_{-n}$, take $x\uparrow a$ and majorize by $d,r_*$. This argument requires no boundary extension.

We record the quantitative assertions verified in §§5–6:

* A holomorphic logarithm on the $v$-strip has the expansion
$$
 \log\mathcal A_t(v)=\text{constant}-t v+\sum_{j\ne0} h_j e^{jv}.   \tag{6}
$$
* On $\Re w=0$, $\sum |n p_n|<0.32$, so the right side of (3) has winding $-t$. Write $\gamma_n$, $n\ge1$, for the positive Fourier coefficients of the periodic logarithm of $Z^t zM(z)$ on that line. Then
$$
 r|\gamma_1|<
 \begin{cases}0.21&t=1,\\0.54&t=2,\end{cases}
 \qquad
 \sum_{n\ge2} r^n|\gamma_n|<0.025 .                               \tag{7}
$$

## 4. From winding and approximation to a contradiction

Put $P_0(z)=\prod_i(z-z_i)$ over the $q$ distinct positions. Let $X$ be the monic polynomial whose roots are all the zeros of $M$ in $|z|<\sqrt{39}$, with multiplicities. By (3), (5) and the estimates above there is no zero on that circle. The argument principle applied to $zM$ gives
$$
 1+\deg X-q=-t.
$$
If this forces a negative degree we are done. Otherwise
$$
 M=e^L X/P_0
$$
with $L$ holomorphic on a neighborhood of $|z|\le\sqrt{39}$. The logarithm of $z^{t+1} X/P_0$ on the central circle has only negative frequencies by factoring each term as $1-\zeta/z$. Therefore the Taylor coefficients of $L$ of positive order are $L_n=r^n\gamma_n$. On the other hand the residues of $X/P_0$ at $z_i$ are $\sigma_i e^{-L(z_i)}$. Its order at infinity gives
$$
 \sum_i \sigma_i e^{-L(z_i)} T_0(z_i)=0
 \qquad(\deg T_0<t).                                             \tag{8}
$$
This is the gain from knowing the winding: it supplies just enough moments to remove the large first harmonic in the second case.

In the first case take $T_0=e^{L(0)}$. Then $|T_0 e^{-L}-1|<e^{0.235}-1<1/2$ on $|z|\le1$, whereas $|\sum\sigma_i|/\sum|\sigma_i|=1/2$, contradicting (8).

In the second case rotate $z$ to $\zeta$ so $L_1 z=x\zeta$, $x=|L_1|\le0.54$. Set
$$
 y=\frac{x(1+x^2/6)}{1+x^2/2},\qquad T_0=e^{L(0)}(1+y\zeta).
$$
In $(1+y\zeta)e^{-x\zeta}-1$ the first three coefficients are $-(x-y),\,x^2/2-xy,\,x-y$. On the unit circle, on dividing by $\zeta^2$, the contribution of the first and third is imaginary and that of the middle term is real. Their combined modulus is at most
$$
 \sqrt{4(x-y)^2+(xy-x^2/2)^2}<0.153
$$
by substitution at $0.54$ (both $x-y$ and $xy-x^2/2$ are nonnegative increasing on this interval). Since $x/2\le y\le x$, the remaining absolute sum is bounded by
$$
 \sum_{m\ge4}\frac{(m-1)x^m}{m!}
 =1+(x-1)e^x-x^2/2-x^3/3 <0.013 .
$$
By the maximum principle and (7),
$$
 |T_0 e^{-L}-1|<1.166\,e^{0.025}-1<1/5\qquad (|z|\le1).
$$
Now $|\sum\sigma_i|/\sum|\sigma_i|=1/5$, again contradicting (8). This proves the theorem subject to the quantitative assertions.

## 5. Verification of (6) and Fourier bounds

Write $D=\mathcal A_t'/\mathcal A_t$ and $D_n$ for its coefficients in $e^{nv}$. Its constant coefficient is the integer winding. On $|\Re v|\le1.8$,
$$
 |D|\le 3000,\qquad |D_n|\le3000\cdot 6^{-|n|}.                   \tag{9}
$$
To see this, by periodicity take $|\Im v|\le\pi$ and write $\psi=-sk\Re v$. Then $\cos\psi>1/4$ and
$$
 Y=\Im\tau_s=\frac{\sqrt6\cos\psi}{\cosh(k\Im v)-\sin\psi}
 \in(0.10,20),\qquad |\tau_s'|=\frac{kY}{\cos\psi}\le3Y,\qquad
 |\tau_s''/\tau_s'|=k|1-2u/(u-i)|<7.
$$
The bounds on $Y$ follow from $\cosh(k\pi)=5$ and $(1-\sin\psi)^{-1}=(1+\sin\psi)/\cos^2\psi$. With $R=e^{-\pi Y}<0.74$ the Jacobi products give for either theta constant
$$
 |\partial_\tau\log\theta|\le
 \pi\left(\tfrac14+3\sum_{m\ge1}\frac{mR^m}{1-R^m}\right)
 \le\pi\left(\tfrac14+\frac{3R}{(1-R)^3}\right).
$$
Using $YR\le0.32$ gives the bound for $D=\tau_s''/\tau_s'+4\tau_s'\partial_\tau\log\theta$; shift the Fourier integral to the two sides of the strip and use $e^{1.8}>6$.

The following are the finite bounds, with entries in **millionths**, for $|h_{\pm j}|=|D_{\pm j}|/j$:
$$
 \begin{array}{c|rrrrrrrrrr}
 (t,\pm)\backslash j&1&2&3&4&5&6&7&8&9&10\\\hline
 (1,+)&752000&163000&11000&2500&200&40&10&10&10&10\\
 (1,-)&123000&43000&3000&300&100&30&10&10&10&10\\
 (2,+)&2189000&267000&34000&4000&500&60&10&10&10&10\\
 (2,-)&28000&15000&4000&300&100&30&10&10&10&10
 \end{array}                                                     \tag{10}
$$
The interval replay also gives $|D_0+t|<0.1$. Here is an independent analytic check of the integer $D_0=-t$, separating the winding from the numerical bounds on the nonzero coefficients.

On $v=i\theta$, $-\pi\le\theta\le\pi$, the parameter $u=e^{sk\theta}$ is positive. For $s=+1$ the endpoints of $\tau_s$ are $3/5+i\sqrt6/5$ and $27/5+i\sqrt6/5$, in that order; $s=-1$ reverses them. The argument increment of $\tau_s'$ is $-sL$, with $L=\pi-4\arctan(e^{-l})\in(\pi/2,\pi)$, by the formula for $\tau_s'$ below. Also $|\mathfrak q|<0.23$ along the path.

* For $t=1$, the series gives $|\theta_3-1|\le 2(0.23+0.23^4/(1-0.23))<1/2$, so its argument is in $(-\pi/6,\pi/6)$. The endpoint nomes and theta values are conjugate, since the endpoint real parts sum to 6. At the starting endpoint the imaginary part of $2\mathfrak q$ dominates the tail: $\sin(3\pi/5)>1/2$ and $2|\mathfrak q|^4/(1-|\mathfrak q|)<|\mathfrak q|$. Thus the increment of $\arg\theta_3$ is negative. The increment of $\arg\mathcal A_1$ lies in $(-7\pi/3,0)$ and is a multiple of $2\pi$ by periodicity, hence is $-2\pi$.
* For $t=2$, write $\theta_2=2e^{i\pi\tau_-/4}F(\mathfrak q)$ with $F(q)=1+\sum_{j\ge1}q^{j(j+1)}$. Then $|F-1|<0.06$ and $|4\Delta\arg F|\le 8\arcsin(0.06)<1/2$. Consequently the increment of $\arg\mathcal A_2$ is $L-24\pi/5$ up to an error of magnitude less than $1/2$. Its only possible integer multiple of $2\pi$ is $-4\pi$.

This gives (6) by integration. Here are the full specifications for the interval calculation of the table.

1. At the 24 angles $\theta=2\pi j/24$, $-12\le j\le11$, evaluate $D(i\theta)$ by (4). In detail, with $\alpha=-isk$ use $u=e^{\alpha i\theta}$,
$$
 \tau_s'=-2i\sqrt6\,\alpha u/(u-i)^2,\qquad
 \tau_s''/\tau_s'=\alpha(1-2u/(u-i)).
$$
For $t=1$ write $\theta_3=\sum c_m\mathfrak q^m$ with $c_0=1$ and coefficient two on positive squares, zero otherwise. For $t=2$ write $\theta_2=2\mathfrak q^{1/4}\sum c_m\mathfrak q^m$ with coefficients one on $j(j+1)$ for $j\ge0$, zero otherwise. The logarithmic derivative divided by $i\pi$ is
$$
 \frac{\sum m c_m\mathfrak q^m}{\sum c_m\mathfrak q^m}
 +\begin{cases}0&t=1,\\1/4&t=2.\end{cases}
$$
Since $|\mathfrak q|<0.23$ here, each sum through $m=42$ has error at most $2\sum_{m\ge43}m(0.23)^m<10^{-23}$.
2. The mean of $D(i\theta)e^{-in\theta}$ over the samples equals $\sum_{j\in\mathbb Z}D_{n+24j}$. For $|n|\le10$, (9) bounds the omitted terms $j\ne0$ by $6001/6^{24-|n|}$. The certificate adds this error to an upper bound on the modulus of the discrete coefficient (shifted by $t$ at zero), using the sum of real and imaginary absolute bounds.
3. The routines through **fourier** in [the replay](checks/general.py) implement these steps by rectangular complex intervals, with endpoints rounded outward to multiples of $10^{-36}$. They use Machin's arctangent formula for $\pi$, squaring and hyperbolic cosine to verify the brackets for $\sqrt6,l$, and degree 35 Taylor expansion at argument divided by 64 followed by six squarings for exponentials. Before squaring, the tail radius is at most $3/36!<10^{-36}$ because the divided argument has modulus at most one. The code checks all division signs and argument ranges.

## 6. Composition and verification of (7)

Use coefficientwise nonnegative Laurent majorants on $|Z|=1$. For each integer $j=-323,-313,\ldots,317$, take
$$
 c\in[c_0,c_1]=[j,\min(j+10,323)]/1000 .
$$
In (5) bound $d-c$ by $d-c_0$ and $d+c$ by $d+c_1$; call the resulting majorants $\widehat P_n$, with $\widehat P_0=0$. Put
$$
 P=\sum_n\widehat P_n Z^n,\qquad Q=\sum_n|n|\widehat P_n Z^n.
$$
The sums of coefficients are $<0.27$ and $<0.32$, respectively, checked below. In particular the logarithm of $1+p'$ is given by its convergent series and the composition in (6) is absolutely convergent since $|\Re(\phi(w))|\le d+0.27$ on $\Re w=0$.

By (3) and (6), apart from the constant, the logarithm used in (7) is
$$
 -t p+\log(1+p')+\sum_{j\ne0} h_j Z^j e^{j(c+i\eta)}\exp(jp).
$$
Thus $|\gamma_n|$ is bounded by the coefficient of $Z^n$ in
$$
 C=\sum_n|n-t|\widehat P_n Z^n
  +\sum_{m\ge2}Q^m/m
  +\sum_{j\ne0}H_j Z^j\exp(j c_j^*)\exp(|j|P),                    \tag{11}
$$
where $c_j^*=c_1$ for $j>0$, $c_0$ otherwise; $H_j$ is the bound from (10), or $3000\cdot6^{-|j|}/|j|$ for $|j|>10$. The first sum uses the cancellation between $-t p$ and $p'$.

Here are the remaining operations, implemented by **majorant** and **certify** in the replay.

* Fold nonnegative coefficients modulo $Z^{20}-1$, adding them within each residue. This commutes with products and sums by absolute convergence; every original coefficient is bounded above by its folded one. For $P,Q$ and the first sum in (11) include $|n|\le16$ directly, then add to **every** residue a common tail bound $4\sum_{n\ge17}(n+2)r_*^n$, since $\widehat P_{\pm n}\le 2r_*^n$. Check the folded sums for $P,Q$ are below $0.27,0.32$.
* For powers of $Q$ through 32 use cyclic multiplication and add the residual bound $0.32^{33}/(1-0.32)$ in every residue. For each $1\le|j|\le10$ use the exponential series through degree 32 in $P$, adding $2(0.27|j|)^{33}/33!$ to every residue of that exponential. For $|j|>10$ add to every residue of $C$ the bound $6000\,B^{11}/(11(1-B))$, $B=e^{0.593}/6<1$, by the coefficient sum of the exponential. All nonnegative cyclic operations round upward at scale $10^{36}$ or use exact fractions.
* With $\widehat C_n$ the resulting folded bounds, the two quantities in (7) are at most
$$
 r_*\widehat C_1,\qquad
 \frac{\sum_{n=2}^{21}r_*^n\widehat C_{n\bmod20}}{1-r_*^{20}}.
$$
On taking the maxima over the 65 intervals, the respective upper bounds rounded up to millionths are $(190505,9185)$ for $t=1$ and $(528280,16199)$ for $t=2$. In particular (7) follows.

To reproduce all finite checks, run Python 3 on [checks/general.py](checks/general.py) with assertions enabled. It uses only the standard library. No samples of the unknown map $\phi$ or of the unknown marked positions are taken.

The checker also reproduces the cyclic word list and the four certified bounds in (7). Its output was reproduced independently on Python 3.12.16; see [expected output](checks/general.out).
