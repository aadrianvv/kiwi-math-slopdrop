# A variational test for the ultra-fat-tailed exponent

The fair-sign exponent from [the ultra-fat-tailed proof](../../p5f-ultra-fat-tails.md) obeys
$$
                 0.7155\le\beta\le0.7160.                         \tag{1}
$$
This supplement uses [a checked interval calculation](profile_check.py). The wider bounds in the main proof do not depend on this calculation.

## 1. Weighted leaves and comparison

In the rate-one Yule process of the main proof, give leaves at the observation time iid nonnegative weights of distribution function $F$ with positive finite mean and exponentially bounded upper tail, independently of everything else. The score is the largest weight sum in an increasing subsequence. At size $n$ its mean is comparable to $a_n$ uniformly in $n$. An unweighted optimal chain gives the lower bound. For the upper bound integrate in the weight threshold $z\ge0$, noting as in §2 there that the subset of weights exceeding $z$ is uniform given its size $K_z$. By $a_k\asymp k^\beta$ and Jensen the mean score is at most
$$
 C\int_0^\infty \mathbf E K_z^\beta\,dz
 \le C n^\beta \int_0^\infty (1-F(z))^\beta\,dz.
$$
Consequently the weighted score at Yule time $t$ still has mean comparable to $e^{\beta t}$.

Write $F_t$ for its distribution function. For a distribution function $A$ put $\mathcal T(A)=((A*A)+A^2)/2$, where convolution means the distribution function of the sum of two independent copies. The square is pointwise. Conditioning on the time of the first split gives
$$
 F_t=e^{-t}F+\int_0^t e^{s-t}\mathcal T(F_s)\,ds.
$$
Suppose $F(0)=0$ and $F$ has a positive continuous density $f$ for $x>0$. Put
$$
 R(x)=\frac{F(x)-\mathcal T(F)(x)}{x f(x)}.
$$
Then
$$
                      \inf_{x>0}R(x)\le\beta\le\sup_{x>0}R(x).       \tag{2}
$$
Indeed $A_t(x)=F(e^{-bt}x)$ satisfies $\partial_t A_t\ge\mathcal T(A_t)-A_t$ for $b\le\inf R$, since $\mathcal T$ commutes with scaling. Integrating gives $A_t\ge F_t$ by comparison. To verify comparison, for any two distribution functions $B,C$ with $B\le C+\delta$, we have $\mathcal T(B)\le\mathcal T(C)+2\delta$. For convolution replace one factor at a time in the integral of a distribution function against the other law. Take $\delta(t)=\sup_x(F_t(x)-A_t(x))_+$ and apply Grönwall. Thus the mean at time $t$ is at least $e^{bt}$ times the initial mean. For $b\ge\sup R$ reverse the inequalities.

## 2. A profile

Take $a=1.397201$, $u=1-e^{-x}$, $F(x)=u^a P(u)$, with coefficients in ascending order
$$
 (p_0,\ldots,p_6)=(p_0,\ 0.441359,\ -0.495078,\ 0.779391,\
      -1.014503,\ 0.689480,\ -0.190702),\quad P(1)=1.
$$
All decimals are exact. Put
$$
 H=aP+uP',\quad S=(a-1)H+uH',\quad T=(2-a)S-u S'+u((a-1)S+u S').
$$
The certificate checks in rational arithmetic that all Bernstein coefficients in the respective degrees of $H,S,T$ lie in $(1,2),(0,2),(0,2)$ respectively. This verifies the same pointwise inequalities on $[0,1]$. Define
$$
 h(x)=e^x f(x)=u^{a-1}H(u),\qquad
 G(x)=e^x(1-F(x))=\int_0^\infty e^{-y}h(x+y)\,dy.
$$
In particular $F$ is a distribution function with exponential tail. The limits of $h,G$ at infinity are $M=H(1)=1.431753$. Direct differentiation gives
$$
 h'=e^{-x}u^{a-2}S(u),\qquad -h''=e^{-x}u^{a-3}T(u).
$$
Hence $h$ and $G$ are nonnegative increasing concave functions with
$$
 0\le x h'\le h,\qquad 0\le -x^2h''\le2h,
$$
and similarly for $G$ by integration. The second derivative estimate uses $x^2 e^{-x}\le u^2$. The tails satisfy $0\le M-h(x),M-G(x)\le6e^{-x}$, by $h'\le4 e^{-x}$ for $x\ge1$ and the trivial bound below one.

In terms of these functions (2) uses
$$
 R(x)=\frac{F(x)G(x)+x I(x)}{2x h(x)},\qquad
 I(x)=\int_0^1 h(xt)G(x(1-t))\,dt.                                 \tag{3}
$$
To check the formula, write the survival function of a sum as the single survival plus the convolution of the density and survival. The integrand in $I$ is concave as a function of $t$, since its factors are nonnegative concave and their derivatives have opposite signs. Thus the trapezoidal and midpoint rules give lower and upper bounds on every subinterval.

## 3. Covering the whole half-line

For $0<x\le10^{-5}$ note that $F*F\le F^2$, so $R$ lies between $(1-F)F/(xf)$ and $F/(xf)$. Also
$$
 \frac{F}{xf}=\frac{e^x-1}{x}\frac{P(u)}{H(u)},\quad
 P(u)=\int_0^1 t^{a-1}H(tu)\,dt.
$$
The Bernstein bounds imply $|H'|\le6$ by the consecutive-difference formula, and $H\ge1$. Thus $P(u)/H(u)$ is within $6u/a$ of $1/a$. Using $F\le 2x$ gives (1)'s interval for $R$. For $x\ge10^5$ we have $0\le M^2-I(x)\le24/x$ by the tail bounds in §2. Hence
$$
 \frac{M^2-24/x}{2M}\le R(x)\le\frac{M^2+M/x}{2(M-6e^{-x})},
$$
also within the required interval.

For the intervening range, the following uniform curvature bound suffices:
$$
                        x^2|R''(x)|\le59.                          \tag{4}
$$
Write $D=xh$ and $N=FG+xI$. We have $x|D'|\le2D$, $x^2|D''|\le4D$, and $F,x|F'|,x^2|F''|\le D$ by $f=e^{-x}h$, monotonicity of $h$ and $(1+x)e^{-x}\le1$. Also $I\le2h$, $x|I'|\le2I$, $x^2|I''|\le6I$ by the product rule and §2. These bounds on derivatives of the integrand justify differentiation under the integral locally for $x>0$. Thus $N\le4D$, $x|N'|\le10D$, $x^2|N''|\le30D$. Differentiating $2RD=N$ gives $R\le2$, $x|R'|\le9$ and (4).

The [certificate](profile_check.py) checks $0.71555<R(x)<0.715968$ at the 11526 points $10^{-5}(501/500)^j$, starting at $j=0$ and ending at the first point larger than $10^5$. It uses (3) and the trapezoidal and midpoint bounds on the partition $t_i=i^2/(2\cdot48^2)$ for $0\le i\le48$ and its reflection around $1/2$. Evaluations use Arb real balls at 180 bits, with the explicit tail bounds for arguments $\ge40$. All numerical inequalities must separate the corresponding intervals. The linear interpolation error on any interval $[x,1.002x]$ is at most $(59/8)(0.002)^2=0.0000295$ by (4). This proves (1).

Run the check with Python 3 and python-flint 0.9.0. It reports `verified grid points 11526` on success.
