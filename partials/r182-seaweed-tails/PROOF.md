# Fixed seaweed index and log-concavity in a linear range

**Companion research draft.** Use the diagrams, cuts, junctions and constant $r$ from the [cyclic avoidance proof](../../results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/PROOF.md). For ordered pairs of compositions of $n$ the index $I$ is the number of path components (including isolated vertices) plus twice the number of cycle components. This is the $\mathfrak{gl}_n$ convention in [Maximus Lu, *Combinatorics of Seaweed Meanders*, Definition 1.2](https://arxiv.org/abs/2610.25547v1). Write $a_{n,k}$ for the number of pairs of index $k$.

**Theorem.** For some constants $b,d>0$ and each fixed $k\ge1$,

$$
a_{n,k}\sim b\,r^{-n}\frac{(nd)^{k-1}}{(k-1)!}.
$$

Here $b$ is the balanced constant of the main proof. Moreover there is an $\epsilon>0$ such that for every sufficiently large $n$ and every $2\le k\le\epsilon n$,

$$
a_{n,k}^2>a_{n,k-1}a_{n,k+1}.
$$

This proves a lower range of [Lu's Conjecture 5.5](https://arxiv.org/abs/2610.25547v1), which asks for weak log-concavity throughout. The result concerns the low-index tail. Lu's Gaussian limit theorem concerns the central region.

## 1. A bivariate identity

Give each nonempty diagram of size $n$ weight $x^n y^{I-1}$. A cut common to both rows separates components and adds indices. Start by counting diagrams without such cuts. The junction splitting from the main proof works unchanged. The shared vertex is an endpoint in both pieces, owing to the added singleton and the absence of a common cut. Gluing merges two paths into one and leaves all other components unchanged. Thus **$I-1$ is additive at a junction**, while $I$ is additive at a common cut.

Define $H(x,y),F(x,y),P(x,y)$ exactly as in the main proof, allowing all unsplit diagrams and marking by $y^{I-1}$. More explicitly, $H$ uses all nonempty diagrams without common cuts or junctions, $F$ those of size at least 2 with an initial top singleton, and $P$ those in $F$ also having a terminal singleton. In $F,P$ use $x^{n-1}$ in place of $x^n$. At $y=0$ these are precisely the main proof's three functions. Write

$$
T=H(1-P)+2xF^2,\qquad
D=1-P-yT.
$$

By splitting at every junction the series for diagrams without common cuts is $T/(1-P)$. Arbitrary diagrams are nonempty sequences of these with an extra $y$ for each common cut. Hence

$$
K(x,y)=\sum_{n,k\ge1}a_{n,k}x^n y^{k-1}
=\frac{T(x,y)}{D(x,y)}.
$$

For comparison, splitting at common cuts and enumerating restricted part sets are treated in [Archer, Geary and Laudone](https://arxiv.org/abs/2512.05890v3) and [Lu](https://arxiv.org/abs/2610.25547v1).

## 2. Analyticity and the moving pole

The number of odd blocks equals twice the number of paths, counting an isolated vertex as two unmatched incidences. Thus the number $h$ of internal cuts ending odd blocks satisfies $h\le 2I$. For $0<\delta<1$, the bound of Section 3 of the main proof with $L=n-1$, multiplied by $\delta^{h/2-1}$ and summed over $h$, bounds the total absolute coefficient weight at $|y|\le\delta$ by

$$
2\delta^{-1}(\sqrt3+4\sqrt\delta)^{n-1}.
$$

Choose $R_0>r$ below $1/\sqrt3$, then take $\delta$ small enough to ensure analyticity of $H,F,P$ on a neighborhood of the closed polydisk $|x|\le R_0$, $|y|\le\delta$. Shrink $R_0$ if needed so that $D(x,0)$ has just its simple zero $r$ inside and none on the circle. For all sufficiently small $|y|$, Rouché's theorem and the implicit function theorem give just one zero $R(y)$ there, simple and analytic in $y$, with $R(0)=r$. At $(r,0)$ we have $T=2rF^2>0$, $D_x=-P_x<0$, and $D_y=-P_y-T<0$. Consequently $R'(0)<0$.

Set
$$
L(y)=\log(r/R(y)),\quad d=L'(0)>0,\quad
W(y)=\frac{-T(R(y),y)}{R(y)D_x(R(y),y)}.
$$

Take the branch with $L(0)=0$. Then $W(0)=b>0$. Subtract $W(y)/(1-x/R(y))$ from $K$ and bound the analytic remainder on $|x|=R_0$. With $\eta=r/R_0<1$ we obtain, uniformly in a fixed neighborhood of $y=0$,

$$
r^n [x^n]K(x,y)=W(y)e^{nL(y)}+O(\eta^n). \tag{1}
$$

For fixed $j=k-1$, extraction of $[y^j]$ gives a polynomial in $n$ of degree $j$ with leading coefficient $bd^j/j!$ and exponentially small error. This proves the first assertion and strict log-concavity for every fixed $k\ge2$ (the limiting ratio is $k/(k-1)$).

## 3. Uniform coefficient estimate

To handle growing $j$, let $t=j/n$ and take $0<t\le t_0$ with $t_0$ small. The analytic function $\mu(s)=sL'(s)$ has $\mu'(0)=d$. Set $s=s(t)$ equal to its small positive inverse and put

$$
V(t)=s\mu'(s)/t,\qquad
\Phi(t)=L(s)-t\log s.
$$

Here $V$ extends analytically with $V(0)=1$. By taking $t_0$ smaller, assume $1/2<V<2$, $W(s)>b/2$, and $L(s)>0$ throughout the positive interval. We claim uniformly as $j\to\infty$ in this range,

$$
r^n a_{n,j+1}=
\frac{e^{n\Phi(t)} W(s)}{\sqrt{2\pi j V(t)}}
\left(1+\frac{E(t)}{j}+O(j^{-3/2})\right) \tag{2}
$$

for a function $E$ analytic near $[0,t_0]$.

Indeed, use the Cauchy circle $y=s e^{i\theta}$ in (1). After division by $e^{n\Phi(t)}$, the remainder contributes $O(\eta^n e^{-nL(s)})$. The main integral has amplitude $W(s e^{i\theta})$ and exponent $j f(t,\theta)$ with

$$
f(t,\theta)=\frac{L(s e^{i\theta})-L(s)}{t}-i\theta.
$$

It extends analytically at $t=0$ because $s(0)=0$. The constant and linear terms in $\theta$ vanish and the quadratic term is $-V(t)\theta^2/2$. For all $|\theta|\le\pi$ there is a uniform bound $\Re f\le-c\theta^2$ for some $c>0$. To see this, write $L(y)=dy+\sum_{h\ge2}l_h y^h$ with real coefficients. In the real part before dividing by $t$, the tail is at most $(1-\cos\theta)\sum_{h\ge2}h^2|l_h|s^h=O(s^2)(1-\cos\theta)$, dominated by $-ds(1-\cos\theta)$.

For clarity, substitute $u=\sqrt j\,\theta$ and restrict to $|u|\le j^{1/20}$ using this bound. Write $f_i$ and $w_i$ for Taylor coefficients in $\theta$ of $f$ and the amplitude. Factoring out $e^{-Vu^2/2}$, the integrand becomes

$$
w_0+j^{-1/2}(w_1u+w_0 f_3u^3)
+j^{-1}\left(w_2u^2+(w_1 f_3+w_0 f_4)u^4+\tfrac12 w_0 f_3^2 u^6\right)
+O\left(j^{-3/2}(1+|u|^{12})\right).
$$

All Taylor remainders are uniform by analyticity, since $|u|^3/\sqrt j$ is uniformly small on this interval. The odd term integrates to zero. Extending the Gaussian integrals to the line costs less than any inverse power of $j$. Their ratios give $E(t)$ by dividing the integral of the displayed $j^{-1}$ polynomial against the Gaussian by $w_0\sqrt{2\pi/V}$. These ratios are analytic since $V$ and $w_0$ stay positive. This proves (2).

## 4. Taking second differences

The logarithm of (2) is

$$
n\Phi(j/n)-\tfrac12\log j+\log\!\frac{W(s)}{\sqrt{2\pi V(t)}}+
E(t)/j+O(j^{-3/2}).
$$

Use the centered second difference $g(j+1)-2g(j)+g(j-1)$. Differentiation gives $\Phi'(t)=-\log s$ and $\Phi''(t)=-1/(tV(t))$. Therefore the first term has second difference at most $-1/(2(j+1))$, by integrating the second derivative against the unit triangular kernel. The other displayed terms have second differences $O(j^{-2})$, $O(n^{-2})$, $O(j^{-3})$, and $O(j^{-3/2})$, respectively, using bounded derivatives of the analytic factors. Thus the second difference is strictly negative for all sufficiently large $j$ with $j+1\le t_0 n$. The finitely many remaining positive values of $j$ follow from Section 2 for sufficiently large $n$. Taking $\epsilon=t_0/2$ proves the assertion.
