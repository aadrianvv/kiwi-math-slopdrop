# Arbitrary monotone transforms of the lifetime seen at a deterministic renewal inspection

Research manuscript. This is a separate, stronger converse; it assumes no regular variation, strict increase, continuity or smoothness of the transform. In particular the transform is allowed to collapse intervals, or to enlarge tiny neighborhoods of atoms into an entire scale. The proof uses monotone **marked measures**, not an assumption that marks and lengths determine one another. The compactification and Fourier lemmas of the narrower logarithm paper are included for completeness.

## 1. Statement

Let $X_i$ be strictly positive i.i.d. with distribution $F$ and infinite mean. Put $S_n=S_0+\sum_{j=1}^n X_j$, with $S_0$ finite, nonnegative and independent of the increments. Let $D_t=X_{n+1}$ on $S_n\le t<S_{n+1}$ and $D_t=1$ before $S_0$ for definiteness. The laws may be arithmetic, and $t\to\infty$ through real times. Write
\[
 \overline F(x)=\Pr(X_1>x),\quad m(t)=\mathbb E(X_1\wedge t),\quad
 \Phi(z)=1-\mathbb E e^{-zX_1}.
\]
For a nondecreasing right-continuous unbounded $k$, let $k^\leftarrow(v)=\inf\{x>0:k(x)\ge v\}$ at large levels $v$. Say $h$ is extended regularly varying with index $\gamma\in\mathbb R$ if for some $d(v)>0$
\[
 \frac{h(vz)-h(v)}{d(v)}\longrightarrow G_\gamma(z),\qquad
 G_\gamma(z)=
 \begin{cases}(z^\gamma-1)/\gamma,&\gamma\ne0,\\
 \log z,&\gamma=0,
 \end{cases}\qquad z>0.                                       \tag{1}
\]

**Theorem.** Let $g:(0,\infty)\to\mathbb R$ be any nondecreasing function. There exist deterministic, otherwise unrestricted $a_t>0,b_t\in\mathbb R$ such that
\[
                       (g(D_t)-b_t)/a_t\Rightarrow Y              \tag{2}
\]
for a proper nondegenerate real law if and only if one of the following three alternatives holds, **and** the indicated function $h$ satisfies (1) for some $\gamma$. Let $U$ be uniform on $(0,1)$.

1. $\overline F$ is regularly varying of index $-\alpha$ at infinity, $0<\alpha<1$. Take $v=t$, $h=g$, and $Z=W_\alpha$, the ordinary Dynkin–Lamperti total-life limit with density
\[
 \frac{\sin(\pi\alpha)}{\pi}x^{-1-\alpha}[1-(1-x)_+^\alpha],
 \qquad x>0.
\]
2. $m$ is slowly varying at infinity. Take $k=m$, $v=k(t)$, $h=g\circ k^\leftarrow$, $Z=U$.
3. $\overline F$ is slowly varying at infinity. Take $k=1/\overline F$, $v=k(t)$, $h=g\circ k^\leftarrow$, $Z=1/U$.

The canonical center and scale are $g(t),d(v)$, and the canonical law is $G_\gamma(Z)$. The pairs giving (2) are exactly those with $a_t/d(v)\to c>0$ finite and $(b_t-g(t))/d(v)\to e\in\mathbb R$; then $Y$ has law $(G_\gamma(Z)-e)/c$. When $g$ is unbounded above only $\gamma\ge0$ is possible. Nonincreasing transforms reduce to this statement by a change of sign.

Thus **any** nondegenerate affine limit of a monotone transform forces regular variation of $\Phi$ at zero. In particular there is no choice of monotone reparametrization that repairs an oscillating non-regularly-varying $\Phi$. The main issue is to prove this last assertion before passing to classical forward laws and quantiles.

## 2. Compactified profiles

Assume (2). Let $U_0(dv)=\sum_{j\ge0}\Pr(S_j\in dv)$ and use $U_0(t)$ for its mass on $[0,t]$. The exact crossing measure for the last renewal $y$ at or before inspection and the next length $x$ on $\{t\ge S_0\}$ is
\[
           {\bf1}_{\{y\le t<y+x\}}\,U_0(dy)F(dx).                          \tag{3}
\]
In particular for $x\ge t$ the probability of $\{t\ge S_0,D_t>x\}$ is $U_0(t)\overline F(x)$. Pre-delay probabilities are negligible as $t\to\infty$.

From any $t_n\to\infty$ extract a subsequence along which the probabilities
\[
               (1-e^{-x})F(t_n\,dx)/\Phi(1/t_n)
\]
converge weakly on $[0,\infty]$. Write $\phi_n=\Phi(1/t_n)$. Testing by $(1-e^{-zx})/(1-e^{-x})$ gives, for every $\Re z>0$,
\[
 \frac{\Phi(z/t_n)}{\phi_n}\to
 \Psi(z)=A+Bz+\int_{(0,\infty)}(1-e^{-zx})N(dx),\qquad \Psi(1)=1. \tag{4}
\]
Here $A,B$ are the masses at infinity and zero, respectively, and $N$ on the interior is the limiting measure divided by $1-e^{-x}$; $\int(1\wedge x)N(dx)<\infty$. In particular $\Re\Psi(z)>0$. On the interior $F(t_n\,dx)/\phi_n\to N(dx)$ vaguely; denote $N((x,\infty))$ by $J(x)$ for $x>0$.

The measures $Q_n(dv)=\phi_n U_0(t_n\,dv)$ converge vaguely on $[0,\infty)$ to a locally finite measure $Q$ with Laplace transform $1/\Psi$. Indeed the transforms are $\phi_n\mathbb E e^{-z S_0/t_n}/\Phi(z/t_n)$, giving compact mass bounds and exponential tail control when testing at $z$ by using the bound at $(\Re z)/2$. Write $Q(s)=Q([0,s])$ and likewise for $Q_n$. Zero belongs to the support of $Q$, since $1/\Psi(z)\ge1/z$ for real $z\ge1$, incompatible with a positive support gap. Thus $Q(s)>0$ for all $s>0$. Dividing (4) by $z$ and multiplying by $1/\Psi(z)$, or differentiating $1/\Psi(z)$, gives
\[
 \begin{split}
  BQ(ds)+\left(AQ(s)+\int_{[0,s)} J(s-v)Q(dv)\right)ds&=ds,\\
  sQ(ds)&=Q*Q*(B\delta_0+xN(dx))(ds).
 \end{split}                                                   \tag{5}
\]
These are equalities of measures by uniqueness of Laplace transforms. In particular $u+x$ belongs to the support of $Q$ whenever $u$ is in its support and $x>0$ in the support of $N$, using $u,0,x$ in the second convolution.

For almost every $s>0$, $D_{t_ns}/t_n$ converges on $[0,\infty]$ to a law $W_s$. The mass at infinity is $A Q(s)$, by the exact tail identity, and
\[
 \Pr(W_s>x)=Q(s)(A+J(x))\qquad(x>s).
                                                                    \tag{6}
\]
Indeed the convergence of tails follows at continuity points of $Q(s)$ and $J(x)$; right continuity gives the identity for all $x>s$. The finite strictly positive part of the law is the length projection of
\[
                   {\bf1}_{\{v\le s<v+x\}}\, Q(dv) N(dx).         \tag{7}
\]
To see this, test on compact subsets of $x\in(0,\infty)$ using the product of the two vaguely convergent measures. For almost every $s$, the two boundaries carry no product mass, by Tonelli on a countable exhaustion. These tests and (6) uniquely determine any subsequential limit on the compactification. The mass in (7) is
\[
                   p(s)=\int_{[0,s)}J(s-v)Q(dv).
\]
For $B=0$, the remaining mass at zero vanishes almost everywhere by (5). For $B>0$, $Q(dv)=q(v)dv$ with $0\le q\le1/B$, and the remaining mass is $Bq(s)$ almost everywhere. We may take $q$ continuous on $[0,\infty)$ with $q(0)=1/B$: in (5) the convolution of the locally integrable $J$ and locally bounded $q$ is continuous by translation continuity in $L^1$ on bounded intervals. Thus when $N\ne0$, $q(s)>0$ and $p(s)>0$ at all sufficiently small positive $s$, while $q(s)<q(0)$ there.

## 3. A uniform Fourier estimate for sublinear lengths

The small-length part of a drift profile requires more than (6). We record a uniform estimate for arbitrary renewal laws, using the half-open convention as above. For $t>0$ and $y>0$ define
\[
 P_{t,y}(s)=\Pr(t s\ge S_0,\ D_{ts}\le y),\qquad
 H_y(z)=\mathbb E[(1-e^{-zX_1}){\bf1}_{\{X_1\le y\}}].
\]
Extend $P$ by zero for $s<0$. By integration over the crossing interval, the Fourier transform of $e^{-s}P_{t,y}(s)$ at $\theta$ is
\[
       \frac{\mathbb E e^{-zS_0}}{1+i\theta}
             \frac{H_y(z)}{\Phi(z)},\qquad z=(1+i\theta)/t.        \tag{8}
\]
The same formula and estimates apply to strict cutoffs.

For any $L\ge1$ the integral of the squared modulus in (8) over $|\theta|\ge L$ is $O(1/L)$ with an absolute constant, uniformly in both $y$ and $t$. To prove this, first take $L\le|\theta|\le2L$ and put $r=t/(2L)$. On $0<X_1\le r$ the imaginary parts of $1-e^{-zX_1}$ have a common sign and their magnitudes are at least a fixed positive multiple of $|z|X_1$, since $|\theta|X_1/t\le1$ and $|\theta|\ge1$. Hence $|H_y(z)|\le C |H_r(z)|$ for $y\le r$. For $v\ge r$, Cauchy–Schwarz and $|1-e^{-zx}|^2\le2\Re(1-e^{-zx})$ give
\[
            |\Phi(z)-H_v(z)|^2\le2\overline F(r)\Re\Phi(z).
\]
For a strict cutoff at or below $r$ use the small-length argument with the inclusive $H_r$. Combining yields
\[
             |H_y(z)/\Phi(z)|^2
              \le C\left(1+\overline F(r)\Re(1/\Phi(z))\right).
\]
The band integral of the nonnegative real part here is at most $C L/\Phi((1+L)/t)$. Indeed average it against the Cauchy density $L/(\pi(L^2+\theta^2))$, which dominates $c/L$ on the band. The integral is exactly $1/\Phi((1+L)/t)$ by expanding $1/\Phi$ as the ordinary undelayed renewal transform and using the characteristic function $e^{-L|u|}$ of this density. The interchange is absolutely integrable by the weight $e^{-S_j/t}$ for undelayed sums. Since $\Phi((1+L)/t)\ge (1-e^{-1/2})\overline F(r)$, the factor $|1+i\theta|^{-2}$ gives $O(1/L)$ on the band. Summing dyadic bands proves the assertion.

Assume now $B>0$. Choose $u_n=o(t_n)$ positive such that
\[
              \nu_n(u_n)\to B,\qquad
              \nu_n(y)=\frac{\mathbb E[X_1;X_1\le y]}{t_n\phi_n}.
\]
Such a choice follows by first taking cutoffs $\epsilon t_n$ at continuity points, then $\epsilon\downarrow0$, in the compactified probabilities of §2, since $x/(1-e^{-x})$ extends to one at zero. For any $y_n\le u_n$ with $\nu_n(y_n)\to h$, (8) converges pointwise to $h/\Psi(1+i\theta)$ by the uniform first-order expansion below $u_n$. This is the transform of $h e^{-s}q(s)$ on $s\ge0$. The uniform tail bound, bounded convergence on compact frequencies and Plancherel give
\[
        P_{t_n,y_n}(s)-\nu_n(y_n)q(s)\to0
                         \quad\text{in }L^2(e^{-2s}ds).
\]
The conclusion holds for arbitrary such cutoffs by subsequence compactness of the bounded $\nu_n(y_n)$, and likewise for strict cutoffs using their corresponding truncated moments.

After one further subsequence, for almost every $s>0$ we have
\[
        \sup_{0<y\le u_n}|P_{t_n,y}(s)-q(s)\nu_n(y)|\longrightarrow0. \tag{9}
\]
Indeed for each positive integer $j$ bracket the finite measures $\nu_n$ on $(0,u_n]$ at jumps across levels $k/j$, including both strict and inclusive cutoffs at each generalized quantile and the endpoints. The number of tests is bounded in $n$ for fixed $j$; between adjacent brackets any untested cutoff lies between two with moment difference at most $1/j$. A subsequence with almost-everywhere convergence of all these countably many sequences of tests exists by the $L^2$ result. Monotonicity bounds the supremum in the limit by $q(s)/j$ for every $j$. This proves (9), without requiring a pointwise local renewal theorem along the profile.

## 4. Ordered marks and the common-support argument

Call an inspection multiple $s>0$ good if the conclusions of §2 at $s$ hold with null crossing boundaries, if $Q$ has no atom at $s$, and if (9) holds when needed. This is a full Lebesgue measure set. It can be fixed **before** assigning marks. We may discard further null sets below. We use the elementary convergence-of-types fact: if $V_n\Rightarrow V$ and $l_n+h_n V_n\Rightarrow V'$ with $h_n>0$ and both limiting laws proper and nondegenerate, then $l_n\to l\in\mathbb R$, $h_n\to h\in(0,\infty)$ and $V'$ has law $l+hV$. Indeed use two common continuity levels of the limiting lower quantiles, near opposite ends of $(0,1)$ so both quantile differences are nonzero.

Choose a reference inspection time $\tau_n\to\infty$ (often $\tau_n=t_n r$ at one good $r$). Mark every length $x>0$ in rescaled units by
\[
                    z_n(x)=\frac{g(t_n x)-b_{\tau_n}}{a_{\tau_n}}.
\]
Along a further subsequence extract the weak limit of the probabilities
\[
  (1-e^{-x})\phi_n^{-1} F(t_n\,dx)\,\delta_{z_n(x)}(dz)
                  \quad\text{on }[0,\infty]\times[-\infty,\infty].
\]
Write the endpoint mark measures as $\mu_0(dz),\mu_\infty(dz)$ of masses $B,A$ respectively. On $0<x<\infty$ divide the limit by $1-e^{-x}$ to get a measure $\mu(dx,dz)$ with length marginal $N$. **The only order information used initially** is that any two support points $(x,z),(x',z')$ with $x<x'$ satisfy $z\le z'$, also at length endpoints. Otherwise disjoint open neighborhoods with strictly reversed orders would both receive positive mass eventually, impossible. In particular this allows splitting a length atom into many marks or collapsing a length interval onto one mark.

For good $s$, the law of $z_n(D_{t_ns}/t_n)$ tends on the compactified mark line to
\[
 P_s(dz)=q(s)\mu_0(dz)+\int C_s(x)\mu(dx,dz)+Q(s)\mu_\infty(dz),
 \qquad C_s(x)=Q(s)-Q(s-x),                                      \tag{10}
\]
where $Q(y)=0$ for $y<0$, and the first term is omitted when $B=0$. In fact the joint law with the rescaled length has exactly these three parts, with the endpoints at zero and infinity.

For finite positive lengths this follows by the product argument in (7). For lengths above a fixed continuity point $K>s$ the marked measure is exactly $Q_n(s)$ times the rescaled marked $F$-measure divided by $\phi_n$, up to the negligible initial-delay event. Send $K$ to infinity. For $B>0$, the marked first-moment measure up to $u_n$ in §3 converges weakly to $\mu_0$: it differs by a uniformly $1+o(1)$ factor from the defining compactified measure on that shrinking band, and its mass tends to the full zero atom $B$. To see the last identification, any subsequential limit of the restriction is dominated by the unrestricted limit, is supported at length zero, and has mass $B$. For a mark threshold, its preimage in lengths up to $u_n$ is a possibly empty, strict or inclusive initial interval by monotonicity. Hence (9), also for strict cutoffs by left limits, gives the first term of (10) on this band. Its total mass is $B q(s)$, leaving no other zero contribution. This proves (10).

We record positivity of the coefficients. For $B>0$ and all small good $s$, $q(s)>0$ and $C_s(x)>0$ for every $x>0$. For $B=0$ and $N\ne0$, $C_s(x)>0$ for $N$-almost every $x$ at almost every $s>0$. Indeed if $\inf\operatorname{supp}N=0$, (5) puts multiples of arbitrarily small support points in $\operatorname{supp}Q$, giving full support. If instead the infimum is $a>0$, all multiples of $a$ are in $\operatorname{supp}Q$; for $s$ not one of those multiples and $x\ge a$, either $x>s$ or $(s-x,s)$ contains a positive such multiple. These observations also apply with killing $A>0$.

Use $\tau_n=t_n r$ at one good $r$ in the appropriate range of positivity. Then $P_r$ is the law of $Y$. All $P_s$ in that range are mutually absolutely continuous, since their weights are strictly positive on the same measures. Consequently they are proper, nondegenerate and have the same closed support; no endpoint infinity occurs **in the marks**, even in the component measures entering (10). By (2) and convergence of types, every $P_s$ is an increasing affine image of the law of $Y$. Denote the common lower and upper support endpoints by $l,u$ (possibly infinite). All affine maps between these laws must fix each finite endpoint, including its probability mass.

### No profiles mixing an endpoint with other lengths

Suppose $B>0$ and $A+N((0,\infty))>0$. As good $s\downarrow0$, $Bq(s)\to1$, so $P_s\to\mu_0/B$ in total variation. This first component is below all remaining marks in the weak order just proved. In particular it is bounded above, because some other component is present and its marks are finite. If it is a point mass, the probability at the common lower endpoint tends to one, impossible since this mass is constant and $Y$ is nondegenerate. Otherwise convergence of types gives a nondegenerate affine limit of $Y$. The common upper endpoint $u$ must then be finite and equal to the upper endpoint of $\mu_0/B$: an infinite endpoint stays infinite under a nondegenerate affine limit, and a common finite endpoint is fixed. Thus *all* other marks equal $u$. Writing $p_0=\mu_0(\{u\})/B<1$, the probability of $u$ under $P_s$ is
\[
                 Bq(s)p_0+1-Bq(s).
\]
It is strictly above its limit $p_0$ at every sufficiently small good $s$, contradicting constancy. This excludes drift with any jump or killing component.

If $B=0,A>0,N\ne0$, then $Q(s)\uparrow1/A$ by the transform at zero, with strict inequality at each finite $s$ because (5) implies unbounded support. For good $s\to\infty$, $P_s\to\mu_\infty/A$ in total variation. This component lies above all remaining marks. The reflected argument just given, using the common lower endpoint in the nondegenerate case and the upper in the point case, excludes this possibility. Thus besides pure drift or pure killing only pure jumps remain.

## 5. Finite pure jumps: why a rank-straightening transform cannot succeed

Suppose $A=B=0$ and $\rho=N((0,\infty))$ is finite and positive. Then $Q(\{0\})=1/\rho$ by sending the Laplace argument to infinity in (4). In this section use a new reference time $\tau_n$ with
\[
             \tau_n\to\infty,\qquad \tau_n/t_n\to0,\qquad
                          \phi_n U_0(\tau_n)\to1/\rho.
\]
Such times are obtained by a diagonal choice of small positive continuity points $s\downarrow0$ in $Q_n(s)\to Q(s)$. Re-extract the marked limit using this reference. The law of its marks at inspection $\tau_n$ is asymptotically $\mu(dz)/\rho$, writing $\mu(dz)$ for the mark marginal. Indeed on any compact positive band of rescaled lengths the crossing measure is eventually just $\phi_n U_0(\tau_n)$ times the marked rescaled $F$-measure divided by $\phi_n$. These bands exhaust limiting mass one. Thus $\mu(dz)/\rho$ is the law of $Y$, and by (10) and positivity every good $P_s$ is equivalent to, and an increasing affine image of, this same law.

Let $p_*=\sup_y\Pr(Y=y)<1$. For any fixed $p_*<\lambda<1$ choose $\sigma_n\to\infty$ with $\sigma_n/t_n\to0$ and $\phi_n U_0(\sigma_n)\to\lambda/\rho$. Use the first crossing of the threshold $\lambda/(\rho\phi_n)$ by $U_0$; its overshoot over that level is at most one, since strictly increasing renewal epochs hit a fixed time at most once per path. Each fixed positive continuity point $s$ has $Q_n(s)\to Q(s)\ge1/\rho$, proving the sublinear property.

Under the fixed reference marks, extract a compactified joint limit at inspection $\sigma_n$. On finite positive lengths it is exactly $(\lambda/\rho)\mu(dx,dz)$. There is no mass at infinite length by the tail identity (6) with $\phi_n U_0(\sigma_n)\to\lambda/\rho$ and $J(K)\to0$. Consequently the mark law is
\[
                         P^\lambda=\lambda\,\mathcal L(Y)+
                               (1-\lambda)\,\nu_\lambda,          \tag{11}
\]
where $\nu_\lambda$ is on $[-\infty,l]$, $l=\operatorname{ess\,inf}Y$. Indeed the remaining lengths have limit zero and the joint limit at this inspection is ordered, by the same neighborhood argument as for the marked measures. This does not assign any internal order among coincident length atoms.

In fact (11) is proper and $P^\lambda=\mathcal L(T_\lambda Y)$ for an increasing affine map $T_\lambda$. To see this despite a possible initial mass at $-\infty$, work at continuity levels of the lower quantiles in $(1-\lambda,1)$. There the quantiles of (11) are finite and equal to the full quantiles of $Y$ at the linearly rescaled levels $(p-1+\lambda)/\lambda$. This upper portion is nonconstant for both (11) and $Y$, the latter because $\lambda>p_*$. Two common continuity levels near the ends of this interval therefore force the affine location and scale comparison between the normalizations at $\sigma_n$ and $\tau_n$ to converge to proper nondegenerate constants, using (2). This proves the assertion, so $l$ is finite. Also $T_\lambda(l)<l$: equality would put mass $(1-\lambda)+\lambda\Pr(Y=l)>\Pr(Y=l)$ at the fixed endpoint, and a larger endpoint is impossible.

The law of $Y$ is now atomless. An atom of mass $p>0$ above $l$ would make $\lambda p$ an atom mass of $P^\lambda$, hence of $Y$, for every $\lambda\in(p_*,1)$, contradicting countability. An atom at $l$ would give an atom at $l$ above $T_\lambda(l)$ in $P^\lambda$, which would require an atom above $l$ in $Y$. The separately extracted subsequences for different $\lambda$ do not matter since the common law $Y$ is fixed.

Suppose $N$ is not supported at one point. Choose a good $s$ strictly separating two support points. Then $Q(s)>1/\rho$ by (5) and $N((s,\infty))>0$. For all $y$ sufficiently far up the common support, with $y<u=\operatorname{ess\,sup}Y$, we have
\[
         P_s((y,\infty))=\rho Q(s)\Pr(Y>y).
\]
Indeed a support point with length $>s$ and mark $<u$ exists by atomlessness, so every mark above that point belongs to a length $>s$. Let $T_s$ be the affine map carrying $Y$ to $P_s$. It fixes $l$ but is not the identity by this tail equation, so $u=\infty$. With $K_*(y)=\Pr(Y>y)$ we have for all large $y$
\[
 K_*(T_s^{-1}y)=\rho Q(s)K_*(y),\qquad
 K_*(T_\lambda^{-1}y)=\lambda K_*(y).
\]
The two inverse maps commute. Indeed both compositions have the same slope and give the same tail for all large inputs; unequal intercepts would give a fixed nonzero period on a half-line for a positive tail tending to zero. But a map commuting with the nonidentity affine map $T_s$ must preserve its unique fixed point $l$, contradicting $T_\lambda(l)<l$. This leaves only **singleton** finite jump measures, to be excluded by the crossing argument in §7. No restriction on the mark distribution inside a singleton was used.

## 6. Infinite pure jumps

Assume $A=B=0$ and $N((0,\infty))=\infty$. Then $Q$ has full support by §4, $Q(0)=0$, and $Q$ has no atoms. For a direct proof of the last assertion, sum the jumps of a Poisson measure of intensity $dt\,N(dx)$ on time and length, starting from zero. On bounded time intervals the sum of jumps of size $\le1$ is finite almost surely by its finite mean, and the number of larger jumps is finite. This increasing process $L_t$ has Laplace transform $\exp(-t\Psi(z))$ for real $z>0$ by truncation and the Poisson formula. Its expected occupation measure is therefore $Q$ by the transform $1/\Psi$. Every interval of positive rational endpoints contains a jump almost surely, by the infinite intensity; paths are strictly increasing and cannot spend positive time at one value. This proves atomlessness. In particular $Q(s)$ is continuous and strictly increasing.

Return to a reference $\tau_n=t_n r$ at a good $r$ with $0<r<M$, where $M=\sup\operatorname{supp}N\in(0,\infty]$. The laws $P_s$ at good times have the properties of §4. Write
\[
                        K(y)=\mu\{(x,z):z>y\},\qquad l<y<u.
\]
For each such $y$ choose a support point $(x_0,z_0)$ with $x_0>0$ and $z_0<y$, using the common support of the mark laws. All marks above $y$ thus have length at least $x_0$. Consequently $0<K(y)<\infty$ and
\[
           P_s((z,\infty))=Q(s)K(z)\qquad
                   (y\le z<u,\ 0<s<x_0,\ s\text{ good}).         \tag{12}
\]
This reasoning does not require a one-to-one length-mark correspondence.

### 6.1. The mark marginal has a rigid tail

Choose pairs $r_i<s_i\downarrow0$ of good times with $\beta_i=Q(s_i)/Q(r_i)>1$ tending to one by continuity. Let $T_i$ be the increasing affine map between $P_{r_i}$ and $P_{s_i}$. For each fixed $l<y<u$ and every sufficiently large $i$, throughout $y\le z<u$,
\[
                T_i(z)>z,\qquad K(T_i(z))=K(z)/\beta_i .          \tag{13}
\]
Indeed the upper tail at $z$ is strictly larger under the later law by (12), whereas its tail at $T_i(z)$ is the earlier one. The first inequality means the equation can be iterated upwards on its entire indicated domain.

Both endpoints cannot be finite, since $T_i$ would then fix both. If $l$ is finite and $u=\infty$, the maps fix $l$ with slopes $d_i>1$ eventually. If $l=-\infty$ and $u$ is finite they fix $u$ with slopes $0<d_i<1$ eventually. If both endpoints are infinite, the maps eventually commute pairwise: the two compositions in either order give the same value of $K$ at all sufficiently large inputs; unequal intercepts with identical slopes would make a positive tail tending to zero periodic on a half-line. Any such map of slope different from one would have a common finite fixed point with all the others, impossible by (13) at that very point for large $i$. Thus in this case they are eventually positive translations.

In these three respective cases introduce the increasing coordinate
\[
  \xi(y)=\log(y-l),\qquad
  \xi(y)=-\log(u-y),\qquad
  \xi(y)=y.
\]
Each has range $\mathbb R$, and $T_i$ becomes translation by $c_i>0$. Set $K_0=K\circ\xi^{-1}$. Then $c_i\to0$. Otherwise on a subsequence $c_i\ge\epsilon>0$, and a fixed strict drop $K_0(v)>K_0(w)$ with $v<w$ contradicts iteration from $v$ a fixed number of times until past $w$, since $\beta_i\to1$. A strict drop exists: if $u=\infty$ the tail tends to zero there, and if $l=-\infty$ the total mark measure is infinite. By the floor and ceiling of $(w-v)/c_i$ in (13), for every fixed $v<w$ eventually
\[
 \left|\log\frac{K_0(v)}{K_0(w)}
         -(w-v)\frac{\log\beta_i}{c_i}\right|\le\log\beta_i.
\]
One strict drop gives a positive limit $\eta$ for the coefficient, and then all pairs give
\[
                      K(y)=C\exp(-\eta\,\xi(y)),\qquad C>0.       \tag{14}
\]
In particular there is no interior mark atom or gap, and a finite upper endpoint carries no mass by taking thresholds up to the endpoint (the upper tail above any fixed interior value is finite). A finite lower endpoint cannot carry mass either: a support point at $l$ with positive length would force all marks above $l$ to have lengths bounded away from zero, contrary to $K(l+)=\infty$. Thus **only now** do we know that the mark marginal is atomless. The coordinate $w=K(z)$ pushes $\mu$ to ordinary Lebesgue measure on $(0,\infty)$ by (14).

### 6.2. The breakpoint and the shape of the renewal potential

For any good $0<s<M$ a support point with length $>s$ and mark $<u$ exists by atomlessness. Thus (12) holds on an upper segment of the mark range for this $s$, even if $s$ is not small. Let $T$ be the affine map taking $P_r$ to $P_s$. Then
\[
                    Q(s) K(Tz)=Q(r)K(z)\qquad(l<z<u).             \tag{15}
\]
This is true on a terminal segment by the tail formula. To extend to all $z$, when one endpoint is finite $T$ fixes it, so (14) makes the ratio constant. When both endpoints are infinite, the exponential in (14) and the terminal relation force slope one, with the same conclusion. Consequently if $Z_s$ has law $P_s$, then $Q(s)K(Z_s)$ has a **common law** for all good $0<s<M$.

We give a precise rank argument rather than identifying lengths with marks pointwise. For fixed $s$ with $N(\{s\})=0$, the set of lengths $x>s$ is the set $w=K(z)<J(s)$ up to $\mu$-null sets. Indeed in the joint pushforward of $\mu$ by $(x,z)\mapsto(x,K(z))$, no support point with $x>s$ may have strictly larger $w$ than one with $x<s$. These two groups exhaust the measure; the first has finite mass $J(s)$ and the $w$-marginal is Lebesgue measure. Hence the first group fills the initial interval of precisely this length, with no boundary mass. Equivalently, if a positive part of that group were above $J(s)$, an equal positive mass from the other group would lie below $J(s)$, contradicting the order. This argument still permits a length atom to occupy a whole interval of $w$.

The crossing weight $C_s(x)$ in (10) equals $Q(s)$ on $x>s$ and lies strictly between zero and $Q(s)$ on $0<x<s$. Therefore
\[
 \Pr\big(Q(s)K(Z_s)<v\big)
 \begin{cases}
    =v,&0<v\le Q(s)J(s),\\
    <v,&v>Q(s)J(s).
 \end{cases}                                                     \tag{16}
\]
There is positive mass at lengths both above and below $s$. Thus the breakpoint belongs to $(0,1)$ and is determined by the common law. Call it $c_*$. By right continuity $Q(s)J(s)=c_*$ for every $0<s<M$, since this holds on a dense full-measure set. In particular $J$ is continuous and strictly decreasing on this interval, ruling out all interior length atoms and gaps.

For fixed good $s<M$, simultaneous application of the rank argument to a countable dense set of thresholds in $(0,s)$ now gives
\[
                x=Q^{-1}(c_*/w)\quad\text{for almost every }
                         (x,w)\text{ with }w>J(s).
\]
Indeed the comparisons with all these thresholds determine a point in $(0,s)$ uniquely by continuity and strict monotonicity. Here $Q^{-1}$ is the ordinary inverse of the continuous function $Q$. It follows from (10) and the Lebesgue $w$-marginal that on $v>c_*$ the common law in (16) has density
\[
            1-\frac{Q\big(s-Q^{-1}(c_* Q(s)/v)\big)}{Q(s)}.       \tag{17}
\]
The expression is continuous there, so equality of laws gives equality of the densities everywhere there. By continuity also in $s$, the quantity
\[
            R(u)=\frac{Q(s-Q^{-1}(u Q(s)))}{Q(s)},\qquad 0<u<1,   \tag{18}
\]
is independent of $s$ on $(0,M)$.

This forces $Q(s)=C_1 s^\alpha$ on $(0,M)$. Here is a proof. Put $b_1=1$. If $Q(s/(j-1))/Q(s)=b_{j-1}$ is constant, then $x=Q(s/j)/Q(s)$ satisfies
\[
                           R(x)=x/b_{j-1}
\]
by applying the induction hypothesis at $(j-1)s/j$. The left side decreases strictly and the right increases, so $x=b_j$ is constant. Hence $Q(is/j)/Q(s)=b_j/b_i$ for all integers $1\le i\le j$. By continuity the ratio at every fixed fraction is independent of $s$, and multiplicativity and strict increase give the stated power with $\alpha>0$. We obtain $J(x)=C_2 x^{-\alpha}$ on $(0,M)$ and zero on $[M,\infty)$ if $M<\infty$. Integrability near zero gives $\alpha<1$. An atom **at** finite $M$ is still allowed. In summary
\[
                    \Psi(z)=C_2 z\int_0^M e^{-zx}x^{-\alpha}dx
                           \qquad(z>0).                          \tag{19}
\]

### 6.3. Uniqueness of a full power

For a profile with $M=\infty$, normalization gives $\Psi(z)=z^\alpha$, and
\[
            c_*=Q(s)J(s)=\frac1{\Gamma(1+\alpha)\Gamma(1-\alpha)}
                        =\frac{\sin(\pi\alpha)}{\pi\alpha}.
\]
The value $c_*$ is determined by the law of $Y$ alone, not the chosen profile. In fact $P_r$ is precisely this law; the terminal survival function equals $Q(r)K(y)$, one of the three forms (14) with the support endpoints of $Y$. The endpoints determine which coordinate $\xi$ applies, and two values on a common terminal segment determine the exponent and constant. Thus the entire function $Q(r)K$ on $(l,u)$ is prescribed by $Y$, and the breakpoint of the distribution of $Q(r)K(Y)$ in (16) is prescribed as well. The displayed sine ratio strictly decreases on $0<\alpha<1$ (differentiate, using $\sin x-x\cos x>0$ for $0<x<\pi$). There is consequently at most one full power exponent among all subsequential profiles.

## 7. Excluding truncated powers, singletons and oscillation

The remaining truncated profiles in (19), $M<\infty$, also include the singleton case of §5 upon allowing $\alpha=0$. Their logarithmic derivative is
\[
 \frac{z\Psi'(z)}{\Psi(z)}
   =\alpha+\left(\int_0^1 y^{-\alpha}e^{zM(1-y)}\,dy\right)^{-1},
 \qquad z>0,
\]
by scaling the integral. It is strictly decreasing, in contrast to the full power profiles. Consider the differentiable function
\[
                 f(u)=\frac{\Phi(2e^{-u})}{\Phi(e^{-u})}\in[1,2].
\]
Along any profile at $t_n=e^{u_n}$ we have
\[
   f(u_n)\to\Psi(2),\qquad
   f'(u_n)\to -2\Psi'(2)+\Psi(2)\Psi'(1).
\]
This follows from (4) since for fixed $z>0$, $x e^{-zx}/(1-e^{-x})$ extends continuously to the compactification. The derivative limit is strictly **positive** for each truncated profile, by the preceding logarithmic derivative and $\Psi(1)=1$. All other possible profiles are $1,z$ or the unique possible full power $z^\alpha$, with values $1,2,2^\alpha$ at two.

On any compact subinterval of $(1,2)$ avoiding the possible $2^\alpha$, there is therefore an eventually **uniform positive** lower bound on $f'(u)$ whenever $f(u)$ belongs to that subinterval. Otherwise select a sequence of violations with derivative at most $1/n$, and extract a profile; its value forces it to be truncated, contradicting strict positivity. Distinct liminf and limsup would entail arbitrarily late downward crossings of such a nontrivial subinterval, impossible. Thus $f$ converges. Applying the same limit along $u_n-\log z$ shows that $\Psi(2z)/\Psi(z)$ is independent of $z>0$, excluding every truncated profile by strict decrease of its logarithmic derivative. The remaining profiles are distinguished by their value at two. Every sequence consequently has the same limiting profile, and $\Phi$ is regularly varying at zero with index $\alpha\in[0,1]$.

## 8. Transformation and normalization

By the Laplace Tauberian theorem and monotone density, regular variation of $\Phi$ with index $\alpha<1$ is equivalent to $\overline F$ regularly varying with index $-\alpha$, and index one to slow variation of $m$. In the interior case use $D_t/t\Rightarrow W_\alpha$, with the density in §1; this also follows from (7) at $s=1$ for the continuous power profile with $Q(dv)=v^{\alpha-1}dv/\Gamma(\alpha)$ and $N(dx)=\alpha x^{-1-\alpha}dx/\Gamma(1-\alpha)$. At the small-length endpoint use the full result of [the relative-age paper](PROOF.md), namely $m(D_t)/m(t)\Rightarrow U$ for slowly varying unbounded $m$. At the large-length endpoint, $U_0(t)\overline F(t)\to1$ by the Laplace Tauberian theorem and the tail identity applies.

In all three cases the law of $g(D_t)$ differs in Kolmogorov distance by $o(1)$ from that of
\[
                            h(v Z) .                             \tag{20}
\]
For the interior case this follows before applying $g$ from convergence of the CDFs uniformly to the continuous law of $W_\alpha$. At either endpoint, the CDFs of $k^\leftarrow(vZ)$ at $x>0$ are $\min(k(x)/v,1)$ and $(1-v/k(x))_+$ respectively. For the former use strict increase of $m$ and the uniform limit of the transformed CDFs, and for the latter use $U_0(t)\overline F(t)\to1$, the exact tail identity for $x\ge t$ and vanishing probability below $t$. At the large-length endpoint $vZ$ is always a large level; at the small-length endpoint $m$ is continuous and strictly increasing from zero to infinity. Applying the possibly discontinuous or non-strict $g$ cannot increase the CDF error because threshold preimages are initial intervals, with left limits handling strict endpoints. Increasing affine changes likewise preserve the error.

If (1) holds, the model (20) with center $h(v)$ and scale $d(v)$ tends after normalization to $G_\gamma(Z)$ by conditioning on $Z$. The center may be replaced by $g(t)$: in the interior it is identical, and at either endpoint
\[
             h(k(t))\le g(t)\le h((1+\epsilon)k(t))
\]
for each $\epsilon>0$, so (1) suffices by sending $\epsilon\downarrow0$.

For necessity the level $v$ may run through all sufficiently large real values. For the endpoints take $t=k^\leftarrow(v)$, so $k(t)/v\to1$: both $k$ are nondecreasing, right-continuous and unbounded slowly varying functions, with $k(x-)/k(x)\to1$ by comparison to $k(x/2)$. The preceding CDF formulas show the change in level costs $o(1)$ uniformly, even after applying $g$ and affine normalization. Thus (2) implies existence of positive $a(v)$ and real $b(v)$ such that $(h(vZ)-b(v))/a(v)\Rightarrow Y$.

The variable $Z$ has a continuous strictly increasing CDF on its support interior $I$, which is $(0,\infty)$, $(0,1)$ or $(1,\infty)$ respectively. At continuity points of the nondecreasing nonconstant finite function $R(z)=\mathcal Q_Y(\Pr(Z\le z))$, using the lower quantile $\mathcal Q_Y$, we have
\[
                  (h(vz)-b(v))/a(v)\longrightarrow R(z)
                            \qquad (z\in I).                      \tag{21}
\]
Indeed monotonicity sandwiches the left side between the normalized model quantiles at continuity levels just below and above $\Pr(Z\le z)$; take limits and then narrow the sandwich. This avoids any continuity hypothesis on $h$.

We may take $a,b$ Borel on a tail by replacing them using (21) at two fixed continuity points $x<y$ with $R(x)<R(y)$: take the difference of $h(vy)$ and $h(vx)$ divided by $R(y)-R(x)$, and the corresponding intercept. The replacement changes the scale by a factor tending to one and the location by $o(a(v))$. For each $c$ sufficiently close to one choose $x<y$ in $I$ for which $x,y,cx,cy$ are continuity points in $I$ and both differences $R(y)-R(x)$ and $R(cy)-R(cx)$ are positive. This is possible by choosing two small separated intervals of continuity levels up to the countably many exceptions, with a strict difference of values between them. Subtracting (21) at these pairs gives
\[
               \frac{a(cv)}{a(v)}\to L(c)>0,\qquad
               \frac{b(cv)-b(v)}{a(v)}\to M(c).
\]
Factoring any positive $c$ as a product of terms near one extends these limits to all $c>0$. The measurable limits satisfy $L(cd)=L(c)L(d)$ and $M(cd)=M(c)+L(c)M(d)$, so $L(c)=c^\gamma$ and $M(c)=K G_\gamma(c)$ for some real constants $\gamma,K$. This uses the measurable Cauchy equation in the case $L\equiv1$, and otherwise follows for $M$ by interchanging $c,d$.

Fix a continuity point $z_0\in I$. Writing $vz=(v z/z_0)z_0$ in (21) now extends the limit to every $z>0$ and gives $L(z/z_0)R(z_0)+M(z/z_0)$. This is of the form $K_0+K_1 G_\gamma(z)$, with $K_1>0$ by nonconstancy and monotonicity. Subtracting the limit at one yields (1) with $d(v)=K_1 a(v)$. If $g$ is unbounded above, an index $\gamma<0$ would make $a(2v)/a(v)$ eventually bounded strictly below one, so the increments $h(2v)-h(v)=O(a(v))$ sum along a dyadic sequence to a finite value, contradicting unboundedness. Thus $\gamma\ge0$ in that case.

Finally, in all three cases convergence of types as in §4, comparing the proposed normalization with the canonical one, gives the necessary scale and center ratios in §1. The converse follows by Slutsky. $\square$

## Scope and inputs

This is a generalization of the ordinary affine and logarithmic normalization questions, not a restatement of the historical problem. [Thorisson, §1, Problems 1.1–1.3](https://cms.dm.uba.ar/depto/public/Some%20Open%20Problems-preprint.pdf#page=1) asks in particular for ordinary multiplicative normalization. The forward endpoint statements, the natural-scale converse (compare [Thaler, 1998, Theorem 1](https://doi.org/10.1090/S0002-9947-98-02312-5)), and the elementary extended-regular-variation quantile algebra are not claimed as new here. The input for the full small-length endpoint law is named in §8. [Erickson, §9, Theorem 6](https://doi.org/10.1090/S0002-9947-1970-0268976-9) gives the transformed marginal in the regularly varying index-minus-one subclass. [Kesseböhmer–Slassi, Theorems 2.3–2.4](https://arxiv.org/pdf/math/0607681#page=7) give antecedent transformed waiting-time marginals under their wandering-rate assumptions. For slowly varying survival, [Kabluchko–Marynych, Theorem 2.4](https://arxiv.org/pdf/1605.02659#page=4) give the flanking-epoch limits; their upper-epoch limit also yields the forward $k(D_t)/k(t)$ marginal in alternative 3. Indeed the upper epoch divided by $t$ diverges in probability, the lower one is at most $t$, and slow variation compares the two upper scales. None of these forward limits gives the converse for an arbitrary monotone transform. The new obstruction is the implication from **an arbitrary monotone transformed limit with arbitrary location and scale** to regular variation of the renewal exponent, before using any of those endpoint laws.
