# The fixed-temperature front variance at low temperature

Research draft. Same free right front as in [PROFILE.md](PROFILE.md). This is about the variance $\sigma^2(q)$ in the **infinite-time** CLT at each fixed $q$, in contrast with a bounded time interval on the $q^{-3}$ scale in [SPEED.md](SPEED.md) or [PAIR.md](PAIR.md).

**Theorem.** As $q\downarrow0$,
$$
                            \sigma^2(q)=q+O(q^2).                   \tag{V1}
$$
The leading variance rate agrees with the effective diffusion coefficient $q/2$ of the physics approximation discussed in [PAIR.md](PAIR.md). The proof below controls arbitrarily long times without exchanging two limits. One key point is to change the reference measure for the moving frame by a one-site tilt. It cancels a potentially critical first-order failure of invariance.

## 1. Notation and a half-line gap estimate

Write $p=1-q$, and let $Y=(Y_1,Y_2,\ldots)$ be the moving frame, with $Y_0=1$. Use the generator $L$ from [PROOF.md, §2](PROOF.md), namely the refresh terms with indicators $C_i=\mathbf1_{\{Y_{i-1}+Y_{i+1}>0\}}$, push $Y\mapsto PY=(1,Y_1,Y_2,\ldots)$ at rate $q$, and retreat $Y\mapsto SY=(Y_2,\ldots)$ at rate $pY_1$. Denote the product Bernoulli$(q)$ measure on the positive sites by $\pi$, the invariant probability of the moving frame by $\mu$, and set $F=Y_1Y_2$, $u=\mu F$. We use
$$
       \mu Y_1=q+O(q^2),\qquad u=O(q^2),\qquad
       v=q^2-p^2u/2 ,
$$
already from [SPEED.md, §1](SPEED.md). Throughout, unmarked $L^2$ norms are for $\pi$, and $C,c$ in estimates for small $q$ are uniform unless otherwise indicated.

For local $f$ put
$$
        D(f)=\sum_{i\ge1} D_i(f),\qquad
        D_i(f)=\pi[C_i\operatorname{Var}_i f]
               =pq\,\pi[C_i(\nabla_i f)^2],
$$
where $\nabla_i f=f|_{Y_i=1}-f|_{Y_i=0}$. We need the standard one-dimensional gap order in the version
$$
                       \operatorname{Var}_\pi f\le C q^{-3}D(f).     \tag{V2}
$$
Here is a proof to ensure the precise boundary and power. Partition into consecutive blocks of size $l=\lceil 4/q\rceil$. Use the martingale-difference estimate in [PROOF.md, §6](PROOF.md) with the direction reversed, starting at a right endpoint beyond the support. It gives
$$
 \operatorname{Var}_\pi f\le C\sum_B\pi[U_B\operatorname{Var}_B f],
$$
where $U_B$ indicates an infection in the preceding block, and $U_B=1$ on the first block. Indeed the failure probability is at most $p^l\le e^{-4}$; at the first block one can simply use its unconstrained variance (or append an independent dummy block on the left in the product estimate). Apply ordinary conditional variance tensorization within $B$.

For each resulting unconstrained addition of an infection at $x\in B$ from a pattern $A$ with $U_B=1$ and $x$ healthy, find the nearest infection $j<x$ to its left, using also $j=0$ in the first block. The corridor is healthy. Move $j$ to $x-1$ by successively adding an infection to the right and removing its predecessor, add at $x$, and undo the transport, retaining the addition at $x$. With $j=0$ never remove the pin: create the mobile infection at 1 when needed, and erase it upon return. This legal path uses at most $Cl$ edges.

For precision, compare each product edge weight $q\pi(A)$ with $q\pi(A')$ for a legal edge of the path, where $A'$ is the endpoint pattern with fewer infections. We work on the finite union of the two blocks involved with other sites fixed (just the first block in the pin case).
* In outward transport and the target addition, the smaller count is the original count for $j>0$ and exceeds it by at most one for $j=0$. The weight ratio is at most $1$ and $C/q$, respectively. For a given edge there are $O(l^2)$ possible $(j,x)$ in the first case and $O(l)$ in the second.
* In return transport the count excess is at most one for $j>0$ and at most two for $j=0$. Now $x$ can be recovered up to a bounded choice: after the moving infection or adjacent mobile pair, the next infection to its right is exactly $x$. More explicitly, given the flipped site $z$, the rightmost mobile site before or after the flip is $z$ or $z+1$ on this leftward transport; in the last erasure against the pin it is $z=1$. So $x$ is the first occupied site strictly beyond that location in the endpoint with **more** infections. The possible $(j,x)$ thus number $O(l)$ and $O(1)$, respectively.

For each choice and direction only a bounded number of original patterns is possible: restore the empty corridor, the original $j$ and healthy $x$, keeping all other sites; each step type occurs at a given flipped site a bounded number of times. Thus the total ratio charged to any legal edge before the path-length factor is $O(l^2+l/q+1/q^2)=O(l^2)$. Cauchy–Schwarz along the path costs one more $O(l)$; block pairs have bounded overlap. This proves (V2).

## 2. A nearly invariant reference measure

Two useful inequalities, first for local real functions, are
$$
 \begin{aligned}
 \|Y_1 f\|_2&\le C(\sqrt q\|f\|_2+\sqrt{D(f)}),\\
 \|F f\|_2&\le C(q\|f\|_2+\sqrt{D(f)}).                             \tag{V3}
 \end{aligned}
$$
Indeed write the value with a site set to one as its conditional mean plus $p\nabla_i f$, first at site one, which is unconstrained, then at site two on $Y_1=1$, which ensures $C_2=1$. We will also use
$$
 \begin{aligned}
  |\pi[(F-q^2)f]|&\le C q\sqrt{D(f)},\\
  |\pi[(F-q^2)f^2]|&\le C\sqrt{D(f)}(q\|f\|_2+\sqrt{D(f)}).          \tag{V4}
 \end{aligned}
$$
Split $F-q^2=Y_1(Y_2-q)+q(Y_1-q)$. The first inequality follows by conditioning off site 2 or 1 and Cauchy–Schwarz; the two bounds separately are $\sqrt{pq\,\pi Y_1}\sqrt{D_2(f)}$ and $q\sqrt{pq}\sqrt{D_1(f)}$. For the square, the first term gives
$$
 \sqrt{D_2(f)}
    \left(pq\,\pi[Y_1(f|_{Y_2=1}+f|_{Y_2=0})^2]\right)^{1/2}
       \le C\sqrt{D(f)}(\|Ff\|_2+\sqrt q\|Y_1 f\|_2).
$$
The second term is bounded by $Cq\sqrt{D_1(f)}\|f\|_2$. This proves (V4).

Define a probability $\omega$ by
$$
                d\omega=Z_0^{-1}(1+qY_1/2)\,d\pi,
                  \qquad Z_0=1+q^2/2 .
$$
In the product adjoint pairing on local functions,
$$
           L^*1=q(Y_1-q),\qquad L^*Y_1=q(1+p)-2Y_1+F .
$$
Indeed refresh is product-reversible, and the gain terms of push and retreat on a density $h$ are $Y_1 h(SY)$ and $pq h(PY)$ respectively. Thus
$$
                     \omega Lf=\frac{q}{2Z_0}\pi[(F-q^2)f].         \tag{V5}
$$

Let $J_\nu(f)$ denote half the $\nu$-integrated sum of rates times squared jumps of $f$, including refresh and shifts; $J_\omega(f)$ is comparable to $J_\pi(f)$ and dominates $cD(f)$. Write $\mathcal B(f,g)=-\omega[f Lg]$. The jump product rule and (V4) give
$$
 \begin{split}
 \mathcal B(f,f)&=J_\omega(f)-\tfrac12\omega L(f^2)\\
                &\ge J_\omega(f)-C q^2\sqrt{D(f)}\|f\|_2-CqD(f).
 \end{split}
$$
For $\omega f=0$ we have $\|f\|_2^2\le C q^{-3}D(f)$ by comparing the two reference measures and (V2). Hence, for all sufficiently small $q$,
$$
             \mathcal B(f,f)\ge c J_\pi(f)\ge cD(f)
                           \quad(\omega f=0).                     \tag{V6}
$$
Using only the untilted product reference would not give the small factor $O(\sqrt q)$ in this absorption.

## 3. Quantitative invariant density

Let $V$ be the real completion of $\omega$-centered local functions in the norm $\sqrt D$. By (V2) it embeds in $L^2(\pi)$: in particular each fixed refresh difference is continuous under $L^2$ convergence for fixed $q$ (conditioning on one bit), and the norm on the completion is the square sum of these limiting constrained differences. The shifts are bounded as composition maps on $L^2(\pi)$ at fixed $q$, since $PY$ has law $\pi$ conditioned on $Y_1=1$ while $SY$ has law $\pi$ for $Y\sim\pi$. Thus $J_\pi$ is continuous on $V$ at fixed $q$. So is the bilinear form $\mathcal B$: for the refresh part integrate by parts under $\pi$, pairing the differences of $(1+qY_1/2)f/Z_0$ and $g$. Multiplication by this weight is bounded for the sum of $L^2$ and refresh norms, since only the first site changes the multiplier. The shift terms use only $L^2$ boundedness.

By (V4)–(V6) the real Lax–Milgram theorem applied to the transposed form gives $r\in V$ satisfying
$$
               \mathcal B(r,g)=\omega Lg
                           \qquad\text{for every local }g
$$
(by subtracting its $\omega$-mean), with
$$
             \sqrt{D(r)}\le C q^2,\qquad \|r\|_2\le C\sqrt q.        \tag{V7}
$$
Indeed the right side is bounded by $C q^2\sqrt{D(g)}$ by (V5). The finite **signed** measure $(1+r)\omega$ has mass one and annihilates the generator on cylinder tests, since the extension of the pairing agrees with $-\omega[r Lg]$ for local $g$. The Taylor argument in [PROOF.md, §2](PROOF.md) gives invariance also for finite signed measures. By the uniform cylinder convergence (P7) of [PROFILE.md](PROFILE.md) integration against this signed measure gives its cylinder integrals equal to those of $\mu$. This identifies it without any positivity assumption:
$$
                           d\mu=(1+r)\,d\omega .                    \tag{V8}
$$

## 4. The pair corrector

Let $P_t$ be the front semigroup. Define
$$
           h=\int_0^\infty P_t(F-u)\,dt-\text{its }\omega\text{-mean}.
$$
For fixed $q$, this is bounded continuous by uniform rapid convergence (P7) of [PROFILE.md](PROFILE.md); it satisfies $-Lh=F-u$ in the Feller generator domain by the semigroup identity. The uniform bound is **not** assumed uniform as $q\downarrow0$. There are local approximations $h_n$ converging with their generators uniformly: as in [SPEED.md, §4](SPEED.md), use the Taylor estimate for local functions and one further generator application for small fixed times, iterate by graph-norm contraction, then integrate on finite time intervals. The integrals converge in graph norm because $P_t(F-u)\to0$ uniformly, so their generators also converge. Center $h_n$ under $\omega$. By (V6) the approximations converge in $V$ and in $J_\pi$ since $\mathcal B$ on their differences tends to zero. Also they converge in $J_\mu$ by invariance and the identity $J_\mu(g)=-\mu[g Lg]$ for local tests. The limit energies agree with the actual jump sums by the square-sum argument, or by convergence of each fixed jump difference and completeness. These observations justify the jump pairings below.

For any $\omega$-centered local $f$ (and by passage to the limit for $h$),
$$
                 |\omega[f F]|\le C q\sqrt{D(f)} .
$$
Indeed the weight is constant where $F=1$, and
$\pi f=-\frac q{2Z_0}\pi[(Y_1-q)f]$, giving the bound by (V4) and the first-site estimate. Therefore (V6) applied to $\mathcal B(h,h)=\omega[h(F-u)]=\omega[hF]$ gives
$$
           \sqrt{J_\pi(h)}\le C q,\qquad
                           \|h\|_2\le C q^{-1/2}.                   \tag{V9}
$$
We also need the energy under the actual stationary measure. Using (V8),
$$
 \begin{split}
      J_\mu(h)&=\mu[h(F-u)]
                =\omega[h F]+\omega[rh(F-u)]\\
               &\le C q^2+C\|Fr\|_2\|Fh\|_2+C u\|r\|_2\|h\|_2
                \le C q^2 .                                      \tag{V10}
 \end{split}
$$
Here $\|Fr\|_2=O(q^{3/2})$ and $\|Fh\|_2=O(q^{1/2})$ by (V3), (V7), (V9). A bound on $\|r\|_2$ alone without its refresh energy would not give this estimate.

## 5. Cross variation and the variance

Use $Z=X-\delta Y_1$, $\delta=p/2$, and let $a=1-\delta$. Its drift is $q^2-p^2F/2$ and its martingale bracket has rate $a_Z$ as in (S12) of [SPEED.md](SPEED.md). In particular
$$
               \mu a_Z=q+O(q^2),\qquad a_Z\le C(q+Y_1).
$$
For a tail function $g$ denote by $K(g)$ the instantaneous sum of rates times the jump of $Z$ times the jump of $g$. For the product law,
$$
 \pi K(g)=\big((1+p)a-2\delta\big)\pi[(Y_1-q)g]
                  +(1+p)\delta\,\pi[Y_1(Y_2-q)g].                  \tag{V11}
$$
Indeed the push contribution is
$q\,\pi[(a+\delta Y_1)(g(PY)-g(Y))]$ and the retreat contribution is $p$ times this after the change of variables. The site-one refresh gives $-2\delta\,\pi[(Y_1-q)g]$. Using the product law under insertion yields (V11). Since $(1+p)a-2\delta=O(q)$ and the two centered pairings are bounded by $\sqrt{pq D_1(g)}$ and $\sqrt{p q^2 D_2(g)}$, (V9) implies $|\pi K(h)|\le C q^2$.

To change law put $s=d\mu/d\pi-1$. Equations (V3), (V7) and (V8) give
$$
         \|s\|_2=O(\sqrt q),\qquad
         \|Y_1 s\|_2=O(q),
$$
since the tilt itself is $1+O(q)$ uniformly. Pointwise Cauchy–Schwarz over jumps and then under $\pi$ now give
$$
   |\mu K(h)-\pi K(h)|\le
        \big(\pi[s^2 a_Z]\big)^{1/2}\sqrt{2J_\pi(h)}
                                     \le C q^2 .                    \tag{V12}
$$

It remains to relate the energies to the fixed-$q$ CLT. Let $\beta=p^2/2$. The corrected position $Z-\beta h(Y)$ has constant drift $v$ because $Lh=-(F-u)$. From stationary tail start the variance rate of its martingale is exactly
$$
                 \mu a_Z-2\beta\mu K(h)+2\beta^2 J_\mu(h).
$$
This identity follows first for the compensated local approximations by the jump bracket formula, and then by the graph and energy convergences in §4. To identify the rate with $\sigma^2(q)$, at integer times use the discrete martingale in [PROFILE.md, §5](PROFILE.md) from the same stationary start. Its second moment after $n$ steps is $n\sigma^2(q)$, and the difference of the two martingales is bounded by a constant depending only on the fixed $q$, since both correctors are bounded. Divide their $L^2$ norms by $\sqrt n$ and send $n\to\infty$. Thus (V10)–(V12) prove (V1).
