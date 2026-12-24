# The low-temperature speed and stationary-front invariance principle

We use the free front of [PROOF.md](DRIFT-ESTIMATES.md) (rightmost infection on the line); the speed agrees with the $v$ of [PROFILE.md](PROOF.md). Here $q$ is the infection probability in the ordinary rate-one FA-1f model and $p=1-q$.

**Result.** For every $0<q<1$ the speed satisfies
$$
                 \frac{q^2}{1+p^2}\le v\le q^2 .
$$
As $q\downarrow0$,
$$
                  v=\frac12 q^2+\frac58 q^3+o(q^3).                 \tag{S1}
$$
If the tail behind the front starts with its invariant law $\mu=\mu_q$, then on every bounded time interval
$$
            q\bigl(X(t/q^3)-X(0)\bigr)
                              \ \Longrightarrow\ B(t)+t/2           \tag{S2}
$$
in the Skorokhod topology, where $B$ is standard Brownian motion. This is a joint space-time scaling statement; it does **not** interchange the low-temperature and infinite-time limits to conclude an asymptotic formula for the fixed-$q$ CLT variance. In particular (S2) alone is not such a formula.

**Prior scope.** [Blondel–Deshayes–Toninelli](https://arxiv.org/abs/1803.08761) establish fixed-parameter front fluctuations above a threshold. The small-$q$ expansion and the simultaneous low-density space-time limit in (S1)–(S2) are different claims. This note does not identify a scaling limit from arbitrary deterministic initial states.

## 1. The entropy budget

Use the notation of [PROOF.md, §2](DRIFT-ESTIMATES.md); write $m_i=E_\mu Y_i$, $m=m_1$ and $u=E_\mu Y_1Y_2$. We first verify that the Cesàro parameter $\alpha$ there equals $q$ at each fixed $q$. This needs only the drift and distance estimates in that proof, not the CLT.

In the stationary moving frame consider the first $n$ sites behind the front after time $Cn$, starting with front at 0. By (2) there and the uniform exponential bound on jumps over one step, for constants $C,C'$ sufficiently large the front is in $[2n,C'n]$ except with probability $O(e^{-cn})$. Indeed, a small negative exponential of the displacement over the fixed step has expectation uniformly below one; iterate and apply Markov's inequality. Every site of our segment in this event has been visited by the front. For each deterministic $z$ in $[0,C'n]$, by first visit and (7) there,
$$
 \mathbb P(z\text{ visited by }Cn,\ D_z(Cn)\ge r)\le C'' e^{-cr} .
$$
Summing over those sites and dividing by $n$, the mean fraction of length-$l$ empty windows within the first $n$ sites, normalized by $n$, is at most $C'''e^{-c'l}+o_n(1)$, using the central site. Constants here may depend on fixed $q$.

For fixed $l$, the remote length-$l$ marginals converge in distance to mixtures of the empty state and product conditioned nonempty by [PROOF.md, §2.2](DRIFT-ESTIMATES.md) (averaging the conditional mixtures). The mean of the last site of such a mixture is $q$ times its nonempty probability divided by $1-p^l$. Thus the Cesàro mean of $m_i$ tends to $q$ by first taking $n\to\infty$ and then $l\to\infty$. Equation (3) and its Cesàro argument in [PROOF.md](DRIFT-ESTIMATES.md) now give
$$
                 J_\infty+\sum_{i\ge1} I_i(\infty)
                               \le (-\log p)v .                     \tag{S3}
$$
Here $\mu$ is extremal, for example by uniqueness in [PROFILE.md, §4](PROOF.md).

The first-coordinate generator is exactly
$$
           L Y_1=2(q-Y_1)+pY_1Y_2.
$$
Consequently with $\Delta=m-q$,
$$
           \Delta=pu/2,\qquad v=q-pm=q^2-p\Delta.                   \tag{S4}
$$
In particular $\Delta>0$ by positivity of prefix probabilities, and $v\le q^2$.

Subtract from (S3) $J_1=v\log(q/(pm))$ and
$$
               I_*=\Delta\log\frac{mp}{q(1-m)}
$$
(the cost for the first coordinate without conditioning, bounded by $I_1(\infty)$). The remaining budget is
$$
 \begin{split}
 0&\le [I_1(\infty)-I_*]+\sum_{i\ge2}I_i(\infty)\\
  &\le R=(v-\Delta)\log(m/q)-\Delta\log(p/(1-m)).                   \tag{S5}
 \end{split}
$$
The ratio $\log(p/(1-m))/\log(m/q)$ is at least $q/p$ by integrating $1/(1-x)$ and $1/x$ from $q$ to $m$. Therefore $v\ge\Delta/p$, giving the lower speed bound by (S4).

## 2. Small local errors

Hereafter constants are uniform as $q\downarrow0$ unless dependence on a fixed index is indicated. For any event $A$ depending on finitely many coordinates other than $i$ and guaranteeing $C_i=1$, write $a=\mu(A)$ and $b=E[\mathbf1_A Y_i]$. Then
$$
                (b-qa)^2\le C I_i(\infty)(b+qa).                    \tag{S6}
$$
Indeed Jensen on $A$ gives the symmetrized Bernoulli relative entropy between $b/a$ and $q$, times $a$, and use $(x-y)\log(x/y)\ge2(x-y)^2/(x+y)$ on its first term. Here and below zero conditioning masses contribute zero. For $i=1$ we have the stronger centered version
$$
                (b-ma)^2\le C [I_1(\infty)-I_*] (b+ma).             \tag{S7}
$$
In Jensen's difference for the symmetrized entropy keep just the convex term $D(\cdot\|q)$; its Jensen difference is the average of $D(\cdot\|m)$. Restrict to $A$ and use $D(x\|m)\ge(\sqrt{x}-\sqrt m)^2$ for the Bernoulli relative entropy.

Apply (S6) with $i=2$, $A=\{Y_1=1\}$. As $u,\Delta=O(q^2)$ by (S4),
$$
 (u-qm)^2\le C q^2 R,\qquad
 R\le Cq\,|v-\Delta|\le Cq(|u-q^2|+q^3).
$$
Together with $qm=q^2+O(q^3)$ these imply
$$
                     u=q^2+O(q^3),\qquad R=O(q^4).                \tag{S8}
$$
For example $z=|u-q^2|$ satisfies $z^2\le C(q^3 z+q^6)$.

For each fixed index $i$ we deduce $m_i=q+O_i(q^2)$ and $E Y_iY_{i+1}=q^2+O_i(q^3)$. Indeed for $i=1$ these follow from (S4), (S8). To propagate from $m_i$, use (S6) on coordinate $i+1$ with $A=\{Y_i=1\}$ and solve the quadratic bound for the pair moment. Use (S6) in the opposite direction, or (S7) for $i=1$, to estimate $q m_{i+1}$ (respectively $m m_2$) from that pair. Likewise $E Y_1Y_j=q^2+O_j(q^3)$ for every fixed $j\ge2$ by (S7).

We record a consequence for triple moments. If the conditioning event fixes two sites to one, is of probability $q^2+O(q^3)$ and guarantees facilitation at a third site $i\ge2$, the triple probability equals $q$ times this probability up to $O(q^{7/2})$ by (S6) and (S8). Conversely if the triple is known to be $q^3+O(q^{7/2})$ and removing the $i$-th requirement leaves an event guaranteeing facilitation, (S6) gives the same error bound on the discrepancy with $q$ times the remaining pair probability. These observations apply to three consecutive sites (first determine the triple by adding the rightmost site), and to triples $1,2,j$ for $j\ge3$ (add site 2 to $1,j$). They also apply to $1,j,j+1$ for $j\ge2$ by adding the last site.

## 3. The second speed coefficient

Pass along any subsequence $q\downarrow0$ extracting simultaneous limits for all fixed indices, denoted by
$$
 \begin{aligned}
 m_i&=q+b_i q^2+o(q^2),\\
 E Y_iY_{i+1}&=q^2+c_i q^3+o(q^3),\\
 E Y_1Y_j&=q^2+d_j q^3+o(q^3)\qquad (j\ge2).
 \end{aligned}
$$
Put $a=c_1=d_2$; we have $b_1=1/2$. The following stationarity equations use only the refresh, push and retreat terms of the generator in [PROOF.md, §2](DRIFT-ESTIMATES.md).

* For $Y_1Y_2$, $3u=q m_2+2q m+p E Y_1Y_2Y_3$, so $3a=b_2+2$.
* For $Y_iY_{i+1}$ with $i\ge2$, the two internal refresh terms sum in expectation to $q(m_i+m_{i+1})-2E Y_iY_{i+1}$. Push contributes $q$ times a difference of adjacent-pair moments and retreat contributes $p$ times a difference of triples of type $1,j,j+1$; both are $o(q^3)$. Hence $2c_i=b_i+b_{i+1}$.
* For $Y_1Y_j$ with $j\ge3$, the site-$j$ refresh has expectation $o(q^3)$: (S6) with $A=\{Y_1=1,C_j=1\}$ applies since $\mu(A)\le E[Y_1(Y_{j-1}+Y_{j+1})]=O_j(q^2)$. The remaining expectation is
$$
 q m_j-E Y_1Y_j + q(m_{j-1}-E Y_1Y_j)
                  +p(E Y_1Y_2Y_{j+1}-E Y_1Y_j).
$$
Thus $2d_j=b_j+b_{j-1}+1$.

Finally, for every $j\ge2$, stationarity of $Y_j$ gives
$$
 \begin{split}
 0={}&q(m_{j-1}+m_{j+1})-E[Y_j(Y_{j-1}+Y_{j+1})]\\
     &+E[Y_{j-1}Y_{j+1}(Y_j-q)]
                 +q(m_{j-1}-m_j)+p E[Y_1(Y_{j+1}-Y_j)] .
 \end{split}
$$
The first term on the second line is $o(q^3)$ by the triple estimate. Therefore
$$
       0=b_{j-1}+b_{j+1}-c_{j-1}-c_j+b_{j-1}-b_j+d_{j+1}-d_j.
$$
For $j\ge3$ this reduces to $b_{j-1}-2b_j+b_{j+1}=0$. Moreover
$$
                        \sum_{i\ge2}(b_{i+1}-b_i)^2<\infty .
$$
Indeed for each fixed finite range $i\ge2$ use (S6) on both directions of every adjacent pair there and subtract the target values $q m_i,q m_{i+1}$. After division of the squared differences by $q^6$, the factors $(E Y_iY_{i+1}+q m_i)/q^2$ and their counterparts tend to 2. Summing, (S5) and (S8) give a bound independent of the finite range after taking limits. Thus $b_j$ is constant for $j\ge2$. Substituting in the $j=2$ equation yields $0=3/2-2a$. This forces $a=3/4$ along every extracted subsequence (and $b_2=1/4$). By (S4) this proves (S1).

## 4. A bounded-time estimate in the nonreversible stationary frame

Let $\theta$ be the probability of $Y_2=1$ conditional on **all** other coordinates and put
$$
                  F=Y_1(Y_2-\theta),\qquad G=Y_1(\theta-q).
$$
By martingale convergence of the finite conditional probabilities and the pointwise inequality underlying (S6),
$$
 E|G|\le C\sqrt{I_2(\infty)(u+qm)}=O(q^3).                          \tag{S9}
$$
For any real cylinder function $f$, write $\mathcal E(f)=-\langle f,Lf\rangle_\mu$. Stationarity expresses this as one half the integrated jump rate times squared differences, with **no** reversibility requirement. Conditioning off site 2, its contribution on $Y_1=1$ is
$$
              \tfrac12 E[Y_1(p\theta+q(1-\theta))(f_1-f_0)^2],
$$
where $f_j$ is evaluated at $Y_2=j$. Since $p\theta+q(1-\theta)\ge\theta(1-\theta)$ and $E Y_1\theta=u=O(q^2)$, Cauchy–Schwarz gives
$$
 |\langle F,f\rangle_\mu|
    =|E[Y_1\theta(1-\theta)(f_1-f_0)]|\le C q\sqrt{\mathcal E(f)}.   \tag{S10}
$$

The cylinder functions are a core for the stationary $L^2$ generator. Indeed the Taylor bounds of [PROOF.md, §2](DRIFT-ESTIMATES.md) apply also after one more generator application for small fixed time, so the graph closure contains the semigroup applied to any cylinder function for that time. The semigroup contracts in graph norm and commutes with the generator on its domain, hence this holds at every time by iteration. Laplace integration then gives the resolvents of all cylinder functions in this graph closure, which are graph-dense by $L^2$ density of the input class. Strong continuity follows first on cylinders and then by contraction.

To spell out the additive bound, for $s>0$ take $h=(s^{-1}-L)^{-1}F$. Then (S10) yields
$$
         s^{-1}\|h\|_2^2+\mathcal E(h)\le C q \sqrt{\mathcal E(h)},
         \qquad \mathcal E(h)\le C q^2,\quad \|h\|_2^2\le Csq^2 .
$$
The Dynkin martingale $h(Y(s))-h(Y(0))-\int_0^s Lh(Y(r))\,dr$ has second moment $2s\mathcal E(h)$, first for cylinder functions by the squared jumps and then by graph approximation and stationarity. Therefore
$$
                   E\left(\int_0^s F(Y(r))\,dr\right)^2\le Csq^2,     \tag{S11}
$$
by writing $F=s^{-1}h-Lh$ and bounding the two endpoint terms and the time average of $h$ in $L^2$. This is a finite-time resolvent argument, not a reversible Green–Kubo identity.

## 5. The process limit

Use the corrected position $Z=X-pY_1/2$. Its exact drift and its martingale's instantaneous predictable bracket are
$$
 \begin{split}
 b_Z&=q^2-\tfrac12 p^2Y_1Y_2,\\
 a_Z&=q(1-\tfrac p2+\tfrac p2 Y_1)^2+
          pY_1(1-\tfrac p2+\tfrac p2 Y_2)^2+
                    \tfrac{p^2}4(q(1-Y_1)+pY_1)\\
    &=\tfrac12(q+Y_1)+O(q^2+qY_1+Y_1Y_2).
 \end{split}                                                       \tag{S12}
$$
These follow by considering advance, retreat and refresh of site 1; all other jumps leave $Z$ unchanged. All integrals below are in the original time units, through $s=t/q^3$ for fixed $t$. From the generator equation for $Y_1$ and stationarity,
$$
                q^2\int_0^s Y_1\,dr\ \longrightarrow\ t
                       \quad\text{in probability}.
$$
Indeed the endpoint difference is bounded, the term $\int Y_1Y_2$ has expectation $O(sq^2)$ and the bounded-jump martingale has second moment $O(sq)$ since the mean rate of changes of $Y_1$ is $O(q)$. Also
$$
                  q\int_0^s Y_1Y_2\,dr\ \longrightarrow\ t .
$$
To see this subtract $q^2\int_0^s Y_1\,dr$, leaving $q\int_0^s (F+G)\,dr$, which tends to zero by (S9) and (S11). These nondecreasing integrated processes converge uniformly in probability on compact time intervals by a finite grid and continuity of the limits. Thus the rescaled drift of $Z$ tends to $t/2$ and its rescaled martingale bracket tends to $t$ by (S12). The rescaled jumps are bounded by $Cq$; the martingale functional CLT gives (S2) since the rescaled position correction is uniformly $O(q)$.
