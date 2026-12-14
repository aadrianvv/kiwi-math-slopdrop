# Full support of exceptional local time and a uniform hitting comparison

Research companion to [LOCAL-TIME](PROOF.md) and [CLUSTERING](../r416-percolation-spectral-clustering/PROOF.md). This concerns [Hammond–Pete–Schramm (HPS), Conjecture 2.5](https://arxiv.org/pdf/1208.3826#page=14). It does not assert a pure-power prefactor or identify a Hausdorff gauge.

## 1. Result

In either lattice model of LOCAL-TIME, let $E$ be the times when zero belongs to an infinite open cluster and $\mu$ the HPS local time. Write $B_R,D_R$ for the balls and finite bit sets of LOCAL-TIME §2 (in particular use **axis squares** on square bonds). Denote by $A_R$ connection from zero to layer $R$ of $B_R$. For $T_\lambda$ an independent exponential of rate $\lambda$ put
$$
 \begin{split}
       c_\lambda(R)&=\mathbb P(\exists\,s\in[0,T_\lambda]: A_R(\omega_s)),\\
       c_\lambda(\infty)&=\mathbb P(E\cap[0,T_\lambda]\ne\varnothing),\\
       c_\lambda^\mu&=\mathbb P(\mu[0,T_\lambda]>0).
 \end{split}
$$

**Theorem.** Almost surely $\operatorname{supp}\mu=E$. Moreover, writing $r=r_{1/\lambda}$ for the sensitivity scale of LOCAL-TIME,
$$
 c_\lambda^\mu=c_\lambda(\infty),\qquad
 \lim_{K\to\infty}\ \sup_{\lambda\ge1,\ R\ge Kr}
       \left(\frac{c_\lambda(R)}{c_\lambda(\infty)}-1\right)=0 .    \tag{1}
$$
The equality is valid for all $\lambda>0$.

HPS proved that the support is contained in $E$ and obtained a positive conditional probability bound in Lemma 2.6. What we need is to lose arbitrarily little in moving a **hitting distribution** to laws with densities relative to the IIC. The proof uses the energy of the stationary dynamics, not just ordinary weak approximation.

We use the estimates and notation of LOCAL-TIME §§2–3. In particular, for $1\le u\le v$,
$$
      \pi(u,v)\gtrsim(u/v)^A,\quad
      (v/u)^B\lesssim m(v)/m(u)\lesssim(v/u)^2,\quad
      0<A<B,\qquad \gamma=A/B<1,                                  \tag{2}
$$
where $\pi$ is a one-arm comparison weight and $m(v)=v^2 a(v)$ for the four-arm weight $a$. The process has stationary product law $P$, noise semigroup $P_s$ with retention $e^{-s}$, and generator $\mathcal L$ (rate-one independent resampling). We take $\lambda\ge1$ until the end; $m(r)\asymp\lambda$. By LOCAL-TIME (11),
$$
           c_\lambda(R)\ge c_\lambda(\infty)\gtrsim\pi(r)           \tag{3}
$$
by requiring $T_\lambda\ge1/\lambda$.

## 2. Energy and soft killing

For a finite signed measure $\sigma$ on configurations write $\widehat\sigma(S)=\int\chi_S\,d\sigma$ for its Walsh coefficients on finite bit sets. Use
$$
    C_\sigma(s)=\sum_S e^{-s|S|}\widehat\sigma(S)^2,\qquad
    \mathcal E_\lambda(\sigma)=\int_0^\infty\lambda e^{-\lambda s}
                  C_\sigma(s)\,ds
       =\sum_S\frac{\lambda}{\lambda+|S|}\widehat\sigma(S)^2 .       \tag{4}
$$
For a density $f$ we use the same notation for $f\,dP$. For cylinder densities the two expressions are $\langle f,P_s f\rangle$ and $\langle f,Q^{-1}f\rangle$ respectively, $Q=I-\mathcal L/\lambda$. Thus pointwise domination of nonnegative cylinder densities gives domination of both energies. Projecting onto any subset of bits drops coefficients and cannot raise the energies. Use the weighted Hilbert norm from (4) and its inner product throughout.

Let $h$ be the probability of hitting $A_R$ before $T_\lambda$ from a specified state of $D_R$. Then $h=1$ on $A_R$ and $Qh=0$ elsewhere by the first-step equation. With $c=c_\lambda(R)$ and $V_R$ the pivotal count,
$$
       b=Qh,\quad 0\le b\le\mathbf1_{A_R}(1+V_R/(2\lambda)),
       \quad \int b\,dP=c,\quad
       \nu=b/c,\quad \mathcal E_\lambda(\nu)=1/c=:M.               \tag{5}
$$
Indeed the only possible losses from value 1 are pivotal flips. The energy follows from $\langle b,h\rangle=c$. We view $\nu$ as a probability density on the full product space.

Write $I_*$ for the origin IIC law. If $g$ is a bounded nonnegative cylinder function of positive $I_*$-mean, then
$$
             c_\lambda^\mu\ \ge\
           \frac{(\int g\,dI_*)^2}{\mathcal E_\lambda(g I_*)}.        \tag{6}
$$
Here is a proof avoiding a trace assumption on a singular measure. Let $Z_j$ be the IIC density on $D_j$, with $j$ large enough to include $g$. Kill the process at additional rate $\beta Z_j$. The probability of this killing before $T_\lambda$ is
$$
  \mathbb E[1-e^{-\beta\int_0^{T_\lambda}Z_j(\omega_s)\,ds}]
    =1-\langle 1,(Q+\kappa Z_j)^{-1}1\rangle
    =\min_u\{\langle u,Q u\rangle+
                  \kappa\mathbb E_P[Z_j(1-u)^2]\},                \tag{7}
$$
where $\kappa=\beta/\lambda$. The inverse formula is the finite-state first-step equation for the other clock to win; the minimum follows by completing the square. Split $\mathbb E_P[gZ_j]$ using $u+(1-u)$ and apply Cauchy–Schwarz in the two summands jointly. The minimum is at least
$$
          \frac{(\int g\,dI_*)^2}
            {\mathcal E_\lambda(g Z_j)+\kappa^{-1}\int g^2\,dI_*}.
$$
The energy in the denominator increases to that in (6), since the coefficients on $D_j$ are precisely those of $g I_*$. For each deterministic horizon the local times in (7) converge in $L^2$ by HPS or LOCAL-TIME §6. Integrate by bounded convergence over the exponential horizon, then let $\beta\to\infty$, proving (6).

## 3. Good extension scales for the hitting law

Take dyadic integers $L$ in $[64r,R/64]$, denoted by $\mathcal D$, and let $n=|\mathcal D|$. Thus $n=\log_2(R/r)+O(1)$ as $R/r\to\infty$. Given the configuration $y$ on $D_L$ put
$$
                   p_L(y)=P(A_{2L}\mid y).
$$
For fixed $\varepsilon>0$ let $s_L=\varepsilon/m(L)$, and let $u_L$ be the density of the $D_L$ marginal after evolving $\nu$ for time $s_L$, extended as a cylinder density. For $d>0$ put
$$
                 U_L=u_L\mathbf1_{\{p_L\ge d\}} .
$$

**Good-scale lemma.** For every $\delta>0$ there are fixed $\varepsilon,d\in(0,1)$ such that, uniformly for $\lambda\ge1$ as $R/r\to\infty$,
$$
                  \frac1n\sum_{L\in\mathcal D}\int U_L\,dP
                                \ge 1-\delta-o(1).                 \tag{8}
$$

To prove this, start with $x\sim P$, and from the same $x$ take noisy states $y^L$ at the times $s_L$, using independent auxiliary randomness for each $L$. We will transfer rare-event bounds to starting density $\nu$ by (5). By LOCAL-TIME (6) at time 0,
$$
             \mathbb E_P b^2\lesssim\pi(R)(1+m(R)/\lambda)^2 .
$$
Consequently any event in this augmented experiment with probability on $A_R(x)$ at most $C\pi(R)e^{-a n}$ has probability under $\nu$ at most
$$
        C'\frac{\pi(R)}{\pi(r)}
                   (1+m(R)/\lambda)e^{-a n/2}=o(1)                \tag{9}
$$
for a sufficiently large fixed $a$, say $a=20$, by (2), (3). We show two such bounds.

**Small conditional continuation despite success.** Let
$G_L=\{A_{2L}(y^L),\ p_L(y^L|_{D_L})<d\}$.
For $j\ge1$ prescribed scales a factor at least 16 apart,
$$
          \mathbb P(A_R(x),\ \bigcap G_L)
                              \le C^j d^j\pi(R).                  \tag{10}
$$
Keep necessary arms of $x$ on the radial gaps outside the ranges $[L/2,4L]$, with disjoint supports by constant-factor trimming. Moving outwards, use an arm in the gap, then expose through $D_L$ in $x$ and the corresponding noisy inner bits. The as yet fresh $D_{2L}\setminus D_L$ bits in $x$ give fresh critical product bits there in $y^L$. Hence the conditional probability of $G_L$ is at most $d$. Continue to the next gap. The gap probabilities multiply to at most $C^j\pi(R)$ by quasi-multiplicativity, proving (10). This argument drops all arm requirements of $x$ in the fresh bands; it does not condition the noises on a successful outer arm. If more than $\delta n/3$ events $G_L$ occur, one of four residue classes has at least $\delta n/12$ of them. A union bound and (10) give the rare-event bound of (9) for $d$ sufficiently small.

**Loss of an arm in the short smoothing.** For $x\in A_R$, write
$F_L(x)=P_{s_L}(\mathbf1_{A_{2L}^c})(x)$. The expected number of changes gives
$$
      F_L(x)\le \tfrac12\int_0^{s_L}P_s V_{2L}(x)\,ds
             \le C\varepsilon\sum_{k\le C L}
                          (k/L)^B X_k(x),                         \tag{11}
$$
where $k$ runs over dyadic scales starting at 1. Here $Y_k$ is the local count of LOCAL-TIME §2 and
$$
                 X_k=\sup_{s\ge0}P_sY_k/m(k).
$$
One may use a single $Y_k$ for all $2L$: sufficiently far from the outer boundary use just the interior tests in that band, and add the counts for the boundedly many comparable dyadic boundary choices. Thus $X_k$ uses bits only in a fixed-factor neighborhood of its band, and has uniformly bounded moments of every fixed order. For the latter assertion use (8) of LOCAL-TIME and the following elementary maximal estimate. For a stationary reversible process the reverse martingale $\mathbb E[Y_k(\omega_0)\mid\omega_u,\ u\ge s]$ equals $P_sY_k(\omega_s)$. Conditioning it back on $\omega_0$ gives $P_{2s}Y_k(\omega_0)$. Take the supremum on any finite set of times, use conditional Jensen and Doob's inequality, then continuity for the finite local semigroup. This proves the moment assertion.

For each $k$ let $B_k$ count those $L\in\mathcal D$, $k\le CL$, for which
$$
                       X_k>\varepsilon^{-1/2}(L/k)^{B/2}.
$$
If none of these inequalities holds for a given $L$, the geometric series in (11) yields $F_L\le C'\sqrt\varepsilon$. Hence
$$
                \sum_{L\in\mathcal D}F_L
                        \le C'\sqrt\varepsilon\, n+\sum_k B_k .   \tag{12}
$$
For every fixed $b_0>0$,
$$
      \mathbb E_P[e^{b_0 B_k}-1]
               \le C_{b_0}\varepsilon\,\min(1,k/r)^2 .             \tag{13}
$$
Indeed $B_k\ge i$ requires
$X_k\ge c\varepsilon^{-1/2}(\max(1,r/k)2^{i-1})^{B/2}$
up to fixed factors, so sum the moment bound of sufficiently high order. The factor for $k<r$ is important for uniformity.

For a subfamily of well-separated $k$ and any nonnegative functions $f_k$ of their respective local fields,
$$
      \mathbb E_P[\mathbf1_{A_R}\prod_k f_k]
                          \le \pi(R) C_2^{j+1}\prod_k\mathbb E_P f_k
                                                                  \tag{14}
$$
for $j$ indices: remove their enlarged bands, impose arms of $x$ in the intervening gaps, and use independence and quasi-multiplicativity. Bands near the two endpoints cost only constant factors. Split the dyadic indices into a fixed number of residue classes with such separation. Within each class expand the exponential of the sum of $B_k$ as a product of $1+(e^{b_0 B_k}-1)$ and use (14), (13). This gives an expectation restricted to $A_R$ at most
$$
              C_2\pi(R)\exp(C_{b_0}'\varepsilon(n+1)),
$$
since $k\le C R$ and the small $k$ terms are summable. By taking $b_0$ large first, then $\varepsilon$ small, the event $\sum B_k>\delta n/3$ in (12) satisfies the rare-event bound of (9) by a union bound over classes. Also take $C'\sqrt{\varepsilon}\le\delta/3$. Combining (9)–(12), the mean loss from failures of $A_{2L}$ and from $G_L$ under the starting law $\nu$ is at most $\delta+o(1)$, as asserted.

## 4. Exterior Fourier bounds

For an inner pattern $y$ with $p_L(y)\ge d$, let $g_y$ denote the **probability law** of the exterior under $I_*$ conditional on $y$. We show this conditioning has positive probability and prove
$$
 \begin{split}
        C_{g_y}(s)&\lesssim_d 1+(s m(L))^{-\gamma}\qquad(s>0),\\
        \sum_{S\not\subset D_H} e^{-s|S|}\widehat g_y(S)^2
           &\lesssim_d (L/H)^\zeta
                      \quad(H\ge L,\ s\ge1/m(L))                   \tag{15}
 \end{split}
$$
for some fixed $\zeta>0$. The sums here use exterior bits only. Uniformity over the inner pattern is essential.

For this step alone use a distant **square tile** target: let $f_N$ be as in CLUSTERING §1, $N\gg L$. Conditioning on $f_N=1$ tends on cylinders to the same IIC. Indeed reaching a distant square rim is an exterior continuation in the sense of LOCAL-TIME §5. In the triangular drawing this is connection to an open hexagon touching the rim; in the bond drawing it is connection to a primal vertex tile touching the rim or to an open edge tile touching it. Contacts of two diagonally meeting open edge tiles are connected through the intervening primal vertex. These characterizations follow by following the tiles of a path, or stopping any successful connection at its first encounter with the rim. Thus a surrounding open circuit inside suffices for the factorization there.

With $y$ fixed, the exterior probability $p_{N,y}$ of $f_N$ is at least $c d\,\pi(L,N)$. In fact require $A_{2L}$ together with an open circuit in the ball annulus between $5L/4$ and $3L/2$ and a further open arm from just inside that annulus (but outside $B_L$) to distance $10N$. These increasing exterior requirements glue and Harris applies; use RSW and quasi-multiplicativity. Thus $I_*(y)>0$ after dividing by the unconditional probability and taking limits. The conditional densities $f_N(y,\cdot)/p_{N,y}$ converge on all finite exterior projections to $g_y$.

For the first line of (15), apply LOCAL-TIME (4) to necessary arms beyond a fixed multiple of $L$ in the two copies. After normalization this gives
$$
         C_d/\pi(L,\max(L,\min(r_s,N)))
                    \lesssim_d 1+(s m(L))^{-\gamma}
$$
using (2), where bounded changes of radii are absorbed. First take the bound for finite $N$, then pass by finite coefficient sums.

For the second line it suffices by monotonicity to take retention $z=e^{-1/m(L)}$. Then $\theta=1-z\asymp1/m(L)$ and $\ell(\theta)\asymp L$. We detail the modification of the radial calculation in CLUSTERING §§3–5. Use maximum-norm shells $D\le\|x\|_\infty<2D$ starting at a sufficiently small fixed multiple of $H$ to cover all bits outside $D_H$. We can suppose $H\ge C_3L$ with $C_3$ large, since otherwise the first line suffices. Thus all these shells have $D\ge 32L$. Only $D\le N+O(1)$ occur. Use (8) of CLUSTERING with derivative sites in boxes meeting a shell. These sites have $\|x\|_\infty\asymp D$, and the pivotal tests of that paper's (7) and (10) to a small fraction of $D$ lie wholly outside $D_L$. Their necessity does not depend on the filling $y$. As there, integrate the local interpolation and average the shifted boxes. The bound (11) there is unchanged for this $\theta$ because $1-\theta$ is bounded below and $\ell(\theta)\asymp L$. With (6), (12) there, the local costs summed over derivative sites are at most
$$
          C\,D^2 J_\theta^4(1,D)/m(L)
                        \lesssim (D/L)^2 a(L,D)^2 ,
$$
where $J_\theta^4$ is the four-arm weight in CLUSTERING §2. The additional radial tests in both copies now run from a fixed multiple of $L$ to a small fraction of $D$, and from a large multiple of $D$ to $N$, with disjoint supports. Their combined cost is $O(\pi(L,N)^2)$ since $\ell(\theta)\asymp L$. This cancels the normalization up to a factor $C_d$. The four-arm upper bound $a(L,D)\lesssim(L/D)^{1+\tau}$ from CLUSTERING (3) gives a summable bound $C_d(L/D)^{2\tau}$ on the damped hit mass in the shell. Summing, then passing to finite coefficient sums proves (15).

## 5. Averaging extensions

Make a measure $\sigma_L$ by taking $U_L\,dP$ on $D_L$ and attaching $g_y$ on the exterior given the inner pattern $y$. This is precisely a bounded cylinder density relative to $I_*$: divide $U_L$ by $Z_L$ on its support and use zero elsewhere, with $Z_L$ as in §2. Bounds for this density need not be uniform in $L$. View $U_L$ itself as extended by the independent product exterior, and put
$$
                  V_L^*=\sigma_L-U_L\,dP .
$$
Its coefficients vanish on subsets of $D_L$. Positivity and projection give
$$
            C_{U_L}(s)\le C_\nu(s+2s_L),\qquad
            \mathcal E_\lambda(U_L)\le M.                          \tag{16}
$$

For a family of exterior frequencies $S$ one can sum their contributions, each with **all** possible inner frequencies, using a pair of noisy inner configurations $y,y'$ at separation $s$. Indeed the contribution for $\sigma_L$ is
$$
       \mathbb E\left[U_L(y)U_L(y')
            \sum_S e^{-s|S|}\widehat g_y(S)\widehat g_{y'}(S)\right].
$$
This is just Parseval on the inner bits; use finite sums first. For nonempty exterior frequencies it applies also to $V_L^*$. Thus by Cauchy–Schwarz in the exterior frequencies and (15),
$$
 \begin{split}
       C_{V_L^*}(s)&\lesssim_d (1+(s m(L))^{-\gamma}) C_{U_L}(s),\\
       C_{V_L^*}^{>H}(s)&\lesssim_d (L/H)^\zeta C_{U_L}(s)
                                      \quad(s\ge1/m(L),\ H\ge L),
 \end{split}                                                       \tag{17}
$$
where the superscript retains only frequencies not contained in $D_H$.

Let
$$
          b_L'=\frac{\lambda}{m(L)} C_\nu(2\varepsilon/m(L)).
$$
The portion of the energy of $V_L^*$ at $s\le1/m(L)$ is $O_d(b_L')$ by (16)–(17), since $\gamma<1$. Crucially,
$$
                       \sum_{L\in\mathcal D} b_L'
                                         \lesssim_\varepsilon M.   \tag{18}
$$
To see this, integrate $\lambda e^{-\lambda s} C_\nu(s)$ over $[\varepsilon/m(L),2\varepsilon/m(L)]$. The exponential is bounded below there, since $m(L)\gtrsim\lambda$, and $C_\nu$ is nonincreasing. The intervals have bounded overlap by the positive growth in (2). In particular $\mathcal E_\lambda(V_L^*)\lesssim_{d,\varepsilon} M$, including the rest of the time integral by (17).

For $L\le H$ in $\mathcal D$, the inner product of $V_L^*,V_H^*$ in (4) uses only the part of $V_L^*$ outside $D_H$. By (17), Cauchy–Schwarz and the short-time bound it is at most in absolute value
$$
                   C_{d,\varepsilon} M
                       \left((L/H)^{\zeta/2}+\sqrt{b_L'/M}\right).
$$
Sum over ordered pairs and divide by $n^2$. The ratio term is $O(1/n)$ and the other $O(1/\sqrt n)$ after factoring out $C_{d,\varepsilon} M$, by (18). Thus the average of the $V_L^*$ has energy $o_{d,\varepsilon}(M)$, whereas the average of the $U_L$ has energy at most $M$ by the norm triangle inequality. In view of (8), the average of the $\sigma_L$ is a bounded cylinder density times $I_*$ with mass at least $1-\delta-o(1)$ and energy at most $(1+o(1))M$. All errors here are uniform as $R/r\to\infty$ for fixed $\delta,d,\varepsilon$.

## 6. Conclusion

By (6), (5) and this last estimate,
$$
         (1-\delta-o(1))^2\,c_\lambda(R)/(1+o(1))
             \ \le\ c_\lambda^\mu
             \ \le\ c_\lambda(\infty)\ \le\ c_\lambda(R).
$$
The middle inequality uses that the local time is supported inside $E$ (HPS, or the occupation approximation and closedness). Let $R/r\to\infty$ and then $\delta\to0$. This proves (1) for $\lambda\ge1$. In particular, for an independent exponential horizon of rate 1 there is almost surely no hit without positive local time. Integrating over this horizon implies the same for Lebesgue-almost every deterministic length. By stationarity take all rational starting points and a countable dense family of such lengths simultaneously. Any open interval meeting $E$ then contains one of these subintervals meeting $E$ and so has positive local time. This proves equality of supports and also gives the exponential-horizon equality for every rate.
