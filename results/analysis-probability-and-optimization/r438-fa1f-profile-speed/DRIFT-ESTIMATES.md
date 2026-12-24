# Drift and gap estimates used by the finite-interval profiles

## 1. Model and finite propagation

Fix $0<q<1$, $p=1-q$. On $\mathbb Z$, write **one** for an infection (vacancy in the usual convention) and **zero** for a healthy site. At independent rate-one rings, refresh a site from $\mathrm{Bernoulli}(q)$ if **at least one** of its two neighbors is infected. There is no factor of two for two infected neighbors. Write $\pi$ for the product of these Bernoulli laws, including on subsets, and $\eta(t)$ for the process. Call a set empty if it contains no infections.

We use the ordinary graphical construction with independent marked Poisson clocks. For ordered rings at $j$ prescribed consecutive sites in a time interval of duration $s$ the probability is at most $s^j/j!$, by counting such tuples. In one dimension, influence across $j$ sites requires just such an ordered sequence in the direction of propagation (take successive first crossings). This finite propagation estimate justifies the infinite-volume construction by local limits and all fixed-time couplings below. Constants in the proof may depend on $q$.

## 2. A uniform positive front displacement

Start with a rightmost infection $X(0)$, with any configuration to its left. The rightmost infection $X(t)$ moves right at rate $q$ and left at rate $pY_1$, where
$$
                 Y_i=\eta_{X-i},\qquad i\ge1,\qquad Y_0=1 .
$$
In particular its jump count is dominated by a rate-one Poisson count; the last infection cannot disappear. We will show there are $T,d>0$ such that
$$
             \inf_{Y(0)}\mathbb E[X(T)-X(0)]\ge d .                    \tag{2}
$$
Reflection gives the counterpart for leftmost infections.

The autonomous tail $Y$ has refresh generator at each $i\ge1$ with constraint $C_i=\mathbf1_{\{Y_{i-1}+Y_{i+1}>0\}}$, together with transitions
$$
 Y\mapsto PY=(1,Y_1,Y_2,\ldots)\ \text{ at rate }q,\qquad
 Y\mapsto SY=(Y_2,Y_3,\ldots)\ \text{ at rate }pY_1 .
$$
This is Feller on the compact binary product space, by finite propagation between the finitely many potential shifts on bounded time intervals. We write $L$ for its generator. A probability annihilating $Lf$ on cylinder functions is invariant. Indeed if $f$ uses the first $m$ coordinates, $Lf$ uses at most the first $m+1$ and has sup norm at most $2(m+1)\|f\|_\infty$. Iterating Dynkin's formula, the order-$k$ remainder after terms through $k-1$ is bounded by $\|f\|_\infty (2s)^k {m+k\choose k}$ at time $s$. Integrate and take $k\to\infty$ for $s<1/2$, then iterate in time.

Let $\mu$ be any invariant probability for $Y$, writing $\mu(w)$ for a prefix probability, and $E$ for its expectation. Every prefix has positive probability: with shifts suppressed on a fixed interval, first set its sites to one from index one upwards, then prescribe the pattern in reverse order. Such ordered rings, marks and absence of extra prefix rings have uniformly positive probability. Set
$$
 f_n(w)=\mu(w)/\pi(w),\quad f_0=1,\quad
 d_n=\log f_n(Y_{1:n})-\log f_{n-1}(Y_{1:n-1}),\quad
 v_\mu=q-p E Y_1,\quad a_0=-\log p .
$$

### 2.1. Entropy balance with a moving boundary

Let $\theta_i^n$ be the conditional probability of $Y_i=1$ given the other sites in $1,\ldots,n$. Write $\ell(u)=\log(up/((1-u)q))$. In $E L\log f_n=0$ the refresh contributions at $i<n$ are $-I_i(n)$ with
$$
 I_i(n)=E[C_i(\theta_i^n-q)\ell(\theta_i^n)]\ge0 .
$$
They increase weakly with $n>i$ by conditional Jensen: $(u-q)\ell(u)$ is the sum of the two Bernoulli relative entropies between $u$ and $q$, is convex, and dominates $c(u-q)^2$. The remaining boundary refresh is
$$
 B_n=E[C_n(q-\theta_n^{n+1})\ell(\theta_n^n)] .
$$
This is uniformly bounded above. Indeed on $\theta=\theta_n^n$ within $\epsilon$ of zero or one, $\epsilon<\min(q,p)/2$, the conditional positive contribution given the first $n-1$ sites is at most $C\epsilon(1+|\log\epsilon|)$: near zero use $E[\theta_n^{n+1}\mid Y_{1:n-1}]=\theta$, and near one use the complementary probability. Away from the endpoints the log odds are bounded.

The shifts contribute
$$
   -J_n+a_0v_\mu-q E d_n+p E[Y_1 d_n(SY)],\qquad
 J_n=\sum_{|w|=n-1}(q\mu(w)-p\mu(1,w))
                   \log\frac{q\mu(w)}{p\mu(1,w)} .
$$
Here $d_n(SY)$ is evaluated using the same densities $f_n$. In fact the common comparison in the push and reverse shift is between $f_n(1,w)$ and $f_{n-1}(w)$; their log ratio is $-\log(q\mu(w)/(p\mu(1,w)))+a_0$. The extra terms respectively remove the last old coordinate and add a last new one. $J_n$ is nonnegative and nondecreasing by the log-sum inequality. Also
$$
                 E[Y_1d_n(SY)]\le E[Y_1 d_{n+1}] .
$$
Conditional on $Y_{1:n}$, the expected log probability assigned to $Y_{n+1}$ by the predictor based on the shifted prefix cannot exceed that assigned by its true conditional law; the $\pi$ term cancels. Thus
$$
 \sum_{i<n}I_i(n)+J_n
 \ \le\ B_n+a_0v_\mu-q E d_n+p E[Y_1d_{n+1}] .                     \tag{3}
$$
The last two expectations without their coefficients are nonnegative and bounded by $\max(-\log q,-\log p)$ by conditioning on all but the last coordinate. It follows that $\sum_{i\ge1}I_i(\infty)<\infty$. In particular $I_n(n+1)\to0$. The part of $B_n$ with $\epsilon\le\theta_n^n\le1-\epsilon$ now tends to zero by Cauchy–Schwarz, and the preceding endpoint estimate gives $\limsup B_n\le0$.

The left side of (3) increases to a **strictly positive** quantity. Otherwise every interior dissipation vanishes, and any fixed prefix of length $m$ has the product law. Indeed, use $I_i(m+1)=0$ for $i\le m$, conditioning also on site $m+1$: the legal single-site probability ratios are the Bernoulli ratios, and with $Y_0=1$ the legal transitions connect every prefix pattern. But for product $\mu$, $J_1=(q-pq)\log(1/p)>0$.

### 2.2. Entropy at the remote end

We claim that for $H=1$ and $H=Y_1$,
$$
            E[H d_n]=a_0 E[H(1-Y_n/q)]+o(1).                         \tag{4}
$$
To see this, fix $m\ge2$ and consider the conditional distribution $\nu$ of the last $m$ sites of $1,\ldots,n$ given all earlier sites of that prefix. On these $m$ sites use only **internal** neighbors in the constraints $C_i^{\rm int}$. Then
$$
 E\sum_{i=n-m+1}^n C_i^{\rm int}(\theta_i^n-q)^2
                   \le C\sum_{i=n-m+1}^n I_i(n+1)\longrightarrow0
$$
by conditional Jensen, including for $i=n$. The conditional value of the sum in expectation is a continuous nonnegative function of $\nu$ on the finite simplex: a conditioning event of probability zero contributes zero, by boundedness of the squared error. Its zero set consists exactly of the mixtures of the all-zero point mass and $\pi_m$ conditioned to have at least one infection. Indeed, every legal flip has Bernoulli probability ratios by the conditional equations, including simultaneous zero masses, and the nonempty class is connected by filling from any infection and reversing such paths. By compactness the mean TV distance of $\nu$ to this zero set tends to zero.

Write $A$ for the event that the $m-1$ sites immediately before $n$ are not empty. Thus $E[\mathbf1_A|\theta_n^n-q|]\to0$, since its conditional version given the earlier prefix is continuous in $\nu$ and vanishes on the stated mixtures (sum the absolute joint probability errors over the nonempty patterns). Similarly
$$
          E[\mathbf1_{A^c}\theta_n^n]\le q p^{m-1}/(1-p^m)+o(1).
$$
Taking $n\to\infty$ then $m\to\infty$, the distance of $\theta_n^n$ to $\{0,q\}$ tends to zero in mean. The conditional expectation of $d_n$ given $Y_{1:n-1}$ is the continuous Bernoulli relative entropy $D(\theta_n^n\|q)$, which agrees with $a_0(1-u/q)$ at $u=0,q$. This proves (4).

### 2.3. Spatial averages under an extremal front law

Suppose $\mu$ is extremal among invariant probabilities. For $A_n=n^{-1}\sum_{i=1}^n Y_i$, every subsequential weak limit of the measures $A_n\,d\mu$ is $\alpha\mu$ with $0\le\alpha\le1$. To verify this, for a fixed cylinder function $f$,
$$
                0=E L(A_n f)=E[A_n Lf]+E[f L A_n]+O_f(1/n).
$$
The cross term only involves finitely many bulk sites and the shifts, each changing $A_n$ by at most $1/n$. In $E[f L A_n]$ the shifts again cost $O_f(1/n)$. For each bulk site beyond the support of $f$, $|E[f C_i(q-Y_i)]|\le C\|f\|_\infty\sqrt{I_i(i+1)}$ by conditioning; the average tends to zero. Thus any limit is invariant by the cylinder test and dominated by $\mu$, proving the assertion by extremality.

Take Cesàro averages of (3) up to $n$ along such a subsequence. By (4) (the one-index change in a bounded Cesàro average is immaterial) the limiting upper bound for the right side is
$$
 a_0\{v_\mu-q(1-\alpha/q)+p(E Y_1)(1-\alpha/q)\}
                       =a_0\,\alpha v_\mu/q .
$$
Strict positivity of the left side forces $v_\mu>0$. On the compact convex set of invariant laws the continuous affine functional $v_\mu$ attains its minimum at an extreme point, hence that minimum is positive. The same is then true, with half this bound, for the mean drift averaged over any sufficiently long time **uniformly over all initial tails**. Otherwise, occupation measures averaged in expectation over diverging times would have an invariant weak limit violating the minimum, by compactness and the Feller property. Integrating the front jump rates proves (2).

## 3. Empty runs and simultaneous drift

A gap is a maximal nonempty interval of healthy sites, with its adjacent infections called endpoints. There can be half-infinite gaps with one endpoint. We work with at least one infection. Infections cannot disappear altogether: for instance follow one of them, transferring to an infected neighbor whenever the one followed heals, a rate-bounded path. A gap can be born with length one, move at its ends by single steps, or die upon closing. It can neither split nor merge: infection of a healthy site requires an infected neighbor, and an infection between two healthy sites cannot heal. Hence gaps may be labeled from birth or time zero until death. This includes half-lines, which remain half-lines on bounded time intervals. These local descriptions are valid also for infinitely many gaps: endpoint motions have bounded rates and a gap at any later time can be traced back by successive boundary changes, with no infinite chronological path on a bounded time interval.

For a finite gap $g$ let $\ell_g$ be its length and $L_g,R_g$ its infected left and right endpoints. Over one duration $T$ as in (2), write $\Delta$ for final minus initial, when the gap survives. We prove that there are an integer $R$, constants $a,b>0$ and $0<\rho<1$ for which, conditional on any starting configuration and for every finite list $G$ of distinct finite gaps initially of length at least $R$,
$$
 \mathbb E\left[\mathbf1_{\rm all\ survive}
        \exp\left(\sum_{g\in G}(a\Delta\ell_g+b|\Delta L_g|)\right)\right]
                      \le \rho^{|G|}.                              \tag{5}
$$
For a single such gap, including a half-line when the indicated endpoint exists, we also have
$$
 \mathbb E[\mathbf1_{\rm survive} e^{-a\Delta L_g}]\le\rho,\qquad
 \mathbb E[\mathbf1_{\rm survive} e^{a\Delta R_g}]\le\rho .            \tag{6}
$$
Finally for the distance $D_x(s)$ of $x$ from the nearest infection at time $s$,
$$
          \sup_{s\ge0}\mathbb E e^{aD_x(s)}\le C(1+e^{a D_x(0)}) .    \tag{7}
$$

Here are the details of the uniformity in (5). For any subset $S$ of tracked gaps, let $N_g$ count moves of the gap until time $T$ or death, including its final closing move. Then for fixed $h>0$
$$
                   \mathbb E e^{h\sum_{g\in S}N_g}
                                  \le \exp(C_{h,T}|S|).
$$
The combined rate of relevant rings is at most $4|S|$ (each endpoint and its adjacent inside site), with bounded multiplicity per ring. This gives the estimate by Poisson domination.

Take a large integer $M$ and put $R=20M$. Around each initial endpoint $e$ use the fixed neighborhood $[e-4M,e+4M]$. Call a gap bad if any of its neighborhoods has an ordered sequence of rings on $M$ consecutive sites in either direction during the step. Its probability is at most
$$
                  \epsilon_M=C M T^M/M! .
$$
Off this event each endpoint stays within $M$ of its start and agrees throughout with the front started from the same initial configuration on its *outer* side and all healthy sites inward beyond the endpoint. In fact a first displacement of $M$ would require ordered successive boundary crossings. Both ends thus stay apart, and outside influence cannot reach their working neighborhoods by the same ordered-ring test. In particular these motions off the bad event are functions of the stated local clocks and the starting configuration only.

Fix a sufficiently small $\xi>0$. Define $Z_g$ to be $\Delta\ell_g+\xi|\Delta L_g|$ on the good event and zero on the bad event. Then $|Z_g|\le CM$ and $\mathbb E Z_g\le-d'$ for a fixed $d'>0$ and large $M$. Indeed, in the two single-front comparisons the expected inward movements are at least $d$ each, their absolute first and second moments uniformly bounded by Poisson domination; restriction to the good event costs $O_T(\sqrt{\epsilon_M})$. No independence of the two comparison fronts is required. The same bounds hold for either single signed increment in (6) with the same truncation. Put $a=\kappa/M^2$ for a sufficiently small fixed $\kappa>0$, $b=a\xi$. Taylor's bound gives
$$
                  \mathbb E e^{4a Z_g}\le e^{-2ad'}
$$
after decreasing $\kappa$ if necessary. Color the gaps in the given list alternately in their spatial order. Neighborhoods of like-colored gaps are disjoint, since there is an entire intervening long gap. Thus by Cauchy–Schwarz
$$
             \mathbb E e^{2a\sum_G Z_g}\le e^{-ad'|G|} .
$$
To bound the missing increments, write $F_g$ for the bad event. For $S\subseteq G$, $\mathbb P(\bigcap_{g\in S}F_g)\le\epsilon_M^{|S|/2}$ using the larger color class. Expanding the product of $1+\mathbf1_{F_g}(e^{C a N_g}-1)$ and using Cauchy–Schwarz and the move-count bound shows
$$
 \mathbb E e^{C a\sum_G \mathbf1_{F_g} N_g}
                       \le(1+C_T\epsilon_M^{1/4})^{|G|}
$$
for each fixed $C$ (the constant may depend on it). The absolute cost on a bad gap when it survives is bounded by $C a N_g$. One more Cauchy–Schwarz proves (5) since $\epsilon_M^{1/4}=o(a)$; the single endpoint proof is identical.

If $D_x(0)\ge R$, a closest endpoint bounds a gap of length at least $R$. On the good event, $D_x(T)-D_x(0)$ is at most minus its inward advance, since that endpoint does not cross $x$. On a failure the positive increment is bounded by the number of transfers of an infection followed from the initial nearest one as described above, with rate at most one. Thus the same proof gives $\mathbb E e^{aD_x(T)}\le \rho e^{a D_x(0)}$ in this case, enlarging $\rho<1$ if needed. When $D_x(0)<R$ the transfer bound gives a constant. Iteration and a last step of duration at most $T$ prove (7).
