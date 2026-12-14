# Exponential relaxation from a single seed for the one-dimensional FA-1f model

Research draft. Proposed proof.

## 1. Result and scope

Fix $0<q<1$, $p=1-q$. On $\mathbb Z$, write **one** for an infection (vacancy in the usual convention) and **zero** for a healthy site. At independent rate-one rings, refresh a site from $\mathrm{Bernoulli}(q)$ if **at least one** of its two neighbors is infected. There is no factor of two for two infected neighbors. Write $\pi$ for the product of these Bernoulli laws, including on subsets, and $\eta(t)$ for the process. Call a set empty if it contains no infections.

**Theorem.** There exist $v,c,C>0$, depending only on $q$, such that whenever a deterministic initial configuration has an infection somewhere in $[-vt,vt]$,
$$
 \left\|\mathcal L(\eta(t)|_{[-vt,vt]})-\pi_{[-vt,vt]}\right\|_{\rm TV}
 \le C e^{-ct}.                                                     \tag{1}
$$
No assumption is made on the other initial sites.

This gives both [Martinelli–Shapira–Toninelli, Conjectures 1 and 2](https://arxiv.org/pdf/2510.20461#page=2) on the line. Indeed, for any initial law, add to the right of (1) the initial probability that $[-vt,vt]$ is empty. It tends to zero given almost sure existence of an infection and decays exponentially under their exponential empty-interval assumption. In particular the estimates apply to every fixed local function. The product-start question was discussed already in [Blondel–Cancrini–Martinelli–Roberto–Toninelli, p. 2](https://arxiv.org/pdf/1205.4584#page=2). The result here does not require high infection density as in the [earlier convergence work](https://arxiv.org/pdf/1609.01364#page=2), nor does it concern the related biased annihilating branching process. We make no assertion in higher dimension.

The ingredients are: a strict one-sided drift from entropy flux in the moving front frame; an exponential bound on the *fraction* of space in long empty runs; and a fixed duration entropy smoothing argument. In particular a bound on the diameter of a growing cluster, as in [Martinelli–Shapira–Toninelli, §6](https://arxiv.org/abs/2510.20461), is not used to infer either one-sided motion or internal equilibration. The front frame itself has been studied at high $q$, notably by [Blondel–Deshayes–Toninelli](https://arxiv.org/abs/1803.08761). Our first step adapts stationary entropy production (compare [Martinelli–Shapira–Toninelli, §2](https://arxiv.org/abs/2510.20461)) to a frame with both insertion and deletion of coordinates.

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

## 4. Exponentially few chances for a large fraction of holes

Observe the chain at grid times $jT$; write $j$ as a time index in this section. There is a $\delta_0>0$ such that, given $\delta>0$, for some fixed $H$ and constants $c,C>0$, the following holds. If there is an initial infection in $[-\delta_0 n,\delta_0 n]$ and $\Lambda$ is any nonempty integer interval in the same range, then
$$
 \mathbb P\left(\#\{x\in\Lambda:D_x(nT)>H\}>\delta|\Lambda|\right)
                       \le Ce^{-cn}+Ce^{-c|\Lambda|}.                \tag{8}
$$
The proof uses (5) for many gaps jointly, not independence or a bound on just the single longest run.

Call a gap long if of length at least $R$. First exclude gaps meeting $\Lambda$ at $n$ that were alive and long at every grid time $0,\ldots,n$. For an initial gap to the right of the given infection the initial left endpoint $L$ is at least $-\delta_0 n$, and it must finish at most $\delta_0 n$. By (6) its probability of doing this while remaining long at the grid times is at most $\rho^n e^{a(\delta_0 n-L)}$. Sum over possible integer $L$ and reflect for the other side. This costs $Ce^{-cn}$ on choosing $\delta_0$ so that $\rho e^{2a\delta_0}<1$. This removes half-infinite gaps as well.

Each other final long gap has a label $(j,L,l)$: $1\le j\le n$ is the beginning of its last uninterrupted string of long grid observations through $n$, and $L,l$ are its left endpoint and finite length at $j$. At time $j-1$ the same gap was short or not yet born. For prescribed new labels at a given time $j$, the conditional probability of such entries, given the full history through $j-1$, is bounded by the product of
$$
  \sigma(l)=\min\{1,\,2l\,T^r/r!\},\qquad r=\lfloor(l-R)/2\rfloor .     \tag{9}
$$
Indeed the prescribed healthy intervals must be disjoint, else the distinct labels are impossible. For each, from the preceding short interval (or its single birth site) at least $r$ consecutive sites of the prescribed interval on one side must have been reached in order by extensions. To see this even for a moving gap, the starting interval has at most $R-1$ sites, and the parts of the final interval strictly to its left and right together contain at least $l-R+1$ sites. First outward crossings of successive sites on either side are ordered even if the gap contracts in between. These rings occur within the prescribed final interval, giving (9) by a union bound and independence on disjoint intervals. No conditioning on the birth location or time is required.

Fix now any finite list of distinct labels. Track each gap from its entry, insisting it survives and remains long at all intervening grid times. At each step apply (5) to the previously active prescribed list and (9) to the new entries, using Cauchy–Schwarz to combine the two with **half** the exponents from (5). The list already active is known at the start of the step on success so far; the new ones must be distinct from these. Iterating the conditional estimates gives
$$
 \mathbb E\left[\mathbf1_{\rm success}
  \exp\sum_{(j,L,l)}
  \left(\tfrac a2(\ell(n)-l)+\tfrac b2
               \sum_{k=j}^{n-1}|L(k+1)-L(k)|\right)\right]
             \le\prod_{(j,L,l)}\sqrt{\sigma(l)}\,\rho^{(n-j)/2}.     \tag{10}
$$
Here $\ell(k),L(k)$ denote the length and left endpoint of the respective tracked gap. This estimate allows arbitrary dependencies among labels with different entry times.

If the gap meets $\Lambda$ at $n$, then $\mathrm{dist}(L,\Lambda)\le 1+\ell(n)+\sum|\Delta L|$. Choose $u>0$ with $2u\le a/2$ and $u\le b/2$. The expectation of $\exp(u\sum\ell(n))$ with the requirements in (10) and all final intersections with $\Lambda$ is therefore bounded by the product over labels of
$$
       e^u e^{al/2}\sqrt{\sigma(l)}\,\rho^{(n-j)/2}
                              e^{-u\,\mathrm{dist}(L,\Lambda)} .
$$
The sum of this expression over $j,L,l$ is at most $C(|\Lambda|+1)$, by the factorial tail. Let $\mathcal G$ consist of the final long gaps meeting $\Lambda$ which have such an entry label. For $H\ge R$ expand the product below into subsets, equivalently ordered distinct labels with a factorial divisor. Using the last bound,
$$
 \mathbb E\exp\left(\tfrac u2\sum_{g\in\mathcal G:\ell_g(n)\ge H}\ell_g(n)\right)
 \le\mathbb E\prod_{g\in\mathcal G}
     (1+\mathbf1_{\{\ell_g(n)\ge H\}}e^{u\ell_g(n)/2})
 \le \exp\left(C(|\Lambda|+1)e^{-uH/2}\right).
$$
For on the selected gaps we can trade $e^{u\ell/2}$ for $e^{u\ell}e^{-uH/2}$. Take $H$ large depending on $\delta$ and apply Markov's inequality. Outside the persistent-gap exception, every site at distance greater than $H$ is in one of the gaps counted. This proves (8).

## 5. Smoothing at fixed time

We need a density bound with arbitrarily small exponential cost per site. A relative entropy bound alone would not provide an exponentially small exceptional probability.

**Lemma.** Given $\epsilon>0$ there exists $\delta>0$ such that for every fixed $H<\infty$ there is a fixed $s_0<\infty$ with the following property. Suppose initially all but $\delta N$ sites of an interval $\Lambda$ of length $N$ have distance at most $H$ from an infection. From any such deterministic configuration, the marginal on $\Lambda$ at time $s_0$ is a sum of two nonnegative measures, one dominated by $e^{\epsilon N}\pi_\Lambda$ and the other of mass at most $Ce^{-cN}$, with constants uniform in $N$ and the starting configuration.

**Proof.** It suffices to treat large $N$ and $\delta<1$. Use independent cyclic boxes of length $M$, with $M$ a multiple of $m\ge2$, partitioning all but fewer than $M$ sites of $\Lambda$. The omitted sites are kept fixed for this comparison. Run the cyclic processes using the same site rings and marks as on the line. Let $\mathcal H(s)$ be the relative entropy of their law on the union of the full boxes against product equilibrium, and $\mathcal D(s)=-\mathcal H'(s)$ its entropy dissipation. These are ordinary finite reversible chains. For $s>0$ the density is positive on each accessible sector, with no transitions across sectors. Differentiating gives the sum over sites of the nonnegative expected conditional terms $C_i(\theta_i-q)\ell(\theta_i)$ from §2.1, now with conditioning on all other box sites; when the constraint vanishes take the term zero.

For a partition into length-$m$ blocks within the cycles, tensorization of product entropy bounds $\mathcal H$ by the sum of expected conditional block relative entropies given the sites outside each block. This follows also by the chain rule and conditioning on more sites. For each such conditional law, split according to emptiness of the block $B$. Its binary relative entropy is at most
$$
               m a_0\,\mathbb P(B\text{ empty}\mid\text{outside})
                           -\log(1-p^m).
$$
The remaining conditional relative entropy, weighted by nonemptiness, is at most $C_m$ times the block's conditional entropy dissipation using only internal neighbors. Indeed the chain on the nonempty patterns of a fixed block is finite, reversible and connected. For clarity, relative entropy of a density $h$ is bounded by its variance via $\log x\le x-1$; the finite Poincaré inequality follows by paths, and its squared edge differences are bounded by a constant times $(h'-h)(\log h'-\log h)$ since the density is bounded by the reciprocal smallest stationary atom. Reweighting by the nonempty probability gives precisely the internal dissipation times a constant, as the internal moves preserve nonemptiness. Zero masses follow by a limit or restriction to sectors. The internal contributions are bounded by the actual site contributions since the latter constraints are at least as permissive.

Average the inequality over all $m$ block offsets, cyclically in each box. This gives
$$
 \mathcal H(s)\le C_m\mathcal D(s)+
          a_0\sum_x\mathbb P(B_x\text{ empty at }s)
                         + (N/m)[-\log(1-p^m)],                    \tag{11}
$$
where $x$ runs over all full-box sites and $B_x$ is the length-$m$ cyclic interval centered at $x$ (with a fixed convention when $m$ is even). In particular each bad initial center costs only a constant, not a factor $m$.

For all $s\le s_0$ the sum in (11) divided by $N$ is at most
$$
 \delta+C(1+e^{aH})e^{-a m/3}
          +2s_0^w/w!+C(m+w)/M                                    \tag{12}
$$
for large $m$ and $M>4(m+w)$. At a good initial center on the line use (7) and the fact that an empty interval forces distance at least $m/3$. At centers away from box boundaries the cyclic coupling agrees on the whole interval unless an influence crosses a margin of width $w$, requiring ordered rings from a boundary. The remaining centers and bad initial centers have been charged directly.

Fix a small $\epsilon_0>0$. Choose $\delta$ small in terms of $\epsilon_0,q$ only, then $m$ large depending also on $H$, so the first two errors in (12) times $a_0$, and the last contribution of (11) divided by $N$, together cost at most $\epsilon_0/4$. With this fixed $m$ choose $s_0$ large enough that
$$
        e^{-s_0/C_m}\log(1/\min(p,q))<\epsilon_0/2 .
$$
Finally take $w$ and then $M$ large to make the remaining errors in (12) times $a_0$ at most $\epsilon_0/4$. Solving (11) as a differential inequality from $\mathcal H(0)\le N\log(1/\min(p,q))$ gives $\mathcal H(s_0)\le\epsilon_0 N$. This choice has no dependence of $s_0$ on $M$.

Write $Z$ for the comparison sample on all of $\Lambda$, including the fixed remainder, $W$ for the actual sample, and $h_Z$ for the density of $\mathcal L(Z)$ relative to $\pi_\Lambda$. The random variable $\log h_Z(Z)$ is a sum of independent box contributions, bounded in absolute value on their supports by a fixed constant: there are finitely many possible starts and outputs for a fixed box and time. The remainder contributes at most $M\log(1/\min(p,q))$. Its total expectation together with the full boxes is therefore at most $\epsilon_0 N+O(M)$, so by bounded independent concentration
$$
                  \mathbb P(\log h_Z(Z)>2\epsilon_0 N)\le Ce^{-cN}.
$$
For any chosen $\zeta>0$, $w$ and then $M$ above may be taken large enough that the Hamming distance of $W,Z$ exceeds $\zeta N$ only with probability $Ce^{-cN}$. Indeed failures of the ordered-ring test across either margin are bounded by $2s_0^w/w!$ per box and are independent between boxes, using only inside clocks. Charge a whole box for each such failure, otherwise at most $2w$ boundary sites, and add the remainder. The claim follows by binomial concentration.

On the joint good event the mass assigned to any pattern $y$ by $W$ is at most
$$
 e^{2\epsilon_0 N}\sum_{z:\,\mathrm{Ham}(z,y)\le\zeta N}\pi_\Lambda(z)
 \le \pi_\Lambda(y)
    \exp\{N(2\epsilon_0+h_{\rm bin}(\zeta)+\zeta|\log(q/p)|)\},
$$
where $0<\zeta<1/2$ and $h_{\rm bin}$ is binary entropy in nats. Choosing $\epsilon_0,\zeta$ sufficiently small at the outset proves the lemma.

## 6. Spectral gap and completion

We use the classical positive equilibrium spectral gap at fixed $q$. Here is a short proof of the needed estimate to make clear that no out-of-equilibrium convergence or uniform log-Sobolev inequality is assumed. On the line partition into blocks of fixed length $l$ large enough that $r=p^l$ satisfies $1-r-\sqrt r>0$. Let $E_i$ be averaging over block $i$ in the product law and $U_i$ indicate that block $i+1$ is nonempty. For a local function $f$ write $\Delta_i=E_{>i}(I-E_i)f$. By expanding in these martingale differences,
$$
 E_{>i}[U_i(I-E_i)f]=(1-r)\Delta_i-
             E_{i+1}[(1-U_i)(I-E_i)\Delta_{i+1}] .
$$
Indeed later differences disappear on integrating their last block. The norms in $L^2(\pi)$ of the left side and the final term are bounded respectively by $\sqrt{1-r}\|\sqrt{U_i}(I-E_i)f\|_2$ and $\sqrt r\|\Delta_{i+1}\|_2$. Taking the triangle inequality in the square sum over all $i$ and using orthogonality gives
$$
 (1-r-\sqrt r)^2\operatorname{Var}_\pi f
                     \le(1-r)\sum_i\pi[U_i\operatorname{Var}_i f].
$$
With all other blocks fixed, the average on blocks $i,i+1$ of $U_i\operatorname{Var}_i f$ is at most their probability of being jointly nonempty (at least one infection in the union) times the variance conditioned on that event. This is conditional total variance using the second block. Apply the fixed nonempty $2l$-interval Poincaré inequality as above with internal constraints. The probability cancels the conditioning in the energy, internal constraints are dominated by full constraints, and each site occurs in two such intervals. This proves the Poincaré inequality with constant $\gamma^{-1}<\infty$ on cylinder functions for the line generator.

Consequently for the equilibrium semigroup $P_s$ we have
$$
                  \|P_s f-\pi f\|_2\le e^{-\gamma s}\|f-\pi f\|_2 .
$$
For instance reversibility follows by finite-volume approximation, and the local functions are a generator core: iterates of the generator on an interval function grow its supporting interval by at most two sites per iteration, with each sup-norm cost at most twice the current interval length. Thus local functions form a dense set of analytic vectors for the symmetric generator, giving the core by the analytic vector theorem. Equivalently, the Taylor argument of §2 gives approximation by local functions in generator graph norm for a fixed sufficiently short time, and iteration for all times using semigroup contraction in that norm; the Poincaré inequality then holds along the evolution of local functions and integration gives the displayed estimate.

Fix a sufficiently large constant $K$ for finite propagation: discrepancies initially outside $[-Ks,Ks]$ reach $[-Ks/2,Ks/2]$ by time $s+T$ with probability at most $Ce^{-cs}$, by the ordered-ring estimate. Choose $\epsilon>0$ with $2K\epsilon<\gamma$. Take $\delta$ from §5, then $H$ from (8), then the fixed smoothing duration $s_0$. For a small constant $\alpha>0$ and large $t$, put
$$
         s=\alpha t,\qquad n=\left\lfloor(t-s-s_0)/T\right\rfloor,
         \qquad \Lambda=[-Ks,Ks]\cap\mathbb Z .
$$
Choose $\alpha$ small enough that $Ks\le\delta_0 n$ for all sufficiently large $t$, then $v>0$ with $vt\le Ks/2$. Under the hypothesis of (1), (8) applies at time $nT$ with error $Ce^{-ct}$ since both $n$ and $|\Lambda|$ grow linearly. Apply §5 conditional on the configuration then. At time $nT+s_0$ the marginal on $\Lambda$ is therefore a good measure bounded by $e^{\epsilon|\Lambda|}\pi_\Lambda$ plus a remainder of mass at most $Ce^{-ct}$.

Resample the exterior independently from $\pi$ at this time. Over the remaining time in $[s,s+T)$ this changes the final window with probability at most $Ce^{-cs}$ under the graphical coupling. After resampling the good subprobability has full density with $L^2(\pi)$ norm at most $e^{\epsilon|\Lambda|/2}$. Testing final events in the window against their centered indicators, the good part contributes at most $e^{\epsilon|\Lambda|/2-\gamma s}$ by the spectral gap, and the remainder costs at most its mass. These errors are all exponentially small in $t$. Enlarging the constant for bounded $t$ proves (1).
