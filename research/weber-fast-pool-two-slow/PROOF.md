# Threshold control for a pool of fastest processors and two further processors

**Proposed proof, unrefereed.** This concerns the common-buffer, nonpreemptive exponential model of [Weber (1993), Conjecture 1, p. 166](https://www.statslab.cam.ac.uk/~rrw1/publications/Weber%201993%20On%20a%20conjecture%20about%20assigning%20jobs%20to%20processors%20of%20different%20speeds.pdf#page=1). It is a partial result on the general conjecture, **not** a resolution for arbitrary speed lists.

## 1. Result, context and method

Let $f\ge1$ be any integer. The rates are
$$
 \underbrace{r,\ldots,r}_{f},\quad a,\quad b,\qquad r>a\ge b>0.
$$
Poisson jobs of rate $\lambda>0$ enter one queue. Service is independent exponential, with each processor handling one job at a time; jobs cannot move once assigned. Minimize the expected integral of the total population discounted at rate $\alpha>0$, or the long-run mean total population in the stable problem $\lambda<fr+a+b$ (equivalently stationary mean sojourn time by Little's law).

**Theorem.** For either criterion an optimal stationary policy fills the fastest pool whenever possible. If there are waiting jobs, it uses the fastest remaining idle processor exactly when the number waiting exceeds a finite threshold depending on which processors are busy, then reapplies the rule. In particular, the decision when both extra processors are idle is a threshold, as is each decision when just one is idle. Measured in *total population*, the cutoff for using $a$ with both idle is no higher than that for using $b$ with $a$ busy. We do not claim Weber's strengthened Conjecture 2.

The two-processor theorem is classical (Lin–Kumar, 1984). Weber already proved the fastest-available ordering. [de Véricourt–Zhou](https://faculty.washington.edu/yongpin/Note_slow_server_revision2_long.pdf#page=2) explain incompleteness of the earlier Rykov and Luh–Viniotis approaches. [Kim–Ahn–Righter (2011), §3.3, Lemma 3 and Theorem 5](https://doi.org/10.1239/jap/1308662637) give fastest-pool filling and fastest-available ordering, and prove a threshold for starting the first slower processor when **all** slower processors are idle, even with more than two such processors. Their §3.4 points out the obstruction when a slower processor is already busy; §3.5 treats two-server extensions. Their earlier two-class model with a permanent supply of secondary jobs is different. [Zhang–Cui–Li–Wang, SSRN 3306578](https://doi.org/10.2139/ssrn.3306578) already announce a three-processor threshold theorem with differing rates. [Wang–Ameen–Chen–Hong–Nichols–Zurek (2026)](https://arxiv.org/abs/2607.22580) prove the one-fast/two-identical-slow case; their invariant inequalities, notably convexity along a fixed-total slice, motivate this proof. The extension of interest here is the simultaneous policy for **all** busy sets at arbitrary fastest-pool size with two further, possibly distinct, rates. In particular the cases with exactly one of those two busy (the penalties $D,G$ below) are not the all-slower-idle result.

Two devices help with the extra heterogeneity. We continue the **discounted fixed point** from large discount, rather than requiring the entire cone to survive value iteration. For the slowest processor we propagate the **zero set** of its forced-assignment penalty by a maximum principle, not the sizes of all the penalties. The change of slope in the rate $r\min(x,f)$ requires two boundary comparisons; we obtain them from discounted hitting polynomials.

## 2. Bellman equation and the tail

Write $R=fr$, $T=R+a+b$, $\Theta=\lambda+T$, $\Gamma=\alpha+\Theta$. Uniformize using arrivals and one potential completion clock per processor, including idle ones. For clarity, use first the full state $(n,M)$ of total population and busy set. The preassignment value $\mathcal V$ minimizes the postassignment cost $\mathcal U(n,M')$ over $M'\supseteq M$, $|M'|\le n$, where
$$
 \Gamma\mathcal U(n,M)
 = n+\lambda\mathcal V(n+1,M)
 +\sum_{j\in M}\mu_j\mathcal V(n-1,M\setminus\{j\})
 +\sum_{j\notin M}\mu_j\mathcal V(n,M).
 \tag{1}
$$
Here $\mu_j$ is the rate at $j$. These equations follow by conditioning on the next tick; iteration from zero converges to the discounted optimum since the population after $k$ ticks is at most $n+k$, with geometric discount $\Theta/\Gamma$ per tick. In particular the values are continuous in $\alpha>0$ at fixed states (uniform tail on compact discount intervals). The minimizers are valid also for the original event model: after a minimizing set is chosen, further assignments cannot improve its postassignment cost, so a stationary selector can stay put at phantom ticks. Later we choose just such a selector. Even allowing assignments at other times does not improve the lower bound: the post-wait inequality in (1) and nondecrease of $\mathcal V$ at assignments give the usual discounted generator verification up to any deterministic time. The terminal expectation tends to zero by the linear growth bound and the Poisson arrival bound.

The value is nondecreasing in the mandatory busy set at fixed $n$, and in $n$ at fixed set. Indeed one can delete a waiting job in the larger system and simulate its policy including a virtual service for that job, leaving its server unused during that service. The deletion saves at least $1/(\alpha+r)$ in expected discounted cost, since the deleted job cannot finish faster in distribution than immediate service at rate $r$. Likewise deleting a specified initially busy job saves at least its own immediate discounted service cost, also deleting the corresponding busy constraint. These simulation arguments may use independent randomization, which cannot improve the Bellman minimum.

For completeness, the ordering property follows by iteration. If $i$ is at least as fast as $j$, replacing mandatory $j$ by $i$ with both exterior to a fixed set $M$ cannot increase cost. In the comparison for (1) all other clocks preserve the induction order; pair the two rates up to the slower rate (a simultaneous release comparison plus an idle comparison), and use monotonicity in population and busy set for the leftover rate. Minimization preserves the ordering by the same replacement, or keeping both if both are used. Monotonicities for finite iteration follow as well by deletion. A fastest processor $i$ can always be filled when free and $n>|M|$: induct on the identity $\mathcal V(n,M+i)=\mathcal V(n,M)$ in that range, starting from zero. In (1) all terms except the $i$ term agree by the previous identity and the $i$ term favors filling. The ordering property allows a fastest-first minimizing prefix, proving the identity. Here and below $+i$ means adjoining an element.

We will use eventual strict filling, uniformly for $\alpha$ in a compact positive interval, and uniformly down to zero if $\lambda<T$. First, differences of $\mathcal V$ between states with $n\le f+2$ are bounded uniformly in the stated ranges. For positive compact intervals this follows by ignoring service. For $\lambda<T$, compare to the empty state, which is cheapest by deletion. Fill work-conservingly to empty and then use the optimal policy. From a bounded set the expected undiscounted area to empty is finite: outside $n\le f+2$ the work-conserving population has constant negative drift, and the quadratic drift bounds the expected area to the bounded set. From there a bounded run of successful departures without arrivals clears with uniformly positive probability, and failed bounded attempts restart after a return from bounded height. This proves the bound.

Now compare waiting through the first tick in $(n,M)$ with starting a given idle processor $i$ immediately, for $n>f+2$. Simulate the waiting policy, which is optimal from the next tick on. Until the simulated policy fills $i$ (the systems then coincide), or the $i$ clock rings, duplicate all other starts: there is room to do so while the population exceeds the processor count. Until resolution both systems have the same population. An $i$ tick while still unmatched leaves the immediate-start system one job smaller with identical busy set, and from then on we can use optimal policies. In particular an $i$ tick first gives discounted saving at least $\mu_i/(\Gamma(\alpha+r))$ in expectation counting that event alone. If still unmatched upon first reaching population $f+2$, stop the comparison there and incur at worst the bounded difference above. This exceptional event has probability at most $(1-\mu_i/\Theta)^{n-f-2}$ because no $i$ tick has occurred. Consequently waiting is strictly suboptimal whenever there is a free processor and $n$ is sufficiently large, uniformly as asserted. Applying this to any unfilled postassignment set forces **all** processors to be busy at such populations.

Write $W(n)$ for this common preassignment value at large $n$. There
$$
 \Gamma W(n)=n+\lambda W(n+1)+T W(n-1),\qquad
 W(n)=n/\alpha+(\lambda-T)/\alpha^2+c\,\theta^n
 \tag{2}
$$
with $\theta\in(0,1)$ the small root of $\lambda z^2-\Gamma z+T=0$; linear growth excludes the other root. Here $c>0$ since the population path dominates initial population plus arrivals minus **all** potential completions and strictly exceeds it with positive probability (a long run of service ticks). Thus $W$ is strictly convex on its tail.

## 3. Compressed notation and the closed conditions

Index the further processors by $1,2$ of rates $a,b$, and use the labels $0,1,2,3$ for their busy sets $\varnothing,\{1\},\{2\},\{1,2\}$ respectively. For set $S$, write $x=n-|S|$ for the number not at those processors. The fastest pool is filled to $\min(x,f)$. Use $V_S(x)$ for preassignment and $U_S(x)$ for waiting after this filling. Deletion and fastest filling justify the same lower bounds on marginal costs here. In particular
$$
 X_S(x)=\Delta V_S(x)\ge\beta_r,\qquad
 Y(x)=V_1(x)-V_0(x)\ge\beta_a,\qquad
 \beta_c=1/(\alpha+c),
$$
where $\Delta$ is forward difference in $x$. For $X$ below capacity one deletes a fastest job or considers that job initially unassigned and fills the pool. Also $d(x)=V_2(x)-V_1(x)\ge0$ by ordering. Write $h(x)=r\min(x,f)$. Equation (1) becomes
$$
 \Gamma U_S(x)=x+|S|+\lambda V_S(x+1)+h(x)V_S(x-1)
 +(R-h(x))V_S(x)+\sum_{i=1,2}\mu_i V_{S\setminus\{i\}}(x).
 \tag{3}
$$
Zero-coefficient terms at $x=0$ are omitted. For $x\le f$, $V_S(x)=U_S(x)$; otherwise minimize over further feasible starts from the queue. Starting one extra processor decreases $x$ by one. Starting from $0$ one only needs the prefixes $0,1,3$.

Put
$$
\begin{aligned}
 A(x)&=V_1(x)-V_0(x+1),&
 G(x)&=V_3(x)-V_1(x+1),\\
 D(x)&=V_3(x)-V_2(x+1),&
 E(x)&=V_2(x)-V_0(x+1)=A(x)+d(x),\\
 C(x)&=V_0(x)+V_3(x)-V_1(x)-V_2(x),&
 H(x)&=V_0(x+2)+V_3(x)-2V_1(x+1)=G(x)-A(x+1).
\end{aligned}
\tag{4}
$$
The first four quantities are nonnegative by forced-assignment comparison. For $x<f$ the comparison means replacing a fastest start by a slower one. These four costs are **strictly** positive there: use (1) to swap that initially busy slower job for an idle fastest processor, with no additional starts possible because all jobs are in service. The excess rate gives strictness by the population deletion bound. For any expression in $V$ a hat denotes the same expression in $U$.

Our closed conditions are
$$
\begin{array}{ll}
 \Delta X_S\ge0,\qquad X_{S+i}-X_S\ge0\ (i\notin S),\qquad C\ge0 & (x\ge0),\\
 K_A(x)=A(x)-A(x+1)=X_0(x+1)-X_1(x)\ge0,\\
 K_D(x)=D(x)-D(x+1)=X_2(x+1)-X_3(x)\ge0 & (x\ge f-1\text{ for both}),\\
 H(x)\ge0 &(x\ge f).
\end{array}
\tag{5}
$$
Here and throughout, an inequality between functions without arguments is pointwise on the indicated range. We will show (5) is open as a condition on $\alpha>0$, and nonempty. The tail (2) makes the local openness checks finite.

First suppose (5) holds. If $G(j)=0$ for some $j\ge f$, then $A(j+1)=0$, hence $A(x)=0$ for $x\ge j+1$. We claim
$$
 G(x)=0,\quad \widehat G(x)<0\qquad (x>j).
 \tag{6}
$$
In fact $G(x)=(\widehat G(x))_+$ for $x\ge f$, and subtracting (3) gives
$$
 \Gamma\widehat G(x)=\lambda G(x+1)+R G(x-1)+a E(x)-b X_1(x)\qquad (x\ge f).
$$
For $x>j$, $E(x)=d(x)=G(x-1)-D(x-1)\le G(x-1)$. A positive maximum of $G$ beyond $j$ contradicts the equation since $\Gamma>\lambda+R+a$; the tail is zero. Substitution gives the strict part of (6).

Thus each of $A,G,D$ is positive up to a cutoff and zero thereafter. If $A(x)=0$ with $x\ge f$, the first optional start of processor 1 in state $(x+1,0)$ attains the minimum (reoptimize after it), and analogously for $G,D$ with the other processor already busy. This gives a consistent sequential policy. From any fixed busy set, the chosen final set is nested as the total population increases: use the maximal minimizing prefix, and note $G(x)=0$ implies $A(x+1)=0$ at the same total. This establishes the claimed threshold structure assuming (5).

## 4. Strict population and occupancy inequalities

Assume (5). For $x\ge f$ the following differences are strictly positive:
$$
 \widehat K_A(x)>0,\qquad \widehat K_D(x)>0
 \tag{7}
$$
once $\Delta X_0(x),\Delta X_2(x)>0$. Indeed subtract (3), obtaining
$$
\begin{aligned}
 \Gamma\widehat A(x)&=\lambda A(x+1)+R A(x-1)+b A(x)-a X_0(x),\\
 \Gamma\widehat D(x)&=\lambda D(x+1)+R D(x-1)+b A(x)-a X_2(x).
\end{aligned}
\tag{8}
$$
Taking the difference between $x$ and $x+1$ proves nonnegativity immediately, strictness under the stated extra inequalities. We use only nonnegativity in the next argument.

We show the first line of (5) is strict. For (3) one has
$$
 \Gamma\widehat X_S(x)=1+\lambda X_S(x+1)+h(x)X_S(x-1)
 +(R-h(x+1))X_S(x)+\sum_i\mu_i X_{S\setminus\{i\}}(x).
 \tag{9}
$$
This preserves the comparisons $X_{S+i}\ge X_S$. Differencing once more preserves $\Delta X_S\ge0$: the fastest terms are
$$
 h(x)\Delta X_S(x-1)+(R-h(x+2))\Delta X_S(x)
 +(2h(x+1)-h(x)-h(x+2))X_S(x).
$$
For $\widehat C$ the two slow completion terms cancel and the other terms give $\lambda C(x+1)+h(x)C(x-1)+(R-h(x))C(x)$ after multiplication by $\Gamma$. All these hatted inequalities are strict if their unhatted counterparts one step higher are strict.

For precision about the minimization, prove strictness by descending induction on the *smallest total* $n$ of an inequality. At large totals it follows from (2); at step $n$ all the hatted first-line inequalities with smallest total $n$ are therefore strict by the arrival term. In the checks below each state is denoted by its busy set and its **total**, with the latter displayed as a subscript: e.g. $U_{1;n}=U_1(n-1)$ and $U_{3;n}=U_3(n-2)$.

* To check convexity in total for a fixed initial set $S$, choose minimizing sets for the endpoints $n,n+2$ as in §3. They are nested. If equal, use hatted convexity; if they differ by one start, use the appropriate hatted comparison $X_{S'+i}>X_{S'}$ with $S'$ the lower endpoint's final set. Both middle $U$ values upper bound the middle $V$, even if the post-start middle set would take a job from the fastest pool: the corresponding states have nonnegative $x$, and starts may be forced before fastest filling, as detailed below. If the endpoints differ by two starts, use $\widehat C>0$ and $\widehat d\ge0$ to bound
$$
 U_{0;n}+U_{3;n+2}>2U_{1;n+1}.
$$
Here $\widehat d\ge0$ follows from (3) or the ordering comparison. All alternatives give strict convexity for $V$.
* To prove $X_{S+i}>X_S$, the endpoints are $S;n$ and $S+i;n+2$, and the required right side is $V_{S;n+1}+V_{S+i;n+1}$. If $S$ is a singleton, the lower endpoint either stays there or fills both. Use the corresponding hatted $X$ comparison or convexity of $U_3$. For $S=0$, if the lower endpoint stays at $0$, use the hatted $X$ comparison if the upper stays at $i$; otherwise use $\widehat C>0$ (the other singleton is an available upper bound for $V_{0;n+1}$, as above). If the lower endpoint starts both, $V_{0;n}=V_{i;n}$ and strict convexity for $V_i$ just proved suffices. If the lower starts just $1$, use the hatted $X$ comparison between $1,3$ when the upper starts both (bound $V_{i;n+1}$ by $U_{3;n+1}$), and convexity for $U_1$ when the upper stays at $1$. The remaining possibility is that the upper stays at $2$. Here $n\ge f+1$, so
$$
 \widehat X_2(n)>\widehat X_0(n)\ge\widehat X_1(n-1)
$$
by the hatted first-line comparison and (8), as required.
* For $C(x)>0$, if $V_0(x)=U_0(x)$ use $\widehat C(x)>0$. If $V_0(x)=U_1(x-1)$, use
$$
 U_1(x-1)+U_3(x)>U_1(x)+U_3(x-1)
$$
by the hatted $X$ comparison, with $V_2(x)\le U_3(x-1)$. If $V_0(x)=U_3(x-2)$ use strict convexity for $U_3$.

This proves the induction and hence (7). In all middle-state comparisons with an optional superset, the basic bound is simply $V_{S;m}\le U_{S';m}$ if $S'\supset S$ and $m\ge |S'|$: before filling the fastest pool one may force those starts, then fill the pool and wait. The compressed preassignment value is unchanged by first filling the pool.

## 5. Boundary comparisons by hitting polynomials

For $t>0$ put $w_0^t=1$ and
$$
 \lambda(w_{k+1}^t-w_k^t)=t w_k^t+kr(w_k^t-w_{k-1}^t)\qquad(k\ge0).
 \tag{10}
$$
These positive increasing sequences solve the homogeneous equation for the uncapped birth–death generator $\mathcal L g(k)=\lambda\Delta g(k)+kr(g(k-1)-g(k))$. The ratios $w_{k+1}^t/w_k^t$ increase in $t$ and are nondecreasing in $k$; induct on (10) in ratio form $1+t/\lambda+(kr/\lambda)(1-w_{k-1}^t/w_k^t)$. Moreover
$$
 \frac{w_{k+1}^t}{(k+1)w_k^t}\quad\text{is nonincreasing in }k\quad(t\ge r).
 \tag{11}
$$
Indeed summation gives $\lambda w_{k+1}^t=(k+1)r w_k^t+\lambda+(t-r)\sum_{j=0}^k w_j^t$. After division by $(k+1)w_k^t$, the average of the backwards ratios $w_{k-j}^t/w_k^t$ decreases: each fixed-$j$ ratio does not increase and the extra last term is smallest. Also $\Delta w^t=(t/\lambda)w^{t+r}$ by differencing (10).

### 5.1. The two $K$ inequalities

For $0\le x<f$ both endpoints defining $X_S(x)$ are unprojected. From (9),
$$
 (\alpha+r)X_S(x)=1+\mathcal L X_S(x)+\sum_{i\in S}\mu_i(X_{S\setminus\{i\}}(x)-X_S(x)).
$$
Consequently, as functions on $0,\ldots,f$, the following are nonnegative multiples of the indicated sequences:
$$
\begin{array}{c|c}
 X_0-\beta_r & w^{\alpha+r}\\
 X_1-X_0 & w^{\alpha+r+a}\\
 X_2-X_0 & w^{\alpha+r+b}\\
 X_3-X_1-X_2+X_0 & w^{\alpha+r+a+b}.
\end{array}
\tag{12}
$$
The last multiple is nonnegative because the expression equals $\Delta C$, and $C$ itself is a nonnegative multiple of $w^{\alpha+a+b}$ through $f$ by (3); equivalently extend the homogeneous equation for $\Delta C$ using (9). The other signs were proved above.

Suppose one $K$ vanishes at $f-1$. Write $(S,L)=(0,1)$ for $K_A$ or $(2,3)$ for $K_D$. Thus $X_L(f-1)=X_S(f)$. We claim
$$
 fX_S(f-1)>(f-1)X_L(f-2).
 \tag{13}
$$
For $f=1$ ignore the zero term. Otherwise let $\eta_0=w_{f-2}^{\alpha+r}/w_{f-1}^{\alpha+r}$ and $\eta_2=w_{f-2}^{\alpha+r+b}/w_{f-1}^{\alpha+r+b}$. For $L=1$ we have
$$
 X_1(f-2)\le\beta_r+\eta_0(X_0(f)-\beta_r)
$$
by (12) and ratio ordering. For $L=3$,
$$
\begin{aligned}
 X_3(f-2)
 &\le\beta_r+\eta_0(X_1(f-1)-\beta_r)
       +\eta_2(X_3(f-1)-X_1(f-1))\\
 &\le\beta_r+\eta_0(X_0(f)-\beta_r)+\eta_2(X_2(f)-X_0(f)).
\end{aligned}
$$
Here $\eta_0\ge\eta_2$, $K_A(f-1)\ge0$, and $X_3-X_1$ is the sum of the last two responses in (12). In either case (11) bounds each response after multiplication by $f-1$ by $f$ times its value at $f-1$; the constant $\beta_r$ gives strictness.

In $\Gamma(\widehat X_S(f)-\widehat X_L(f-1))$ from (9), the fastest terms therefore give a strictly positive contribution by (13). The arrival term is nonnegative by (5); the $a$ term is $a\Delta X_S(f-1)$ and the $b$ term is $bK_A(f-1)$ in both comparisons. Thus the hatted $K$ is strictly positive. But the assumed equality implies the corresponding assignment cost is the same **positive** number at $f-1$ and $f$, because it is strictly positive below $f$. No minimization changes any of those four entries: in particular the state with a queue of one waits. This contradicts strict hatted positivity. We have proved $K_A(f-1),K_D(f-1)>0$.

For $x\ge f$, equality in either $K$ at positive assignment cost is similarly impossible by (7). For $A(x)=A(x+1)>0$, note explicitly that $V_1(u)=U_1(u)$ for $u=x,x+1$: if $u>f$, $G(u-1)\ge A(u)>0$ by $H(u-1)\ge0$. Thus the claimed equality would also hold for $\widehat K_A$. For $D$ the upper busy state is already full.

### 5.2. The fixed-total inequality

We prove the following strict alternative:
$$
 H(x)=0,\quad x\ge f\quad\Longrightarrow\quad U_0(x+2)>V_0(x+2).
 \tag{14}
$$
Directly from (3), for $x\ge f$,
$$
 \Gamma\widehat H(x)=\lambda H(x+1)+R H(x-1)
 +a\,d(x)+(a-b)(X_0(x+1)+A(x))+2bK_A(x).
 \tag{15}
$$
At a zero of $H(x)$ we have $K_A(x)>0$ if $A(x)>0$, by §5.1. If $A(x)=0$, then $H(x-1)=G(x-1)$, which may also be zero, but the first line of (8) at $x+1$ gives $\widehat A(x+1)<0$, so (14) holds directly. If $A(x)>0$ and $x>f$, (15) gives $\widehat H(x)>0$. Since $\widehat H(x)=H(x)+[U_0(x+2)-V_0(x+2)]-2[U_1(x+1)-V_1(x+1)]$, this proves (14) there too.

For $x=f$ and $A(f)>0$, the point is to justify the missing sign $H(f-1)>0$. Set
$$
 B(x)=\Delta Y(x)=X_1(x)-X_0(x),\qquad
 \eta=\frac{w_{f-1}^{\alpha+a+r}}{w_f^{\alpha+a+r}}.
$$
On $0,\ldots,f+1$, $Y-\beta_a$ is a nonnegative multiple of $w^{\alpha+a}$ by (3): the equations through $f$ are unprojected at their left sides, and the arrival term at $f$ uses the actual preassignment values at $f+1$. Therefore $B(f-1)=\eta B(f)$, and $R\eta\le\lambda$ by (10) applied at $f$ to $w^{\alpha+a}$. Likewise $C(f-1)\ge\eta C(f)$, since $C$ is a multiple of $w^{\alpha+a+b}$ through $f$ and $b<r$. We also have $d(f-1)\ge\eta d(f)$: for $x<f$,
$$
 (\alpha+b)d(x)=\mathcal L d(x)+(a-b)Y(x).
$$
Thus $d$ dominates the homogeneous solution $d(f)w_x^{\alpha+b}/w_f^{\alpha+b}$ by the elementary minimum principle, and we use ratio ordering again.

Since $A(f)>0$, the state with one job waiting and neither extra processor busy makes no assignment. Thus $V_0(f+1)=U_0(f+1)$ and (9) at $f$, together with the equation for $Y$ at $f$, gives
$$
 \lambda\Delta X_0(f)=\alpha X_0(f)-1+R\Delta X_0(f-1),\qquad
 \lambda B(f)=(\alpha+a)Y(f)-1+R B(f-1).
$$
Subtract to get
$$
 R K_A(f-1)=\lambda K_A(f)+aY(f)+\alpha A(f)>R\eta K_A(f).
$$
Using $H=K_A+C+d-B$ now gives $H(f-1)>\eta H(f)\ge0$. This closes (15) at $f$ and proves (14).

## 6. Continuation and the average criterion

We now check openness of (5). The first line and the $K$ conditions at positive assignment costs were shown to be strict. At a zero of $K_D$ with $D(x)=0$, one has $x\ge f$, $\widehat D(x)\le0$ and $\widehat D(x+1)<0$ by (7). Hence $D(x+1)=0$ persists for nearby discounts. At a zero of $K_A$ with $A(x)=0$, (8) gives $\widehat A(x+1)<0$ since $A(x+1)=A(x+2)=0$. Again $A(x+1)=0$ persists: strict improvement by starting processor 1 rather than waiting suffices by fastest ordering. At a zero of $H(x)$ the strict inequality (14) persists, so $A(x+1)=0$ persists, enough for $H(x)\ge0$. These arguments use only signs at the present discount and continuity, not an assumption that the nearby discount already belongs to (5). By §2 in any small compact neighborhood the tail is automatically in (5), so only finitely many strict tests are needed. Closedness follows from pointwise continuity.

For nonemptiness take $\alpha$ sufficiently large. Uniformly in all states, $\mathcal V(n,M)=n/\alpha+O(\alpha^{-2})$ since the expected absolute population change by time $t$ is at most $\Theta t$. Hence
$$
 \mathcal U(n,M)=n/\alpha+\frac{\lambda-\sum_{j\in M}\mu_j}{\alpha\Gamma}+O(\alpha^{-3})
$$
uniformly. Every possible fastest-first start is then made: a strict gain in total occupied rate dominates the error. Thus $A,G,D$ vanish at $x\ge f$, and the last three inequalities of (5) hold. For the first line, this same filling policy minimizes at every finite iteration as well. Indeed, with $k$ remaining ticks write $c_k=(1-(\Theta/\Gamma)^k)/\alpha$. Then $\mathcal V_k(n,M)=c_kn+O(\alpha^{-2})$ uniformly also in $k$, by bounding population change by the tick count, so
$$
 \mathcal U_{k+1}(n,M)=c_{k+1}n+
 \frac{c_k}{\Gamma}\left(\lambda-\sum_{j\in M}\mu_j\right)+O(\alpha^{-3}).
$$
For $k\ge1$ use $c_k\ge1/\Gamma$, and at the first iteration everything ties. Therefore one may induct on the iterations for the first line of (5), starting at zero. Equations (9) and the $\widehat C$ equation preserve its nonstrict inequalities, and exactly the nonstrict middle-state checks of §4 apply: chosen sets are nested, the middle upper bounds are valid by minimization, and the mixed case comparing $\widehat X_2(n)$ to $\widehat X_1(n-1)$ cannot occur under full filling. Taking limits gives the required first line.

By connectedness, (5) holds at every positive discount. Section 3 consequently proves the discounted assertion.

Finally suppose $\lambda<T$. The uniform eventual filling of §2 bounds all cutoffs for discounts tending to zero. Pass to a subsequence along which the chosen threshold vector is fixed. Its stationary policy has an ergodic population process in the sense needed here: outside a bounded population all servers work, so a sufficiently small exponential of population has strictly negative proportional drift. From bounded sets there is a uniformly positive chance to empty in bounded time because the fastest pool always works when there are queued jobs. Thus there is one recurrent class accessible from every state, and the expected population converges to its finite invariant mean by positive recurrence and the uniform exponential moment bound from the drift. In particular $\alpha$ times its discounted cost tends to that mean. For any competing policy the limsup time-average expected population dominates the limsup of the corresponding Abel means (integrate the cumulative expectation against $\alpha^2e^{-\alpha t}$). Discounted optimality along the subsequence therefore gives average optimality. The stationary sojourn-time assertion follows as well. $\square$
