# First-buffer-first-served stationary diffusion limits with only finite second moments

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is a direct proof, independent of the companion [BAR argument](PROOF.md). [Dai, Ji and Miyazawa, introduction and §4.3](https://arxiv.org/pdf/2404.13651v3) ask whether stationary heavy-traffic convergence holds for FBFS reentrant lines. [Braverman, Dai and Miyazawa (BDM), §5, Assumption 5.1b](https://arxiv.org/pdf/2302.05791) separately ask about finite second moments in their general framework. We answer the FBFS question with just those moments and without a nonsingularity assumption on the Brownian covariance. We do not address arbitrary priority disciplines.

## 1. Result and notation

A single renewal stream enters class 1. Each job visits classes $1,\ldots,K$ in order and exits. Class $k$ uses station $s(k)$, a single server. Priorities are static, non-idling, preemptive-resume and **first-buffer-first-served**: at a given station smaller class indices have higher priority. Use head of line within a class. The interarrival and class service sequences are independent, i.i.d. within sequence, given by fixed nonnegative mean-one laws multiplied by their means, and have **finite second moments**. Work in the standard nonanticipating renewal construction, with service requirements sampled as needed, not used in scheduling.

For $r\downarrow0$ let the arrival rate be $\lambda_r\to\lambda>0$, service means $m_{k,r}\to m_k>0$, and at every station
$$
 \rho_{i,r}=\lambda_r\sum_{s(k)=i}m_{k,r}=1-rb_i+o(r),\qquad b_i>0 .   \tag{1}
$$
Use stationary ergodic versions of the systems for sufficiently small $r$. The usual sufficient assumptions for these versions are available: under the renewal regularity of BDM Corollary 5.1 (unbounded and spread-out interarrival law as in [Dai (1995)](https://people.orie.cornell.edu/jdai/publications/dai95a.pdf)), use the fluid stability of subcritical FBFS lines in [Dai–Weiss (1996), Theorem 4.3](https://people.orie.cornell.edu/jdai/publications/daiWeiss96.pdf#page=10) and Dai's Theorem 4.1. The limit proof below only needs the stationary versions and primitive assumptions stated here.

Order the $d$ stations so that their last class indices satisfy $\ell_1<\cdots<\ell_d$. Write $L=(\ell_i)_{i\le d}$, $H$ for the remaining classes, and $Z_k(t)$ for the population at $k$, including any job in service. Define the lower triangular matrices
$$
 Q_{ij}=\sum_{k\ge\ell_j:\,s(k)=i}m_k,\qquad R=Q^{-1}.
$$
The diagonal of $Q$ is $m_{\ell_i}$. Let $c_e^2$ be the variance of the unitized interarrival time and $\sigma_k^2$ the variance of the limiting class-$k$ service time (with mean $m_k$). Put
$$
 V_{ij}=c_e^2/\lambda+\mathbf1_{\{i=j\}}\lambda\sum_{s(k)=i}\sigma_k^2.
$$

**Theorem.** On the time scale $t/r^2$, the stationary count processes satisfy
$$
               r\big(Z_L(t/r^2),Z_H(t/r^2)\big)\Rightarrow (X(t),0)
$$
in distribution on compact time intervals in Skorokhod space, with continuous limit. Here $X$ is the unique-in-stationary-law orthant reflecting Brownian motion with reflection matrix $R$, drift $-Rb$ and covariance rate $RVR^\top$. In particular the steady-state interchange holds. No claim about uniform integrability of unscaled high counts follows just from convergence in distribution.

## 2. Uniform primitive error bounds

Suppress the index $r$ on the processes. Write $A(u,v]$ for external input and $D_k(u,v]$ for completions in class $k$. Use $D_0=A$. Write $T_k(u,v]$ for the amount of service effort allocated to $k$ in the interval. Define the additive errors
$$
 E_0(u,v]=A(u,v]-\lambda_r(v-u),\qquad
 E_k(u,v]=m_{k,r}D_k(u,v]-T_k(u,v].
$$
Set $E(u,v]=\sum_{k=0}^K|E_k(u,v]|$, and let $\mathcal E(a,a+h)$ be its supremum over all subintervals of $[a,a+h]$. All constants below may depend on the line and the fixed primitive laws, but uniform bounds are independent of sufficiently small $r$. We use two-sided stationary versions.

We first prove that, for $h\ge1$, $z\ge1$ and deterministic $a$,
$$
        \Pr(\mathcal E(a,a+h)>z)\le C h/z^2+C e^{-c h}.           \tag{2}
$$
Also, for each fixed $T>0$, the vector of processes
$$
                    r E_k(0,t/r^2],\qquad 0\le t\le T,           \tag{3}
$$
is tight with continuous subsequential limits. Here and below $C,c$ may change between displays.

**An initial residual under preemption.** It is important not to assume that a residual requirement frozen during a preemption has the distribution of an ordinary renewal residual. For any of the clocks (including arrivals with the clock always running), let $S$ be a fresh requirement, $m$ its mean, $I(t)$ the indicator that its effort clock runs, and $U(t)$ the current residual in effort time. At an empty class the clock is stopped and the next requirement can already have been sampled. Consider the clock from time zero; the same estimates hold at any deterministic time.

In stationarity the expected number of its renewals in $(0,h]$ is $\lambda_r h$. Indeed all such counts have finite means since, after the first completion, even full effort during $h$ allows at most the renewal count of a fresh i.i.d. sequence. This count has an exponential upper tail beyond a sufficiently large multiple of $h+1$, by applying a fixed negative exponential tilt to the partial sums, uniformly since the means are bounded away from zero. The arrival intensity is $\lambda_r$ by renewal theory (or the law of large numbers and this tail bound). Equality of successive throughputs follows from the count balances and stationarity, applying truncation to each end count and dominated convergence to the difference, bounded by integrable arrivals plus departures.

For $x>0$ we have
$$
 \mathbb E[I(0)U(0)\mathbf1_{\{U(0)>x\}}]
                  \le \lambda_r\,\mathbb E[S^2\mathbf1_{\{S>x\}}].   \tag{4}
$$
To see this, first cap the integrand by $M$ and integrate over a long interval $(0,J]$. The initial residual accounts for at most $M\min(J,U(0))$, negligible in expectation after division by $J$ as $J\to\infty$, since $U(0)$ is finite almost surely. Each fresh requirement sampled on a renewal contributes at most $S^2\mathbf1_{\{S>x\}}$ using effort time, regardless of interruptions. The event that a particular renewal occurs by $J$ is independent of the new requirement drawn **at** that renewal. Thus their expected total is bounded by $\lambda_r J$ times the displayed tail moment. Divide by $J$, use stationarity and then let $M$ increase.

If more than $z$ effort is actually spent on the initial residual by $h$, the integral of $I U\mathbf1_{\{U>z/2\}}$ over that interval is at least $z^2/4$: use its first $z/2$ units of effort. Its probability is therefore at most
$$
                    C h z^{-2}\mathbb E[S^2\mathbf1_{\{S>z/2\}}]. \tag{5}
$$
This gives $O(h/z^2)$ and tends to zero when $h=T/r^2$, $z=\epsilon/r$ with fixed positive $T,\epsilon$. The tail moment vanishes uniformly by the fixed unitized laws.

**Fresh requirements.** For one clock write $D(t)$ for its number of renewals after zero. The effort up to $t$ equals effort actually spent on the initial residual plus the sum of the first $(D(t)-1)^+$ fresh requirements plus at most a partial fresh requirement. Thus $mD(t)$ minus the effort equals
$$
                      -\sum_{j=1}^{(D(t)-1)^+}(S_j-m)
$$
up to an error bounded by $m$, the initial effort and the largest fresh requirement so far. For arrivals multiply the effort discrepancy by $\lambda_r$ to get $E_0$. Up to time $h$, discard the event of more than $C h$ completions, of probability at most $C e^{-c h}$. The squared maximum of the centered partial sums up to this deterministic cutoff has expectation $O(h)$ by the martingale maximal inequality, and the squared maximum fresh size has expectation $O(h)$ as well. Apply (5) and bound arbitrary increments by twice the maximum anchored error. This proves (2).

On $[0,T/r^2]$, after multiplication by $r$ the largest fresh size is $o_{\Pr}(1)$ by a union bound and finite second moments; so is the initial effort by (5). The scaled centered fresh partial sums at indices $\lfloor t/r^2\rfloor$ obey the joint functional central limit theorem by the fixed independent unitized laws. The time changes $r^2D(t/r^2)$ are tight with continuous limits: uniformly on this interval they differ by $O_{\Pr}(r)$ from the scaled allocated effort divided by $m$, by (2); the latter functions are uniformly Lipschitz. Composition proves (3), without yet having to identify those time changes. The fresh partial-sum processes are independent of the initial state, since they use only requirements sampled **after** the initial residuals.

## 3. The stationary scale of all classes

For $0<a\le1$ put
$$
             G_a=1+\sup_{h\ge0}\big(\mathcal E(-h,0)-a h\big)^+ .
$$
For $x\ge2$, (2) applied first up to horizon $x/a$ and then up to horizons $2^j x/a$, $j\ge1$, gives
$$
                         \Pr(G_a>x)\le C/(a x)+C e^{-c x/a}.     \tag{6}
$$
Indeed the threshold in the $j$th dyadic range is at least $2^{j-1}x$. Effort balance over long intervals using the strong law for fresh requirements gives stationary effort fraction $\lambda_r m_{k,r}$ for each class. More explicitly, the completion count divided by elapsed time converges to $\lambda_r$ by ergodicity and throughput, and the fresh requirements for completed jobs obey the strong law. The single initial residual and any last partial requirement are negligible in this time average. Each station therefore has strictly positive idle fraction by (1). Almost surely each station has been empty arbitrarily far back in time. We may use last empty times of its classes before any finite observation time.

Write $P_k=\{j\le k:s(j)=s(k)\}$ for the priority prefix. Put $\rho_{k,r}^p=\lambda_r\sum_{j\in P_k} m_{j,r}$. The prefix slack $1-\rho_{k,r}^p$ is at least $c r$ for every $k$, and at least a fixed positive constant when $k\in H$.

Fix $v\le0$ with $Z_k(v)>0$. Approach the start $w$ of its current positive stretch by times $u\le w$ with $Z_k(u)=0$. On $(w,v]$ the station works only on $P_k$, at full effort. The length $w-u$ can be made arbitrarily small. Use
$$
 Z_k(v)=D_{k-1}(u,v]-D_k(u,v],\qquad
 D_j(u,v]\le A(u,v]+\sum_{i\le j} Z_i(u)\quad(j<k).
$$
Replacing the effort on $k$ by the station effort minus that on higher classes gives
$$
 Z_k(v)\le C\left(E(u,v]+\sum_{i<k} Z_i(u)+w-u\right)-c r(v-u).
                                                                    \tag{7}
$$
Indeed before division by $m_{k,r}$ the upper bound is $m_{k,r}D_{k-1}+\sum_{j\in P_k,\ j<k}m_{j,r}D_j-(v-u)+(w-u)$ plus the absolute service errors, with all counts taken over $(u,v]$. This proves (7) even when the supremum defining the last zero is not attained.

Take $a=\eta r$ for a small fixed $\eta>0$. By increasing class index, (7) implies
$$
                        Z_k(v)\le C_k(G_a+a|v|),\qquad v\le0.     \tag{8}
$$
Indeed $E(u,v]\le G_a+a|u|$. If (8) holds for earlier classes, choose $C_k=C(1+\sum_{i<k}C_i)$ with a sufficiently large common $C$. The coefficient of $v-u$ after using $|u|=|v|+v-u$ is at most $C_k\eta r-c r$. Choose $\eta$ small for the entire finite list, and let $w-u\to0$. Equations (6) and (8) prove tightness of all $rZ_k(0)$.

## 4. High classes on the whole diffusion interval

The last-zero proof of §3 does not itself separate out the high classes: lower-priority classes of *other* stations can occur earlier on the route. We now bound throughputs, using the spare capacity of every strict prefix.

Fix $T>0$ and $H_r=T/r^2$. For a different sufficiently small constant $\eta>0$ put
$$
 K_r=G_\eta+
          \sup_{0\le u\le v\le H_r}\big(E(u,v]-\eta(v-u)\big)^+.
$$
Then $rK_r\to0$ in probability. The first part follows from (6). For the second, intervals of scaled length at most $\gamma$ are controlled by the modulus of continuity in (3); on longer intervals the scaled subtraction is at least $\eta\gamma/r$, which dominates the tight scaled supremum. Let $\gamma\downarrow0$. For $u\le v\le H_r$, splitting at zero when necessary, we have
$$
             E(u,v]\le K_r+\eta\big((-u)^++v-u\big)=:J(u,v).     \tag{9}
$$

Inductively in $k$ we claim, with constants independent of small $\eta$ and of $r$ sufficiently small relative to $\eta$,
$$
 \begin{aligned}
 |D_k(u,v]-\lambda_r(v-u)|&\le C_k J(u,v),\\
 Z_k(v)&\le C_k(K_r+\eta(-v)^+)\qquad(k\in H).
 \end{aligned}                                                    \tag{10}
$$
The departure claim includes $k=0$ by (9). To make the induction explicit, assume the departure bounds for every $j<k$.

* **Lower departure bound for all $k$.** If $Z_k$ stays positive on the interval, use full service of its prefix. Subtracting the other prefix efforts, bounded above by the earlier departure estimates times their means plus errors, gives
$$
      m_{k,r}D_k(u,v]\ge
      \left(1-\lambda_r\sum_{j\in P_k,\ j<k}m_{j,r}\right)(v-u)
            -C'_k J(u,v)
       \ge m_{k,r}\lambda_r(v-u)-C'_k J(u,v).
$$
Otherwise split at the last zero, using $D_k(u,s]\ge D_{k-1}(u,s]$ whenever $Z_k(s)=0$, and apply the busy argument on the remaining interval. As in (7), use a sequence of such times tending to the last zero supremum and allow the vanishing length loss in prefix service. Both error terms are bounded by constants times $J(u,v)$, since it dominates the envelopes on subintervals.
* **Upper departure bound for $k\in L$.** Total prefix effort never exceeds $v-u$. Subtract the other prefix efforts using the earlier **lower** departure bounds. This gives
$$
           m_{k,r}D_k(u,v]\le m_{k,r}\lambda_r(v-u)
                    +(1-\rho_{k,r}^p)(v-u)+C''_k J(u,v).
$$
Here $1-\rho_{k,r}^p=O(r)$ since this is the whole station. Take $r\le\eta$ to absorb that term. No low queue size was used.
* **High counts and upper departures for $k\in H$.** If $Z_k(v)>0$, use its last zero as in (7), now bounding $D_{k-1}$ and all higher-priority departures by their preceding estimates rather than by earlier queue sizes. The strict prefix slack gives
$$
                  Z_k(v)\le C'''_k J(u,v)-c_0(v-u)+O(w-u)
$$
with $c_0>0$ independent of $r,\eta$. Since
$J(u,v)\le K_r+\eta(-v)^++2\eta(v-u)$, the negative term absorbs the interval term. Let $w-u$ tend to zero. Finally
$D_k(u,v]\le D_{k-1}(u,v]+Z_k(u)$ gives the upper departure bound.

The finite recursion of constants uses only the preceding constants and fixed bounds on means and slacks, so we can choose $\eta$ last to have $2\eta C'''_k<c_0$ for all high steps. This proves (10) and in particular
$$
                   \max_{k\in H}\ \sup_{0\le t\le T}
                         rZ_k(t/r^2)\ \longrightarrow\ 0
                   \quad\text{in probability}.                  \tag{11}
$$
When $H$ is empty this assertion is vacuous.

## 5. Work balance and the reflecting map

Write $I_i(t)$ for total idle time at station $i$ since time zero. Put
$$
      U_{ik,r}=\sum_{j\ge k:\,s(j)=i}m_{j,r},
       \qquad Q_r=U_{\cdot L,r},\qquad R_r=Q_r^{-1},
       \qquad a_{i,r}=U_{i1,r}.
$$
Thus $Q_r\to Q$ and $R_r\to R$. The count balances telescope to
$$
         D_k(0,t]=A(0,t]-\sum_{j\le k}(Z_j(t)-Z_j(0)).
$$
Use $\sum_{s(k)=i} T_k(0,t]=t-I_i(t)$ and the definition of $E_k$ to obtain
$$
 \begin{aligned}
 Q_r(Z_L(t)-Z_L(0))
   &=B_r(t)+(\rho_r-\mathbf1)t+I(t)
                  -U_{\cdot H,r}(Z_H(t)-Z_H(0)),\\
 B_{i,r}(t)&=a_{i,r} E_0(0,t]-\sum_{s(k)=i} E_k(0,t].
 \end{aligned}                                                    \tag{12}
$$
For each process use a hat to mean multiplication by $r$ at time $t/r^2$. Thus
$$
 \widehat Z_L=W_r+R_r\widehat I,\qquad
 W_r(t)=\widehat Z_L(0)+R_r\left(\widehat B_r(t)
 +\frac{\rho_r-\mathbf1}{r}t-U_{\cdot H,r}(\widehat Z_H(t)-\widehat Z_H(0))\right).
                                                                    \tag{13}
$$
Each continuous nondecreasing $\widehat I_i$ starts at zero and increases only at zeros of $\widehat Z_{\ell_i}$, since idleness requires that even the last class is absent. The lower triangular structure therefore gives the exact scalar reflection recursion
$$
 \widehat I_i(t)=\frac1{(R_r)_{ii}}\sup_{0\le s\le t}
                \left[-W_{r,i}(s)-\sum_{j<i}(R_r)_{ij}\widehat I_j(s)\right]^+ .
                                                                    \tag{14}
$$
Indeed nonnegativity forces the indicated lower bound, and an increase past it is impossible by the support restriction. The recursion is Lipschitz in the input for the uniform norm on each compact interval, with constants bounded for small $r$, and continuous in its triangular coefficients with positive diagonal.

By §§2–4, $W_r$ is tight with continuous limit points. Equations (13)–(14) give the same property for $\widehat I$ and $\widehat Z_L$. Thus the telescoping balances and (3) yield
$$
                       r^2 D_k(0,t/r^2]\ \to\ \lambda t           \tag{15}
$$
in probability uniformly on compact intervals, for every $k$ including zero.

## 6. Brownian input, stationarity and uniqueness

Now the time changes of §2 are identified. For each class, $r E_k(0,t/r^2]$ has the limit of the negative centered fresh service partial sums run at rate $\lambda$, a Brownian motion of variance rate $\lambda\sigma_k^2$. The input error gives a Brownian motion of variance rate $\lambda c_e^2$: the interarrival variance tends to $c_e^2/\lambda^2$ and its centered sums are multiplied by $-\lambda_r$. All these motions are independent, and jointly independent of any subsequential limit of $\widehat Z_L(0)$, by fresh primitive independence and the deterministic time changes (15). Since $a_{i,r}\to1/\lambda$, the Brownian limit of $\widehat B_r$ has covariance rate $V$. Equations (11)–(14) now identify every subsequential limit as the claimed reflecting Brownian motion. It is stationary because the prelimit count processes are stationary and the limit continuous.

For uniqueness, drive two solutions from arbitrary finite initial states with the same Brownian motion. Let $Y_i$ be the limiting regulator in (14). On each path, $Y_1(t)/t\to b_1$ by the negative drift of the first-coordinate driving process and the Brownian strong law. The two first coordinates coalesce in finite time since the running minimum of the driver tends to $-\infty$; thereafter the regulator increments agree. Inductively, if the preceding regulators satisfy $Y_j(t)/t\to b_j$, the input for row $i$ including their contributions has limiting slope
$$
                     -(Rb)_i+\sum_{j<i}R_{ij}b_j=-R_{ii}b_i<0 .
$$
The supremum formula gives $Y_i(t)/t\to b_i$ as well. Once preceding regulator increments agree, the two drivers in row $i$ differ by a constant; their running minima eventually come from after that time. Thus the same coalescence and equality of subsequent regulator increments hold in this row. In finitely many rows the processes coalesce almost surely. This proves uniqueness of the invariant law even with singular covariance, and identifies the full sequence of stationary processes.

To compare with BDM, the $(\ell_i,\ell_j)$ entry of $A^{-1}$ from their (5.15) equals $Q_{ij}$ as in the companion [BAR proof](PROOF.md), so their Schur complement is $R$. For a low test vector $z$, define
$$
                 \theta_k=\sum_{p\ge k}m_p (R^\top z)_{s(p)} .
$$
Then $\theta_L=Q^\top R^\top z=z$, and $\theta_k-\theta_{k+1}=m_k(R^\top z)_{s(k)}$ with $\theta_{K+1}=0$. This gives $(A^\top\theta)_H=0$ because the per-unit-service differences are constant within each station, hence exactly the elimination in (5.20). The route is deterministic, so substitution in (5.19) gives $q(\theta)=z^\top RVR^\top z/2$. The limit therefore has the requested BAR normalization.
