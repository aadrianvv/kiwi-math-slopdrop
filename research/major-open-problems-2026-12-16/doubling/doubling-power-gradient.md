# A heat gradient estimate in the terminal $L^p$ norm

Adopt the hypotheses and notation of [the power Harnack note](doubling-power-harnack.md). For every $p\ge 1+1600/\kappa$ there is $C_\kappa<\infty$ such that, for every edge $x\sim y$ and $t>0$,
\[
    \boxed{\quad |P_t f(y)-P_t f(x)|\le
      \frac{C_\kappa}{\sqrt t}\big(P_t |f|^p(x)\big)^{1/p}.\quad}       \tag{1}
\]
This is stronger than taking a global supremum on the right. One may subtract any constant from $f$ on the right. Equivalently, by duality, the terminal likelihood ratio $P_t(y,\cdot)/P_t(x,\cdot)$ differs from one in $L^{p/(p-1)}(P_t(x,\cdot))$ by at most $C_\kappa/\sqrt t$. We do not obtain the exponent two. We prove the estimate for bounded real or complex $f$ first; the finite-right-side extension follows by truncating and using the power Harnack estimate for integrability.

## 1. Lazy coupling and its cost after conditioning on a rare event

Let $R=(I+Q)/2$ as before. Couple two $R$-walks $X,Y$ from the ends $x,y$ of an edge using §1 of the power Harnack note at every distinct pair, and synchronize upon meeting. Write $\mathcal F_i$ for the pair history, $\tau$ for the first meeting time. The distance is a nonnegative supermartingale with jumps of size at most two and, before meeting, probability at least $\rho=\kappa/4$ to decrease by one. As in the usual coupling proof of total variation smoothing, this gives
\[
                 \mathbb P(\tau>m)\le C_\kappa/\sqrt{m+1}.      \tag{2}
\]
For completeness, stop at 0 or first reaching $L$ or more. The upper exit probability is at most $1/L$. Until stopping, the nonnegative function $z(2(L+2)-z)$ of distance (nonnegative also at the stopping point) has conditional drift at most $-\rho$ by expansion. The expected stopping time is therefore at most $2(L+2)/\rho$. Use $L=\lceil\sqrt{m+1}\rceil+1$ and Markov's inequality for $m\ge1$.

Fix $n\ge1$, let $A=\{\tau>n\}$, $\alpha=\mathbb P(A)>0$, and put $b=C_\kappa/(\alpha\sqrt n)\ge1$, using the constant in (2). If $\alpha=0$ the endpoints already coincide almost surely. We will construct, under the pair law **conditioned on $A$**, a third walk $Z$ with original $R$ law from $x$, such that
\[
                \mathbb E_A \exp\!\left(\frac{d(X_n,Z_n)^2}{2048 n}\right)
                          \le C b^{1/4},                       \tag{3}
\]
and another such coupling with $Y_n$ in place of $X_n$. We do not condition the third walk itself; its ordinary law is built into the construction.

Set $h_i=\mathbb P(A\mid\mathcal F_i)$. Let $V_i$ be the total variation distance between the conditional and original one-step **pair** transition laws $p',p$ given the same history at time $i$. Their likelihood ratio on the possible next steps is $p'/p=h_{i+1}/h_i$. The square-root affinity satisfies
\[
 \mathbb E_A\!\left[\left.\sqrt{h_i/h_{i+1}}\right|\mathcal F_i\right]
    =\sum\sqrt{p'p}\le \sqrt{1-V_i^2}\le e^{-V_i^2/2},
\]
the first inequality by Cauchy–Schwarz on the two factors in
$|p'-p|=|\sqrt{p'}-\sqrt p|(\sqrt{p'}+\sqrt p)$. Thus for $0\le m\le n$, since $h_n=1$ under $A$,
\[
 \mathbb E_A\!\left[\sqrt{h_m}\exp\!\left(\frac12\sum_{i=m}^{n-1} V_i^2\right)\right]\le1,\qquad
 \mathbb E_A h_m^{-1}=\frac{\mathbb P(h_m>0)}{\alpha}
        \le b\sqrt{n/(m+1)} .
\]
The last step uses that a history with positive survival probability must have survived to $m$. By Cauchy–Schwarz and $h_m\le1$ this implies
\[
       \mathbb E_A\exp\!\left(\tfrac14\sum_{i=m}^{n-1} V_i^2\right)
          \le b^{1/2}\big(n/(m+1)\big)^{1/4}.                 \tag{4}
\]

Let $m_j=\lfloor n2^{-j}\rfloor$ for $j\ge0$ and $W=\sum_{j\ge0}2^{-j/2}<4$. By Cauchy–Schwarz within each block of indices $m_{j+1}\le i<m_j$,
\[
     n^{-1/2}\sum_{i<n} V_i\le
        \sum_{j\ge0}2^{-j/2}\left(\sum_{i=m_{j+1}}^{n-1}V_i^2\right)^{1/2}.
\]
Use Jensen for $v\mapsto e^{v^2/4}$ with weights $2^{-j/2}/W$, then (4) and $n/(m_{j+1}+1)\le2^{j+1}$, to get
\[
            \mathbb E_A\exp\!\left(\frac{(\sum_{i<n} V_i)^2}{64 n}\right)
                   \le C b^{1/2}.                            \tag{5}
\]
The use of the *tail* affinity estimate (4) is important: a bound using the total conditioning cost alone could lose a factor involving $\log n$.

## 2. Coupling to the untreated walk

Given the past of the enlarged process, sample the next conditioned pair with its conditioned transition, coupling it maximally with an auxiliary next pair having the original transition from the **current conditioned pair**. The two first coordinates of these updates have expected distance at most $2V_i$, since both are at distance at most one from $X_i$. Couple the auxiliary first coordinate, whose marginal is $R_{X_i}$, to $Z_{i+1}$ with law $R_{Z_i}$ at expected cost at most $d(X_i,Z_i)$, by gluing at the auxiliary coordinate. This leaves the conditioned pair law unchanged and makes $Z$ an ordinary $R$ walk. In particular all identities (4)–(5) for the pair still hold. For $D_i=d(X_i,Z_i)$ we have jumps of absolute value $\le2$ and conditional drift at most $2V_i$. The same proof applies with the second coordinate and $D_0=1$, still starting $Z$ at $x$.

Subtract the predictable increments to get a martingale $M$ from zero, with jumps of absolute value at most four. Then
\[
             D_n\le1+2\sum_{i<n}V_i+(M_n)_+,
      \qquad \mathbb P_A(M_n\ge z)\le e^{-z^2/(32n)}
\]
by Azuma. Using $D_n^2\le3+12(\sum V_i)^2+3(M_n)_+^2$ and Cauchy–Schwarz, (5) gives (3), since $24/2048<1/64$ and $6/2048<1/32$.

## 3. Heat smoothing and removal of the conditioning

Write $t=s+u$ with $s=t/2^{18}$. The first $s$ units of $P_t$ give the mixture $R^N$ with $N$ Poisson of mean $4s$. For an integer $n$ in $[2s,8s]$ we have $n\ge1$ and $u\ge4096n$. The power Harnack estimate, applied at the coupled terminal points and then Hölder with $q=p/(p-1)$, gives
\[
\begin{aligned}
 \mathbb E_A P_u|f|(X_n)
 &\le\mathbb E_A\big[e^{\Psi_u(D_n)/q}(P_u|f|^p(Z_n))^{1/p}\big]\\
 &\le C b^{1/(4q)}(R^n P_u |f|^p(x))^{1/p}.
\end{aligned}
\]
Indeed $\Psi_u(D_n)\le 1+2D_n^2/u\le1+D_n^2/(2048n)$ and (3) applies. The same inequality holds for $Y_n$. The endpoint contributions cancel on $\{\tau\le n\}$; multiplying by $\alpha$ and using $b\ge1$ proves
\[
       |R^n P_u f(y)-R^n P_u f(x)|
          \le C_\kappa n^{-1/2}(R^n P_u |f|^p(x))^{1/p}.
\]
Sum over the middle range by Jensen and $n\ge2s$. For the tails $N\notin[2s,8s]$, apply Hölder to the original mixture at each starting vertex. Their combined bound is
\[
     (2e^{-c s})^{1/2}
       \big((P_t|f|^p(y))^{1/p}+(P_t|f|^p(x))^{1/p}\big)
\]
using the Poisson tail and $1-1/p\ge1/2$. To obtain a **one-sided** bound without increasing the power, replace the $y$ tail estimate by the following direct uniformisation comparison, which also covers arbitrarily large jump counts.

For $t\ge1$ let $a_m$ be the mass that the total Poisson clock of mean $4t$ equals $m$ and that the early clock is outside the middle range. Write $w_m=\mathbb P(\mathrm{Pois}(4t)=m)$. Since $R(x,y)\ge\kappa/4$, 
\[
 \sum_m a_m R^m|f|(y)
 \le \frac4\kappa\sum_m a_m R^{m+1}|f|(x)
 \le \frac4\kappa\left[\sum_{m\ge0} a_m
          \left(\frac{a_m}{w_{m+1}}\right)^{q-1}\right]^{1/q}
                         (P_t|f|^p(x))^{1/p}.
\]
Here $a_m\le w_m$, $w_m/w_{m+1}=(m+1)/(4t)$, $q-1\le1$, and $\sum a_m\le 2e^{-cs}$. Cauchy–Schwarz bounds the sum in square brackets by $C e^{-cs/2}$ using the bounded second moment of $(m+1)/(4t)$ under $w_m$ for $t\ge1$. The $x$ tail already satisfies the desired estimate. For $0<t<1$ apply the same one-step comparison to the **entire** clock, $a_m=w_m$. Jensen for the concave power $q-1$ bounds the bracket by $((4t+1)/(4t))^{q-1}$, costing at most $C t^{-1/p}\le C t^{-1/2}$ after taking the $1/q$ power. This completes (1).

The same-time gradient estimate is not by itself a log-Harnack estimate of quadratic cost, a reverse Poincaré estimate at exponent two, a positive harmonic Cheng–Yau bound, or a doubling theorem. The underlying meeting estimate (2) is standard, as noted in the power Harnack proof; the refinement here is the affinity-controlled comparison of the survival-conditioned endpoint law with the untreated one.
