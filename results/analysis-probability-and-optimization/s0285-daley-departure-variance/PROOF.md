# Daley’s conjecture: Poisson departure variance characterizes exponential service

**Theorem.** Let \(D(0,t]\) count departures in the stationary FCFS \(M/G/1\) with arrival rate \(\lambda>0\), i.i.d. nonnegative service requirements \(B\), and \(0<\lambda\mathbb EB<1\). If \(\operatorname{Var}D(0,t]=\lambda t\) for every \(t>0\), then \(B\) is exponential. Conversely exponential service has this variance curve by Burke’s theorem. There is no second- or third-moment hypothesis. With strictly positive service requirements, even the assumption that the variance curve is linear with *unspecified* slope suffices. The proof also applies to work-conserving nonanticipative nonpreemptive disciplines in which service requirements can be generated i.i.d. at service starts, independently of past information and future Poisson increments; it does not cover a policy which inspects unstarted service marks.

**Exact target and prior.** D. J. Daley, *Further second-order properties of certain single-server queueing systems*, Stochastic Processes and their Applications 3 (1975), 185–191, [paper DOI](https://doi.org/10.1016/0304-4149(75)90015-0), derives the departure variance transforms for both the \(M/G/1\) and \(GI/M/1\) and proves the \(GI/M/1\) characterization. The exact outstanding \(M/G/1\) implication above is explicitly attributed to Daley (1975) and reposed by [Hautphenne–Kerner–Nazarathy–Taylor, EJOR 242 (2015), §3.2, pp.462–463](https://people.smp.uq.edu.au/YoniNazarathy/pub/queueVarOutputIntercepts_v18_submission1.pdf#page=9), whose equations (18)–(21) give Daley's transform and whose necessary intercept condition does not solve it. [Nazarathy–Kerner, IFORS (2009), §5](https://people.smp.uq.edu.au/YoniNazarathy/pub/0660.pdf#page=9) also state the exact problem (their (5)–(6) give the transform). Finch's earlier characterization assumes the full output **process** is Poisson; the related Daley characterization via **pairwise covariances of interdeparture intervals** is yet another assumption, not the count variance curve. Neither is the question here. The 2015 exact wording and transform were inspected; the original 1975 abstract and bibliographic data were verified, but the full 1975 text was not accessible in the search pass. Targeted searches for the implication and exact conjecture, including through 18 December 2026, and the two campaign repository commit indexes did not locate an exact later solution. A short self-contained derivation of the classical queue identity is included.

## 1. Departure transform in the stationary queue

Scale time by the arrival rate, so \(\lambda=1\) and write \(\rho=\mathbb EB\in(0,1)\) for the scaled service mean. Write \(G(u)=\mathbb E e^{-uB}\). Departures have intensity 1. For example a busy-cycle service tree has expected total customer count \(1/(1-\rho)\), since each service receives conditional Poisson offspring of mean its service length and future service marks are fresh. The expected busy length is \(\rho/(1-\rho)\) by summing the service means with the predictable event that a given service is reached. The preceding idle time has mean one. This proves the intensity by cycle occupation, including when the stationary number has infinite mean.

One can exclude a possible atom at zero before using the simple-process notation. If \(\Pr(B=0)>0\), choose \(b>0\) with \(\Pr(B\ge b)>0\). A cycle has a positive chance that its initial service lasts at least \(b\), an arrival occurs during the first \(b\) time units, and the first waiting customer then has zero service. The initial and that second departure occur simultaneously; assign in each such cycle one such pair at its departure time. These designated pairs have strictly positive stationary intensity, by the finite mean cycle length. Consequently \(\mathbb E[D(0,t] (D(0,t]-1)]\ge c t\) for all \(t>0\), contradicting the required value \(t^2\) for sufficiently small \(t\). Thus assume \(B>0\) almost surely.

The departure-Palm law means observation immediately after a typical departure. Let \(\Pi(z)\) be its probability generating function for the number of customers left behind, and let \(U(s)=\mathbb E^0_D\sum_{j\ge1}e^{-sT_j}\) for subsequent departure epochs \(T_j\) relative to that departure at zero. The elementary factorial-count formula is
\[
 \mathbb E[D(0,t] (D(0,t]-1)]
   =2\int_{(0,t]}(t-r)\,M(dr),
 \qquad M(dr)=\mathbb E_D^0\sum_{j\ge1}\mathbf1_{\{T_j\in dr\}} .
\]
Indeed count each ordered-in-time pair by its first departure and apply the stationary Campbell formula with intensity one to its positive delay. Integrating both sides in \(t\) against \(e^{-st}\) gives \(2U(s)/s^2\) on the right. Hence \(\operatorname{Var}D(0,t]=t\) implies \(U(s)=1/s\). If only \(\operatorname{Var}D(0,t]=c t\), the same equation gives \(U(s)=1/s+(c-1)/2\), while \(U(s)\le G(s)/(1-G(s))\to0\) as \(s\to\infty\) because \(B>0\). Thus \(c=1\) in that case too.

The stationary departure-indexed post-service count \(n\) moves at the next departure to \((n-1)_++A\), with \(A\) the arrivals during the new service, conditional law Poisson with its service length as mean. If \(n=0\) the initial new arrival starts the service and is not counted in \(A\). All unfinished waiting service marks are still fresh when needed, since FCFS has not inspected them. Stationarity at a typical departure is preserved by shifting to the next departure. This is also immediate by counting consecutive departure-index pairs in a regenerative cycle, placing a successor from the next cycle when necessary. If \(\pi_0=\Pi(0)\), the embedded recursion yields
\[
 \Pi(z)=G(1-z)\big(\pi_0+(\Pi(z)-\pi_0)/z\big),\qquad
 \Pi(z)=\frac{(1-\rho)(1-z)G(1-z)}{G(1-z)-z}\quad(0<z<1).                    \tag{1}
\]
Here \(G(1-z)-z\ge(1-\rho)(1-z)>0\); sending \(z\uparrow1\) in the solved formula gives \(\pi_0=1-\rho\).

For \(s>0\) let \(z=z(s)\) be the unique root in \((0,1)\) of
\[
 z=G(s+1-z).
\]
Existence follows from endpoint signs and uniqueness from the Lipschitz constant \(\rho<1\) of the right-hand side. (Equivalently it is the busy-period transform.) Let \(U_n(s)\) be the expected discounted sum of future departures when \(n\) remain immediately after a departure. The first-step equations are
\[
 U_n=G(s)+\mathbb E[e^{-sB}U_{n-1+A}],\quad n\ge1,\qquad
 U_0=\frac{U_1}{1+s}.
\]
The latter waits for an independent exponential arrival. The equations are a contraction with factor at most \(G(s)<1\) on bounded sequences; the actual sum is bounded by \(\sum_{j\ge1}G(s)^j\) by discarding all idle times. The solution is
\[
 U_n(s)=\frac{G(s)}{1-G(s)}
      \left(1-\frac{s}{s+1-z}z^n\right).
\]
Indeed on \(\{n\ge1\}\), \(\mathbb E[e^{-sB}z^{n-1+A}]=z^{n-1}G(s+1-z)=z^n\); the coefficient is exactly the one required by the boundary \(n=0\). Averaging over \(\Pi\) gives Daley's formula in the equivalent Palm form
\[
 U(s)=\frac{G(s)}{1-G(s)}
             \left(1-\frac{s}{s+1-z}\Pi(z)\right).                            \tag{2}
\]

## 2. A positive splitting equation and its rigidity

Define
\[
 h(v)=\frac{1/G(v)-1}{v},\qquad f(v)=h(v)-\rho,\qquad a(v)=1-G(v).
\]
For every \(v>0\), \(0<a(v)\le\rho v<v\), and \(s=v-a(v)>0\) with \(z=G(v)=1-a(v)\) is precisely the \(s,z\) relation in (2). The map \(v\mapsto v-a(v)\) is strictly increasing onto \((0,\infty)\), since \(a\) has Lipschitz constant at most \(\rho\) and \(a(0)=0\). The assumption \(U(s)=1/s\) rewrites (2) as
\[
 h(s)=1-\frac{s}{v}\Pi(z).
\]
By (1), \(\Pi(z)=(1-\rho)/(1-z h(a))\). Also \(s/v=1-z h(v)\). Substituting both identities gives
\[
 f(s)=z\Pi(z)(f(v)-f(a)).
\]
Equivalently,
\[
 \boxed{ f(v)=f(a(v))+\beta(v) f(v-a(v)),\qquad
      \beta(v)=\frac1{(1-a(v))\Pi(1-a(v))}>1. }                               \tag{3}
\]
This positive split into two strictly smaller arguments is the rigidity mechanism. From the equation for \(h(s)\) and \(B>0\) we have \(f(s)\to0\) at infinity: \(z=G(s+1-z)\to0\), \(s/v\to1\), and \(\Pi(0)=1-\rho\).

We first determine its first-order behavior without any moment assumption. Let \(D(v)=G(v)-1+\rho v\). The second-order integral remainder gives
\[
 \frac{D(v)}{v^2}=\mathbb E\left[B^2\int_0^1(1-r)e^{-rvB}\,dr\right]
       \longrightarrow \tfrac12\mathbb EB^2 \quad(v\downarrow0),
\]
including \(+\infty\) by monotone convergence. Thus
\[
 \frac{f(v)}v=\frac{\rho(1-G(v))/v-D(v)/v^2}{G(v)}
     \longrightarrow \rho^2-\tfrac12\mathbb EB^2 .                          \tag{4}
\]
If the limit were nonzero or \(-\infty\), \(f\) would have strict constant sign near zero. This sign propagates to all \(v\) by (3): on any compact interval of positive sizes \([\epsilon,V]\), both children are smaller than the parent by at least \(\inf_{[\epsilon,V]}\min(a(v),v-a(v))>0\), so the splitting tree reaches sizes below \(\epsilon\) at finite depth. Positivity of the two coefficients then propagates a strict sign. Starting from any \(s_0>0\), define \(s_{j+1}-a(s_{j+1})=s_j\); \(s_{j+1}-s_j=a(s_{j+1})\ge a(s_0)>0\), so \(s_j\to\infty\). A strict common sign and \(\beta>1\) imply \(|f(s_{j+1})|\ge |f(s_j)|>0\), contradicting \(f(\infty)=0\).

We are left with \(\mathbb EB^2=2\rho^2\), and \(u(v)=f(v)/v\to0\) at zero. The formula for \(\Pi\) gives
\[
 \beta(v)=1+\frac{a(v)/(1-a(v))-f(a(v))}{1-\rho}
         =1+O(v)\qquad(v\downarrow0).
\]
Since \(a(v)/v\to\rho\in(0,1)\), both children in (3) are at most \(r v\) for some \(r<1\) and every sufficiently small \(v>0\). Dividing (3) by \(v\) gives
\[
 |u(v)|\le(1+Cv)\max\{|u(a(v))|,|u(v-a(v))|\}.
\]
After \(j\) levels, the product of the coefficient bounds is at most
\(\exp(Cv/(1-r))\), and all descendants have size at most \(r^jv\). Their supremum of \(|u|\) tends to zero. Hence \(f\) vanishes in a neighborhood of zero, and the same finite-depth propagation in (3) shows it vanishes everywhere. Therefore \(G(v)=(1+\rho v)^{-1}\), which by uniqueness of Laplace transforms is the exponential service law of the required mean. This completes the stated characterization.
