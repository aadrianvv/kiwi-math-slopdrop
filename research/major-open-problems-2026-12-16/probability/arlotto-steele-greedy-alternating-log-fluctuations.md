# The logarithmic fluctuation scale of greedy online alternating selection

Research draft, 18 December 2026. Same package as the exact positive-threshold variance for Arlotto–Steele's 2014 optimal-policy CLT, but this note concerns a different policy.

[Arlotto–Chen–Shepp–Steele, *Online Selection of Alternating Subsequences from a Random Sample* (2011), p. 1116](https://people.duke.edu/~aa249/ArlottoChenSheppSteele-Alternating-JAP-2011.pdf#page=3) observe that the purely greedy policy (accept every feasible observation) and the maximally timid policy (alternate between the two half intervals) have the same first-order rate \(1/2\). Their fluctuations are markedly different. The timid policy has binomial count, whereas the zero-threshold greedy policy with \(A_n\) selections by time \(n\), starting with the usual reflected state zero, satisfies
\[
\frac{2(A_n-n/2)}{\sqrt{n\log n}}\ \Longrightarrow\ N(0,1),
 \qquad \operatorname{Var}(A_n)\sim \tfrac12 n\log n .
\tag{1}
\]
The scaled variance in the displayed CLT tends to \(2\), not to \(1\): this is a convergence-in-law result, not convergence of second moments. The 2014 CLT is for the distinct *mean-optimal* rule with positive limiting threshold and \(\sqrt n\) scaling. A targeted search did not locate the greedy fluctuation law or its variance equivalent.

## 1. Exact stationary covariance

Use the reflected state convention of [Arlotto–Steele (2014), equations (34)–(35)](https://people.duke.edu/~aa249/Arlotto-Steele-AlternatingCLT-AAP-2014.pdf#page=15), with the threshold set to zero, so that from state \(y\) a fresh uniform \(X\) is accepted if \(X\ge y\), with new state \(1-X\), and otherwise the state stays at \(y\). The uniforms remain iid after reflection because its decision uses only the past. At observation times the state kernel is
\[
(Pg)(y)=yg(y)+\int_0^{1-y}g(z)\,dz
\]
and the uniform law on \([0,1]\) is stationary, by symmetry of the off-diagonal accepted-transition rule. Use this stationary start for the moment. If \(I_j\) is the indicator of acceptance at step \(j\), its conditional mean given the state on either side of that step is \(1-y\) by the same kernel symmetry. Thus for \(f(y)=1/2-y\) and \(k\ge1\),
\[
\operatorname{Cov}(I_j,I_{j+k})=\langle f,P^{k-1}f\rangle .
\tag{2}
\]
The inner product here is against Lebesgue measure on \([0,1]\).

For \(0\le t<1\), let \(g=(I-tP)^{-1}f\), defined by its uniformly convergent geometric series of continuous functions, and \(M(y)=1-ty\). The equation
\[
 M(y)g(y)-t\int_0^{1-y}g(z)\,dz=f(y)
\]
gives differentiability on \((0,1)\) and \(M(y)g'(y)=t(g(y)-g(1-y))-1\). Put \(D(y)=g(y)-g(1-y)\). The two reflected equations show
\[
 \bigl(M(y)M(1-y)D(y)\bigr)'=-(M(y)+M(1-y))=-(2-t).
\]
Using \(D(1/2)=0\), antisymmetry of \(f\), and the constant sum of the two \(M\)'s gives
\[
 \langle f,(I-tP)^{-1}f\rangle
   =\tfrac12\int_0^1 f(y)D(y)\,dy
   =\tfrac12\int_0^1 f(y)^2\Bigl(\frac1{M(y)}+\frac1{M(1-y)}\Bigr)dy
   =\int_0^1\frac{(1/2-y)^2}{1-ty}\,dy .
\]
Comparing power series and using (2) gives the exact stationary covariance
\[
 \operatorname{Cov}(I_j,I_{j+k})
    =\int_0^1(1/2-y)^2y^{k-1}\,dy
    =\frac{1}{4k}-\frac{1}{(k+1)(k+2)} \quad(k\ge1).
\tag{3}
\]
Accordingly the stationary count has variance
\(n/4+2\sum_{k=1}^{n-1}(n-k)\operatorname{Cov}(I_j,I_{j+k})
 =\tfrac12 n\log n+O(n)\).

To transfer variance to the usual start \(0\), couple the two state paths using the same fresh uniforms, with the other initial state independent uniform. The paths coalesce whenever both accept. At the first observation the zero-start path accepts; if the other does not, the two states then have sum greater than one. Whenever two ordered states \(y\le z\) have \(y+z\ge1\), the upper state \(z\) remains fixed until both accept: a lone acceptance has \(X\in[y,z)\), changes the lower state to \(1-X\le z\), and preserves sum at least one. Thus the coalescence time \(C\), if not equal to \(1\), has remaining tail bounded by the powers of the maximum of the stationary initial uniform and \(1-X_1\), which are independent uniforms. In particular \(\mathbb P(C>n)\le2/(n+1)\) for \(n\ge1\). The count difference is at most \(C\wedge n\); its second moment is \(O(n)\) by summing these tails. The two centered count standard deviations therefore differ by \(O(\sqrt n)\), which proves the variance equivalent in (1). The mean difference is \(O(\log(n+1))\), but this bound is not needed for the time inversion below.

## 2. Embedded selections and the exact duration of a regenerative block

Let \(Y_i\) be the reflected state just after the \(i\)-th acceptance, with \(Y_0\) the initial state. On \(y<1\) the embedded chain has kernel
\[
 \widehat P(y,dz)=\frac{{\bf1}_{\{0\le z\le1-y\}}}{1-y}\,dz .
\]
The state \(1\) is not reached from such a start. Given \(Y_{i-1}=y\), the waiting time \(G_i\) in observations until acceptance is geometric of parameter \(1-y\), independent of \(Y_i\) conditionally on \(y\). The embedded invariant probability is \(\widehat\pi(dy)=2(1-y)\,dy\), again by symmetry of the joint transition measure. Under this law,
\[
 \mathbb P(G_i>x)=\frac{2}{(\lfloor x\rfloor+1)(\lfloor x\rfloor+2)}
       \sim 2/x^2,\qquad \mathbb E G_i=2 .
\tag{4}
\]

When \(y\le1/2\), the embedded transition dominates a half of the uniform law on \([0,1/2]\). Implement it by an independent fair coin choosing this uniform component on success, and the residual kernel on failure, independently of the current wait conditionally on \(y\). From \(y>1/2\) the next state belongs to \([0,1/2]\) surely. Thus a success occurs within two embedded steps with probability at least \(1/2\) from every state. The two-step kernel also minorizes a quarter of the uniform law on \([0,1/2]\), since from a state \(y\le1/2\) the next state is in this interval with probability at least \(1/2\). In particular \(\widehat\pi\) is the unique invariant law. The successive successful transitions furnish iid cycles after the first success, each started in a fresh uniform state on \([0,1/2]\). Count the waiting time of the transition that regenerates in the cycle that it ends. If \(L\) is the number of acceptances in a cycle, \(L\) has an exponential tail. Put \(a=\mathbb E L\) and \(H=\sum_{i=1}^L G_i\), the physical duration of the cycle.

The expected embedded occupation measure in one cycle, divided by \(a\), is \(\widehat\pi\). Indeed the start and final embedded states have the same law, and expectation of \(\sum_{i=0}^{L-1}(\widehat P h(Y_i)-h(Y_i))\) vanishes by telescoping for every bounded \(h\): the event \(i<L\) is known before the next transition. The normalized expected occupation measure is therefore invariant. Conditional waits and monotone convergence show \(\mathbb E H=2a\) and, if \(Z_u=\sum_{i=1}^L{\bf1}_{\{G_i>u\}}\),
\[
 \mathbb E Z_u=a\,\mathbb P_{\widehat\pi}(G_1>u)\sim 2a/u^2 .
\tag{5}
\]

We claim the full cycle has the same leading tail:
\[
 \mathbb P(H>x)\sim 2a/x^2 .
\tag{6}
\]
First, from an arbitrary embedded state before a transition, the waiting time *after that transition* exceeds \(u\ge1\) with probability at most \(C/u\), uniformly in the state. For an initial state \(\le1/2\), the next-state density is at most \(2\) and \(\int_0^1 y^{\lfloor u\rfloor}dy\le1/u\); for an initial state \(>1/2\), the next state is at most \(1/2\), giving an exponential bound. For \(j>i\), the same \(C/u\) bound holds for \(G_j\) after conditioning on the pre-transition history of \(i\) and on the value of \(G_i\), since the \(i\)-th transition is conditionally independent of its wait. These bounds ignore whether a regeneration occurs between \(i\) and \(j\); the embedded path may just be continued. As \(i\le L\) is already known before the \(i\)-th transition, the expected number of pairs \(i<j\le L\wedge K\) with both waits \(>u\) is at most
\[
 (CK/u)\,\mathbb E Z_u=O(K/u^3).
\tag{7}
\]
Choose \(K\) of order \(\log x\) with a large constant so that \(\mathbb E[L;L>K]=o(x^{-2})\). Equations (5) and (7) at \(u=x\) then show that the cycle maximum exceeds \(x\) with probability \(\sim2a/x^2\), proving the lower bound in (6). For any fixed \(0<\eta<1\), if \(H>x\), \(L\le K\), and the cycle maximum is at most \((1-\eta)x\), there must be two waits greater than \(\eta x/K\); otherwise the sum is at most \((1-\eta)x+(K-1)\eta x/K<x\). This exceptional probability is \(O_\eta(K^4/x^3)=o(x^{-2})\) by (7). The probability \(L>K\) is also negligible. The upper bound from the maximum at \((1-\eta)x\), followed by \(\eta\downarrow0\), proves (6).

## 3. Calendar inversion and transfer of the CLT

For iid complete cycles \(H_j\), (6) and \(\mathbb EH_j=2a\) imply
\[
 \frac{\sum_{j=1}^m H_j-2am}{\sqrt{2am\log m}}\ \Longrightarrow\ N(0,1).
\tag{8}
\]
For clarity, a centered duration has truncated second moment \(\sim4a\log x\), by tail integration, and a bounded negative tail. At \(x_m=\sqrt{2am\log m}\) the probability of any of \(m\) truncations is \(O(1/\log m)\) and the discarded mean divided by \(x_m\) after \(m\) terms is also \(O(1/\log m)\). Lindeberg for the truncated row follows because the second moment between \(\eta x_m\) and \(x_m\), for fixed \(\eta>0\), is \(o(\log x_m)\). This proves (8) with no finite second-moment assumption.

Let \(C(n)=\max\{m:\sum_{j=1}^m H_j\le n\}\) for a process starting at regeneration. Apply (8) at integer \(m=n/(2a)+z\sqrt{n\log n}/(2a)+O(1)\), using the exact relation \(C(n)<m\) iff the sum of the first \(m\) durations exceeds \(n\). This gives \((2aC(n)-n)/\sqrt{n\log n}\Longrightarrow N(0,1)\). The number of acceptances in the complete cycles is \(\sum_{j=1}^{C(n)}L_j\). Its difference from \(a C(n)\) is \(O_{\mathbb P}(\sqrt n)\) by the maximal inequality for the iid centered \(L_j\) over the first \(n\) cycles, valid also at \(C(n)\le n\). The partial cycle contributes at most \(\max_{j\le n+1}L_j=O_{\mathbb P}(\log n)\). Therefore the acceptance count has the CLT of (1) for a regenerative start.

From initial state zero the first regeneration has a finite embedded length and calendar duration almost surely; a finite mean of that initial calendar duration is not needed. Couple the subsequent process to a fresh regenerative start using the same complete cycles. The change in counts caused by the initial prefix and the random shift of the calendar horizon is bounded by its length plus its duration, because there is at most one acceptance per observation. This finite random difference divided by \(\sqrt{n\log n}\) vanishes in probability. The CLT and the independently computed variance rate now both hold for the stated initial condition.
