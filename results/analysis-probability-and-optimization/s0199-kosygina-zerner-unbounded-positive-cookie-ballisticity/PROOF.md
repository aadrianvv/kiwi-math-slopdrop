# Arbitrarily many positive cookies: the exact ballistic threshold on \(\mathbb Z\)

At each \(x\in\mathbb Z\) put an iid copy of a random stack \((p_j)_{j\ge1}\) with \(p_j\in[1/2,1]\), not necessarily independent within a stack. On the \(j\)-th visit to \(x\), move right with probability \(p_j\), left otherwise. Assume weak ellipticity: \(\mathbb P(p_j<1\text{ for all }j)>0\) (the weak ellipticity in the other direction is automatic). Put
\[
             \delta=\mathbb E\sum_{j\ge1}(2p_j-1)\in[0,\infty].
\]
The almost-sure deterministic speed \(v\) is **positive exactly when \(\delta>2\)**, and is zero for every \(\delta\le2\). No moment of the stack mass beyond its mean is needed, and no restriction on the tail of the non-placebo cookies is imposed. Moreover, in the ballistic regime truncating each stack after \(K\) cookies and replacing the rest by fair coins gives speeds \(v_K\uparrow v\).

This answers [Kosygina–Zerner, *Excited random walks: results, methods, open problems*, Problem 5.3](https://arxiv.org/pdf/1204.1895#page=20), posed 2012, published 2013: retain iid stacks and weak ellipticity in their Theorem 5.2 but replace bounded stacks by (POS\(_1\)). Their Theorem 4.1 (from Zerner) gives the strong law with \(v\ge0\), independently of bounded stacks; Proposition 4.2 gives monotonicity. The positive-speed implication for \(\delta>2\) already follows by finite truncation and the bounded-stack theorem. The new part is the zero-speed implication including equality and arbitrary infinite-support positive stacks. The nearest prior [Letterhos arXiv:2103.05570](https://arxiv.org/abs/2103.05570) treats recurrence/transience of identical finite-drift stacks, not the ballistic threshold with arbitrary iid positive stacks; periodic and finite-state Markov stacks concern other hypotheses. Targeted searches for earlier answers to Problem 5.3 and the exact nonnegative unbounded-stack scope did not locate one. No claim is made for infinite stacks of both positive and negative cookies.

## 1. The backwards chain and a fair-coin domination

For a single row of the random stack and independent uniform variables, let \(F_m\) be the number of failures before \(m\) successes using success probabilities \(p_j\), and \(G_m\) the same number with fair probabilities, using the same uniforms. Then \(0\le F_m\le G_m\) pathwise, and \(G_m\) is a sum of \(m\) iid geometric-on-\(\mathbb N_0\) variables of mean one and variance two. If the coin stopping time is \(m+F_m\), optional stopping of the sum of toss signs minus its predictable drift gives
\[
  \mathbb E(G_m-F_m)
   =\mathbb E\sum_{j\le m+F_m}(2p_j-1)\le\delta.                       \tag{1}
\]
Indeed, condition on the stack, use bounded martingale differences and a stopping time at most the fair stopping time \(m+G_m\), which has finite mean. The stopped sign sum is \(m-F_m\).

Use independent rows to define the Markov chain \(V\) on \(\mathbb N_0\), started at 0, with update \(V_{\ell+1}=F^{(\ell+1)}_{V_\ell+1}\). The original weak ellipticity makes this chain irreducible: the prescribed pattern of \(k\) failures followed by \(m\) successes has positive probability for any finite \(k,m\). For \(\delta\le2\), writing \(m=z+1\) and \(D_m=G_m-F_m\), we have
\[
 |\mathbb E(V_{\ell+1}-z\mid V_\ell=z)|\le 1,\qquad
 \mathbb E((V_{\ell+1}-z)^2\mid V_\ell=z)\le C(1+z).                 \tag{2}
\]
The first assertion is (1). For the second, on \(G_m\le 3m\) use \(D_m^2\le3mD_m\); the complementary expectation of \(G_m^2\) is exponentially small times a polynomial by the fair negative-binomial exponential tail. Then combine with \(\mathbb E(G_m-z)^2=2z+3\).

For completeness, write \(T_N\) for the first hit of \(N>0\) by the cookie walk. It is finite a.s.: by using fresh independent uniforms at each step, the increments dominate the fair walk's increments individually, since every used \(p_j\ge1/2\). Let \(D_x^{(N)}\) be the number of left departures from \(x\) before \(T_N\). For \(0\le x<N\), the net right traversals of \((x,x+1)\) are one, and the final departure from \(x\) is right. Thus
\[
 D_N^{(N)}=0,\quad D_x^{(N)}=F^{(x)}_{1+D_{x+1}^{(N)}},\qquad
 T_N=N+2\sum_{x\le N}D_x^{(N)}.                                      \tag{3}
\]
The vector read backwards from \(N\) to \(0\) has law \((V_0,\dots,V_N)\). This is the usual downcrossing representation (Kosygina–Zerner §5, immediately after (5.1)); its finite-stack assumption is unnecessary for (3).

## 2. A subharmonic function all the way to \(\delta=2\)

Fix \(\beta=7/4\) and \(f(z)=z^2-(z+1)^\beta\) on the nonnegative axis. This function is globally convex with bounded second derivative, and \(f'(z)>0\) for all large \(z\). For \(m=z+1\), the fair geometric sum gives
\[
 \mathbb E[f(G_m)-f(z)]=4z+3-\beta^2 z^{\beta-1}+o(z^{\beta-1}).       \tag{4}
\]
Indeed the quadratic difference is exactly \(4z+3\). Taylor expanding \((G_m+1)^\beta\) about \(z+1\), the first two terms use mean increment \(1\) and second moment \(2z+3\), giving leading \(\beta+\beta(\beta-1)=\beta^2\). The third-absolute-moment bound \(O(z^{3/2})\) follows from the fourth moment of the independent geometric summands and gives error \(O(z^{\beta-3/2})\) on \(|G_m-z|\le z/2\); the complement is exponentially negligible with polynomial moments.

By convexity, \(f(F_m)\ge f(G_m)-f'(G_m)D_m\). On \(|G_m-z|\le z^{5/8}\), bounded \(f''\) and (1) show
\(\mathbb E[(f'(G_m)-f'(z))D_m\mathbf 1_{\{|G_m-z|\le z^{5/8}\}}]\le O(z^{5/8})\).
On the complementary event, its absolute expectation is smaller than any inverse power of \(z\), since \(D_m\le G_m\), \(f'\) grows at most linearly, and the fair geometric sum has exponential moderate-deviation bounds (exponential Markov with parameter of order \(z^{-3/8}\)). Therefore, for \(\delta\le2\),
\[
 \mathbb E[f(F_m)-f(z)]
 \ \ge\ 4z+3-\beta^2 z^{\beta-1}-2f'(z)+o(z^{\beta-1})
 \ =\ \beta(2-\beta)z^{\beta-1}+o(z^{\beta-1})>0
\]
for all sufficiently large \(z\). Crucially, the inequality uses only the *one-sided* drift deficit \(\mathbb E D_m\le2\); no decay rate for the undisclosed tail of the cookies is assumed.

## 3. Infinite reward before a return to zero

Choose a fixed integer \(a\) beyond which the subharmonic inequality holds, and start at a fixed \(h>a\) with \(f(h)>\max_{0\le z\le a}f(z)\). For \(b>h\), stop \(V\) upon first entering \([0,a]\) or \([b,\infty)\). This exits almost surely, since the finite interval has a uniformly positive one-step chance of reaching zero (already the all-success coin pattern suffices). The overshoot has uniformly bounded conditional squared scale \(b^2\): for a state \(z<b\), condition on reaching the \(b\)-th failure before the \(m=z+1\) successes. The remaining number of failures before the outstanding successes is dominated by a fresh fair \(G_b\), by revealing the full stack and the uniforms only through that \(b\)-th failure, then using fresh uniforms and \(p_j\ge1/2\). Hence
\[
 \mathbb E[F_m^2;\,F_m\ge b]\le C b^2 \mathbb P(F_m\ge b).
\]
This bound applies at the actual exit by summing over first crossing times. It justifies optional stopping by bounded-time stopping followed by dominated convergence (before exit the state lies in a fixed finite set; at exit the square is integrable). Since the low-exit value of \(f\) is at most \(\max_{z\le a}f(z)\), the chance of high exit is at least \(c/b^2\).

Starting from \(b\), there is a uniform positive probability to stay within \([b/2,2b]\) for \(\lfloor\kappa b\rfloor\) generations, for sufficiently small absolute \(\kappa>0\). Stop the increments at the exit from the interval; the total conditional drift in this time has absolute value at most \(\kappa b\), and by (2) the centered sum martingale has quadratic expectation \(O(\kappa b^2)\). The maximal \(L^2\) bound gives probability at least \(1/2\) of fluctuation less than \(b/4\) upon choosing \(\kappa\) small. From any state at least \(b\), monotone coupling of \(F_m\) in \(m\), using common future rows, implies the same probability to stay *above* \(b/2\) for that duration (no upper bound needed there).

Starting from zero there is a fixed positive probability of a one-step jump to \(h\) by weak ellipticity. Combining the probabilities and strong Markov, the sum of \(V_\ell\) before its first positive return to zero is at least \(c_1 b^2\) with probability at least \(c_2 b^{-2}\), for all large integer \(b\). Thus the cycle reward has infinite mean, even when the cycle ends almost surely. If \(V\) is positive recurrent, the iid cycles have finite mean lengths but infinite mean rewards, so \(N^{-1}\sum_{\ell=1}^N V_\ell\to\infty\) a.s., by truncating the rewards in the renewal strong law. If \(V\) is null recurrent or transient, every fixed finite set has zero occupation density a.s., and the same divergence follows. By (3), \(T_N/N\) tends to infinity in probability (the left-of-zero terms in (3) are nonnegative). An almost-sure positive speed would imply \(T_N/N\to1/v<\infty\). The general strong law quoted above therefore gives \(v=0\) for \(\delta\le2\).

## 4. Ballistic regime and truncation convergence

For \(\delta>2\), monotone convergence of the nonnegative drift masses gives a finite \(K_0\) with truncated drift above 2. The bounded-stack theorem gives \(v_{K_0}>0\), and speed monotonicity gives \(v\ge v_K\ge v_{K_0}\) for \(K\ge K_0\). This proves the claimed threshold.

Here is also the precise convergence of these lower bounds. For \(K\ge K_0\), the backwards chain for the truncated schedule is irreducible and positive recurrent with finite stationary mean. This follows either from the bounded-stack theorem's usual backward-chain formula or from (3): a transient or null recurrent chain, or a positive recurrent one with infinite stationary mean, would have divergent empirical mean and contradict the positive speed. For any ballistic stack law with stationary backwards mean \(\mu<\infty\),
\[
                       v=(1+2\mu)^{-1}.                             \tag{5}
\]
Indeed the negative-site contribution in (3) remains bounded almost surely since \(X_n\to+\infty\); the nonnegative contribution divided by \(N\) has law tending to \(\mu\) by the backward chain's ergodic law, while \(T_N/N\to1/v\).

For the approximation, use the same iid stack and uniform rows at all integer times for all truncation levels. For each fixed \(K\ge K_0\), start at zero further and further in the past; the value at any fixed time increases with the past length by monotonicity in the input population. Its limit is finite a.s. and has law \(\pi_K\), the backwards chain's unique invariant law, by ordinary convergence of the irreducible aperiodic positive recurrent chain from zero. These stationary pullback values decrease as \(K\) increases, since adding positive cookies decreases failure counts. Their limit solves the untruncated recursion: integer-valued input at each fixed time eventually stabilizes, and for fixed input the untruncated success stopping time uses finitely many cookies and thus eventually agrees exactly with its truncations. The limit is stationary and depends only on past rows, so its marginal is the unique invariant law \(\pi\) of the irreducible untruncated chain. Its mean is the limit of the truncated stationary means by domination from \(\pi_{K_0}\), whose first moment is finite. Formula (5) now gives \(v_K\uparrow v\).
