# An independent macroscopic noise reserve in the genuine Durfee coupling

**Status.** Research-branch proof, before fixing partition area. This is a coupling modification: changing *only a readout* after sampling the arrays would be invalid. The independent channel below is built into the Gaussian cells from which the original geometric counts are actually drawn. No discretionary change is made to their law or to the reference survival test.

## Modify the sampler, not its target

For every original cell \(1\le i\le d\), take independent standard white cell increments \(\xi_i,\zeta_i,S_i\) from difference, reserve and sum sheets respectively. The reference wall \(A_D\) monitors the first *continuous white sheet* only. Put
\[
 b_i=\begin{cases}0 & i^2\le d,\\ i/(d+1)&i^2>d,\end{cases}
 \quad a_i=\sqrt{1-b_i^2},\qquad \tilde\xi_i=a_i\xi_i+b_i\zeta_i.
\]
At heat \(h_i=i/M\), feed the *actual* two local geometric samplers the variance-matched Gaussian cells
\[
  \sigma(h_i)(S_i-\tilde\xi_i)/\sqrt2,\qquad
  \sigma(h_i)(S_i+\tilde\xi_i)/\sqrt2.
\]
Give each sampler its own ordinary independent uniform. Each \(\tilde\xi_i\) is a standard Gaussian; cells at distinct indices are still independent; the last orthogonal difference/sum change produces two independent exact-variance Gaussian vectors. Consequently the whole base measure of the decoded geometric pair is precisely the original Gibbs product. After conditioning on \(A_D\) the geometric wings need not be independent; only \(\zeta,S\) and the auxiliary uniforms remain independent of the **reference**.

A measured record of a dyadic interval of the \(\xi\) sheet already satisfies the relative local \(L^2\) domination (5). Tensor that inequality twice with independent ordinary data \((\zeta,S)\); pull it through the measurable cellwise map and the genuine sampler. This is the same proof as for the unrotated physical packets. It gives the same \(L^{1/2-1/192}\) local error at all monitored walls using one common selection of the sampler. For stable early cells \(i^2\le d\), no reserve rotation occurs, in particular on any prescribed finite entrance packet once \(d\) is sufficiently large.

## The comparison to the *unrotated* reference is still summable

Ordinarily \(0\le 1-a_i\le b_i\), and for \(h_i\le1\) the exact thermal bound is \(|\sigma(h_i)-1|\le h_i\), \(0<\sigma(h_i)\le2\). Hence
\[
|\sigma(h_i)a_i-1|\le h_i+b_i,\qquad |\sigma(h_i)b_i|\le2b_i.
\]
On a packet \([L,2L)\), for every \(M\ge d\) both are \(O(L/d)\). Apply the existing all-threshold Gaussian curve envelope *separately* to the \(\xi\) and \(\zeta\) vectors with precisely these two coefficient sequences. Their contribution is \(O_p(\sqrt{L}\, L/d)\) before the factor \(\min(1,k/L)\). For the \(\xi\)-term transfer to the true wall by (5); the reserve term already has its ordinary law. Thus [the sharp two-sided order and soft-wall escape](R007-SHARP-ORDINARY-ORDER.md) hold on this very same coupling. Far from the terminal end these extra costs decrease geometrically; the wall does not have to pay a constant error on an increasing number of blocks.

## A finite, uniform macro anti-concentration bound

Fix \(0<a\le1\) and consider an arbitrary nonempty finite collection of true macro cuts \(k\ge ad\). Choose a full physical dyadic packet \(I=[L,2L)\) with \(ad/8<L\le ad/4\). For all large \(d\), \(L^2>d\). Every such cut gives weight exactly one to the whole selected packet. On \(I\) alone replace the actual centered geometric charge by the coupled, rotated, variance-matched Gaussian charge. This incurs a single error of size \(o(\sqrt d)\) in probability relative to \(A_D\): its raw packet size is \(O_p(\sqrt L L^{-1/192})\). *All* the macro cuts use exactly the same replacement and same error. All other decoded packets, the retained sheet, all uniforms, and the original cuts outside this replacement are left untouched.

In the modified macro readout normalized by \(\sqrt d\), the \(\zeta\)-cells on \(I\) contribute the **same Gaussian** to every cut:
\[
 G_I=\frac{\sqrt2}{\sqrt d}\sum_{i\in I}\sigma(i/M)b_i\zeta_i.
\]
The remaining terms use no \(\zeta\)-cell on \(I\): other packets are generated from their own physical white windows and uniforms, while the replacement on \(I\) used its exact Gaussian **charge**. Thus \(G_I\) is independent of the *joint* remaining environment, including the complete event \(A_D\), not merely independent of each cut marginally. Its variance is at least \(c a^3>0\), uniformly for all large \(d\) and \(M\ge d\): \(L/d>a/8\), \(b_i\ge a/16\) on \(I\), and \(\sigma(i/M)\ge e^{-1/2}\). These constants do not deteriorate when \(d/M\to0\).

Conditional on that environment, the minimum of all the modified macro cuts is a random offset plus \(G_I\). The conditional probability of a strip of width \(2\delta\) is therefore at most \(C a^{-3/2}\delta\), irrespective of the number of cuts and the other packet values. For the unmodified original normalized cuts this yields
\[
 \limsup_{d\to\infty}\ \sup_{M\ge d}\ 
 \frac{\Pr(A_D\ \cap\ \{|\min_{k\in\mathcal K}\! H(k)/\sqrt d|\le\delta\})}
      {\Pr(A_D)}
 \ \le C a^{-3/2}\delta ,
\]
uniformly over nonempty \(\mathcal K\subseteq\{\lceil ad\rceil,\ldots,d\}\). First allow a positive replacement tolerance, use the relative moment bound for its complement, then send the tolerance to zero. A deterministic cut-dependent subtraction, such as \(k/M\), does not affect the scalar common-shift argument. No conditional local CLT or assumption on unobserved Gaussian exterior variables is used.

**Why this matters.** One can now pass from fixed compact-cap convergence of bounded smooth endpoint tests to the original simultaneous macro sign event. The error from an omitted lower fraction of cells is taken to zero before the width \(\delta\); the bound above is independent of that truncation. No deletion of monitored tests, no curvature calculation for \(\sigma\), and no appeal to atomlessness of an infinite-horizon conditioned measure is needed. This is a simplification of the endpoint argument, not an independent-ownership claim or a complete fixed-area Lean result.
