# Three longest queues, arbitrarily many stationary polling atoms

Proposed proof, not externally refereed. This is a companion to [the stationary fluid reduction and five-visit example](boon-boxma-winands-longest-queue-fluid-phase-mixture.md) for the dynamic-order question at the end of §4 of [Boon–Boxma–Winands (2011), author PDF p. 7](https://arxiv.org/pdf/1408.0142#page=7). For every integer \(m\ge 2\), an exhaustive **three**-queue Poisson system, with common strictly positive deterministic service and common deterministic setups \(S\to\infty\), has exactly \(m\) distinct atoms in the limiting stationary polling count divided by \(S\) at either of two queues. The period \(2m+1\) is selected by the longest-queue rule, not imposed. The atoms at one queue form an exact geometric ladder. Thus the number of phases visible in an ordinary fixed-queue observation is not bounded by the number of queues, even when the phase-marked fluid orbit is unique. It need not hold that these atoms stay well separated as \(m\) increases. [Olsen (2001)](https://doi.org/10.1017/S026996480115103X) gives the related fixed polling-table theory; the current construction furnishes an endogenous table rather than a new theorem for imposed tables. It is not a claim about numbered cyclic Conjecture 4.2.

## 1. The unique strict cycle

Use labels \(A,B,C\), rates
\[
  \lambda_A=3/2,\qquad \lambda_B=1,\qquad
  \lambda_C=1/(2m-1/2),
\]
and common deterministic service duration \(b=(10^5m^2)^{-1}\), fixed before \(S\to\infty\). Ties and empty-system routing may be as in the companion; the resulting limit is independent of the fixed tie rule. Write \(\Lambda=\sum_i\lambda_i,\ \beta_i=b\lambda_i,\ \rho=b\Lambda\).

Here is the reduction from the companion, with constants. At the completion of a visit let \(a_i\) be the fluid age since the last completion at queue \(i\), that is, the queue's count divided by \(S\lambda_i\) in the limit. Stationary subsequential fluid paths select a longest coordinate \(\lambda_i a_i\); an \(i\)-step takes normalized time
\[
  T_i=\frac{1+\beta_i a_i}{1-\beta_i},
\]
resets \(a_i\) and adds \(T_i\) to every other age. The stationary scaled counts have uniformly bounded fourth moments. On any stationary subsequential fluid path
\(\sum_i\lambda_i a_i\le v_*=3\Lambda/(1-\rho)<18\).
This comes from the conditional one-step total count drift and the conditional laws of large numbers of Poisson increments and one-customer busy periods, as detailed in the companion. Since \(T_i\ge1\) and \(\lambda_C>1/(2m)\), each queue has reset in the previous \(L=36m\) steps. Let \(n_i\) be its age in number of completed visits. Then \(n_i\) are distinct integers, exactly one zero, and
\[
  0\le a_i-n_i\le L\delta,\qquad
  \delta=\frac{b(v_*+\lambda_A)}{1-\beta_A}\le 24b .
\]
Every nonzero score difference \(\lambda_i n_i-\lambda_j n_j\) in this finite age domain has modulus at least \([2(4m-1)]^{-1}\). As
\(2\lambda_A L\delta\le2592mb<[2(4m-1)]^{-1}\), each actual fluid choice is also a maximizer of the integer scores. An allowed update resets its \(n_i\) to zero and increases the other two counts by one.

Every admissible infinite integer-age path with ages bounded by \(L\) selects \(C\) repeatedly, since without a reset its age grows by one each step. After any \(C\)-visit the next two visits must select the two fast queues \(A,B\) in one order: \(C\)'s score is zero at the first decision and is \(\lambda_C<1\) at the second, when the other fast queue has age at least two. After those two visits the fast ages are 0 and 1 and \(n_C=2\). Until the next \(C\)-visit the fast queues have to alternate, and therefore the competing positive fast score is 1 just after \(A\) and \(3/2\) just after \(B\). At all \(C\)-ages below \(2m\) the first of these dominates \(C\)'s score, while at \(2m\) one has \(1<2m\lambda_C<3/2\). Thus the next \(C\)-visit is just after \(A\), at age \(2m\) or \(2m+1\) according to the parity established by the first two fast visits. Immediately after this \(C\) the integer ages of \(A,B,C\) are \((1,2,0)\). In that state \(B\) is the strict maximum, then \(A\) is the strict maximum, and on this parity the next \(C\) comes at age exactly \(2m\). All choices along the resulting unique cycle \(C(BA)^m\) are strict. In particular any ties among transient states can have no effect on stationarity.

The affine fluid map along any word visiting all queues is a contraction in the norm \(\sum_i\lambda_i|a_i|\). Indeed its linear parts are nonnegative. For a nonnegative difference \(d\) between two states propagated with the same fixed labels, an \(i\)-update reduces \(\sum_j\lambda_jd_j\) by
\((1-\rho)\lambda_i d_i/(1-\beta_i)\). At the first \(i\)-update the value of \(d_i\) is at least its starting value, because earlier increments are nonnegative. Summing over the first updates of all three queues gives a contraction factor at most \(\rho<1\); for a general difference apply the same bound to its coordinatewise absolute value. In a stationary path the finite integer graph reaches its unique cycle and the affine contraction pins the exact fluid configuration at each phase, by backward iteration from bounded states. Index stationarity forces uniform phase. Thus all subsequential stationary limits agree, and conditioning on the selected destination \(A\) or \(B\) assigns weight \(1/m\) to each corresponding phase. The phase means and the first two stationary polling moments converge by the uniform fourth-moment bound and positive limiting visit frequencies from the companion.

## 2. The atoms are all different

Write \(z\) for the normalized duration of \(C\), and \(y_j,x_j\) for the successive normalized durations of \(B_j,A_j\), \(j=1,\ldots,m\). The total period duration \(D\) satisfies \(D=2m+1+\rho D\), since the periodic system spends exactly \(2m+1\) units on setups and serves precisely the fluid arriving over the period. As \(C\) is served once in this period, \(z=1+\beta_C D\). Equivalently these equalities result by summing the age identities in the displayed update.

Let \(f_i(t)=(1+\beta_i t)/(1-\beta_i)\), \(F=f_A\circ f_B\). For \(j\ge2\) the preceding visit alone determines each fast age, so \(y_j=f_B(x_{j-1})\) and \(x_j=F(x_{j-1})\). At the join of the period,
\[
 y_1=f_B(x_m+z),\qquad x_1=f_A(z+y_1)=F(x_m)+\eta z,\qquad
 \eta=\frac{\beta_A}{(1-\beta_A)(1-\beta_B)}.
\]
The slope \(r=\beta_A\beta_B/[(1-\beta_A)(1-\beta_B)]\) of \(F\) lies strictly between 0 and 1. Its fixed point is \(x_* =1+2\beta_A/(1-\beta_A-\beta_B)\). In particular
\[
 x_j=x_*+r^{j-1}\frac{\eta z}{1-r^m},\qquad 1\le j\le m.
\]
The polling count divided by \(S\) at \(A_j\) is \(\lambda_A(1+a_A)=\lambda_A+[(1-\beta_A)x_j-1]/b\). Its limiting law is uniform on the \(m\) different values of this formula. The \(B_j\) durations with \(j\ge2\) are also strictly decreasing. The previsit integer age at \(B_1\) is 2, whereas at all the others it is 1. The uniform age error \(L\delta<1\) thus separates \(B_1\)'s polling value from all the others. This proves the asserted exact number of atoms at both fast queues. Every rate and duration in the formulas is finite and rational.

The order and distinctness are robust locally in the parameters. Keep \(m,L\) fixed and change the positive rates and common positive duration sufficiently little. The compact age bound and the finite score gap separating strict pairs from equality in the *original* graph persist as a strict error margin, so every new fluid choice is still allowed by the original graph. The contracting cycle and its phase values vary continuously; for this fixed \(m\) all their strict inequalities persist. No irreducibility or branch choice of the noiseless system is assumed beyond that graph verification.
