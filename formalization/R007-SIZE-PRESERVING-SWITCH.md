# R007: A size-preserving switching proof for the graphical correction

**Scope.** This note gives a separate proof of one asymptotic consequence of R007, without either persistence asymptotic or its leading constant. It does **not** prove the two ranked equivalents for graphicality and comparison. The proof below is mathematical; a native Lean badge is not claimed for its analytic inputs. The stronger logarithmic margin below is not represented as a separate ranked entry or as a priority claim.

Write \(P_n\) for the uniform law on partitions of \(n\), \(C\) for the event that the conjugate dominates the partition, and \(G\) for graphicality. Then, as \(n\to\infty\) through **even** integers,
\[
  0\le 1-\frac{P_n(G)}{P_n(C)}
     =O(n^{-1/4}\sqrt{\log n}).
\]
In fact almost every conjugate-dominated partition of even \(n\) has every Durfee dominance gap at least \(k\lfloor c\log n\rfloor\) at cut \(k\), for some absolute \(c>0\).

## The finite switch, including its inverse multiplicity

Fix a Durfee side \(d\), and use the exact Durfee coordinates of [the ranked manuscript](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/PROOF.md). Write \(X_i,Y_i\) for the unfavorable and favorable wing counts, \(1\le i\le d\). The area is \(d^2+\sum_i i(X_i+Y_i)\). The gap is \(H_k=\sum_i\min(k,i)(Y_i-X_i)\); \(C\) means \(H_k\ge0\) for all \(1\le k\le d\). At even area, \(G\) means \(H_k\ge k\) for the same cuts. For a positive integer \(t\), denote the stronger condition \(H_k\ge tk\) by \(G_t\).

Take \(J_d=\{\lceil d/2\rceil,\ldots,d\}\cap\{1,\ldots,d\}\). Whenever \(j\in J_d\) has \(X_j\ge t\), replace \((X_j,Y_j)\) by \((X_j-t,Y_j+t)\), leaving all other coordinates unchanged. Both size and side are exactly preserved, and all gaps increase by \(2t\min(k,j)\ge tk\). This sends every \(C\) input to \(G_t\). For a specified \(j\) and a specified output, its only possible predecessor adds \(t\) to \(X_j\) and removes \(t\) from \(Y_j\), which requires \(Y_j\ge t\). Some of these predecessors are not in \(C\); we only count an upper bound. Distinct indices may arrive at the same output, which is why we count **marked** switches.

For a fixed area \(n\), let \(A=\{|v|=n\}\) and \(L_X=\#\{j\in J_d:X_j\ge t\}\); define \(L_Y\) likewise. Under any measure giving equal weight to configurations of equal area on the fixed side,
\[
   \mathbf E[1_{A\cap C}L_X\mid d]\ \le\
   \mathbf E[1_{A\cap G_t}L_Y\mid d].                         \tag{S}
\]
No independence is being asserted under \(A\), \(C\), or \(G_t\).

## Occupied coordinates concentrate before conditioning

Set \(M=\sqrt{6n}/\pi,\ q=\exp(-1/M)\). Under the ordinary grand canonical partition law \(Q_q(\lambda)=q^{|\lambda|}/Z(q)\), the two wings conditional on side \(d\) are independent product geometric laws with \(Q_q(X_j\ge t\mid d)=q^{tj}\); the same is true for \(Y\). The conditional means of \(L_X,L_Y\) therefore equal \(m_{d,t}=\sum_{j\in J_d}q^{tj}\).

The lower mass used below is **independent** of the asserted ranked persistence results. If \(p(n)\) denotes the partition count, the Hardy–Ramanujan formula gives \(p(n)\ge c_0\,n^{-1}\exp(\pi\sqrt{2n/3})\). Also
\[
 \log Z(q)=\sum_{j\ge1}-\log(1-e^{-j/M})
     \le M\int_0^\infty-\log(1-e^{-x})\,dx=M\pi^2/6.
\]
The inequality is the right Riemann sum for a decreasing function; the integral follows by expanding the nonnegative logarithmic series and summing \(1/j^2\). Thus \(Q_q(A)\ge c_1 M^{-2}\). Erdős and Richmond's lower bound \(P_n(G)\gg n^{-1/2}\) for even \(n\), and \(G\subseteq C\), now give \(Q_q(A\cap C)\gg M^{-3}\). No first-order local limit theorem or conditioning on a persistence event is used here.

Only sides \(d\le\sqrt n<2M\) can have area \(n\). Fix \(b=(\log 2)/4\). Sides \(d<bM\) have unconditioned total probability \(O(e^{-c_2M})\): the exact side weights \(w_d=q^{d^2}\prod_{i=1}^{d}(1-q^i)^{-2}\) satisfy \(w_{d+1}/w_d=q^{2d+1}/(1-q^{d+1})^2\). Uniformly for \(d\le2bM\), this ratio exceeds \(1+\eta\) for an absolute \(\eta>0\) and all large \(M\), since \(e^{-2b}>1/2\). Compare each \(d<bM\) to \(\lfloor2bM\rfloor\) and sum the resulting geometric tail.

On the remaining sides \(bM\le d\le2M\), for \(t=1\) we have \(m_{d,1}\ge (d/2)e^{-2}\). Each count is a sum of independent Bernoulli variables conditional on the side. Hoeffding gives
\[
  Q_q\bigl(|L_X/m_{d,1}-1|>\delta\mid d\bigr)
    \le 2\exp(-c_3\delta^2 M)
\]
and likewise for \(L_Y\), uniformly on those sides. Also \(L_{X,Y}/m_{d,1}\le e^2\). Take \(\delta=B\sqrt{(\log M)/M}\) with \(B\) large enough for both exceptional tails to be \(O(M^{-6})\). Divide (S) by **its own side's mean** \(m_{d,1}\), then average over the good sides. Away from the exceptional tails the normalized counts are between \(1-\delta\) and \(1+\delta\). Consequently
\[
 (1-\delta)Q_q(A\cap C)\le (1+\delta)Q_q(A\cap G)
                         +O(M^{-6}+e^{-c_2M}).
\]
Divide by \(Q_q(A\cap C)\gg M^{-3}\). Since conditioning \(Q_q\) on \(A\) is exactly \(P_n\), this proves the displayed rate.

## A diverging margin

For example take \(t=\max(1,\lfloor(\log M)/8\rfloor)\). Uniformly on the same good sides, \(q^{tj}\ge e^{-2t}\gg M^{-1/4}\), so \(m_{d,t}\gg M^{3/4}\) and \(L_{X,Y}/m_{d,t}=O(M^{1/4})\). Taking \(\delta=M^{-1/8}\), ordinary additive Hoeffding gives error \(O(\exp(-c_4 M^{1/4}))\): its exponent is \(2\delta^2m_{d,t}^2/|J_d|\gg M^{1/4}\). Equation (S) and the very same polynomial lower mass now give \(P_n(G_t)/P_n(C)\to1\). This is a lower bound on the margin, not an optimal constant or limiting distribution.

## References and limits

- P. Erdős and L. B. Richmond, [On graphical partitions](https://doi.org/10.1007/BF01202789), *Combinatorica* **13** (1993), 57–63. See also the explicit finite bound \(P_n(G)\ge1-p(n-1)/p(n)\) in the introduction to S. Melczer, M. Michelen and S. Mukherjee, [Asymptotic bounds on graphical partitions and partition comparability](https://arxiv.org/abs/2003.12872).
- G. H. Hardy and S. Ramanujan, *Asymptotic formulae in combinatory analysis*, Proc. London Math. Soc. (2) **17** (1918), 75–115. Only the leading estimate for \(p(n)\) is used.
- W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist. Assoc. **58** (1963), 13–30.

The switch does not provide the value or existence of the individual persistence prefactors, an equivalent for \(P_n(C)\), or the comparison equivalent for two independent partitions. It is the relative graphical/conjugate conclusion that is separated from those harder assertions.
