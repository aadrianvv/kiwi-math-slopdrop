# Pruss's two half-line rearrangement problems: lifetime counterexamples and a Green-function theorem

**Status.** Research manuscript; the proof and exact short witness have been independently replayed within the project.

[A. R. Pruss, *One-dimensional random walks, decreasing rearrangements and discrete Steiner symmetrization*, Ann. IHP 33 (1997), pp. 83–112](https://numdam.org/item/AIHPB_1997__33_1_83_0.pdf#page=6), printed p. 87, asks: (1) whether the survival-time stochastic order of Theorem 3 extends to every right-biased nontrivial walk; (2) whether the expected payoff of a subharmonic function of the killing location increases under decreasing rearrangement. We give a negative answer to (1) at **each** right bias, and a positive answer to (2) in all cases where the printed payoff is defined, with an explicit convention for no killing. The pointwise surviving-occupation comparison is stronger than the payoff statement. Pruss's later [1999 difference-equation paper](https://doi.org/10.1006/aama.1998.0636) concerns symmetrized convex means, and his [2001 Green-function paper](https://dlibra.umcs.lublin.pl/Content/23450/PDF/czas4050_55_2001_12.pdf) develops convolution-based circular/Steiner comparisons, citing the 1997 paper for a distinct safe-passage result (Remark 4.2). Targeted searches of these papers, the two problem wordings, and the benchmark/main repository found no exact prior for the present answers. No claim about the continuous radial conjecture or Open Problem 3 is made.

## 1. Model and statements

Start \(R_0=1\) on the positive integers. The walk moves right with probability \(p\), left with probability \(q=1-p\), with an attempted left move from 1 staying at 1. At time \(t\), before the next move, it independently survives with probability \(s_{R_t}\in[0,1]\). Let \(L_s\) be the first failed time, starting tests at time zero. Use the order-statistic convention \(s^*_k=\sup_{i_1<\cdots<i_k}\min_j s_{i_j}\) for the infinite decreasing rearrangement; it agrees with the sorted sequence whenever that enumeration exists, and is the increasing limit of the finite rearrangements of \(s_1,\ldots,s_m\) padded by zeros.

For every \(p\in(1/2,1)\) there is a finite-supported \(s\) with \(\Pr(L_s>n)>\Pr(L_{s^*}>n)\) for all sufficiently large \(n\). Together with Pruss's theorem for \(p\le1/2\) and the deterministic \(p=1\) case, this classifies the biases for which the survival order holds for every \(s,n\).

For **every** \(p\in[0,1]\), every \(s\), and every \(k\ge1\), the surviving occupation satisfies
\[
G_s(k):=\mathbb E_1\sum_{t<L_s}{\bf1}_{\{R_t=k\}}\ \le\ G_{s^*}(k). \tag{1}
\]
In particular \(\mathbb E L_s\le\mathbb E L_{s^*}\), despite failure of the survival tail order. The same coordinatewise order holds for all geometric discounts: for \(0<b<1\), apply (1) to \(b s\) and divide by \(b\) to compare \(\mathbb E\sum_{t<L_s}b^t{\bf1}_{\{R_t=k\}}\).

If \(p>0\) and \(\Phi\) is a real-valued function on the positive integers with
\[
\Phi(j)\le q\Phi(j-1)+p\Phi(j+1)\quad(j\ge1),\qquad \Phi(0)=\Phi(1),
\]
then \(\mathbb E\Phi(R_{L_s})\le\mathbb E\Phi(R_{L_{s^*}})\), with expectations allowed to be \(+\infty\). When there is no kill we assign the payoff \(\Phi(\infty)=\sup_j\Phi(j)\). This extra convention is needed only for the otherwise undefined no-kill payoff; at \(p=0\) the constant trajectory has terminal location 1 in every case.

## 2. Survival reversal for every right bias

Assume \(1/2<p<1\). On a positive support \([m]\) let \(P\) be the substochastic transition matrix ignoring moves out of \([m]\), and \(S=\operatorname{diag}(s_1,\ldots,s_m)\). Then survival through time \(n\) from 1 is \(e_1^{\mathsf T}(SP)^n S{\bf1}\). The restriction \(P\) is reversible with positive weights proportional to \((p/q)^{i-1}\). Its symmetric similar matrix \(A\) has off-diagonal neighbors of weight \(t=\sqrt{pq}\), a single nonzero diagonal entry \(q\) at 1, and no other entries. Thus \(SP\) is similar to \(S^{1/2}AS^{1/2}\).

At the baseline \(S=aI\) for \(0<a<1\), let \(\Lambda\) and \(u\) be the top eigenvalue and positive unit Perron vector of \(A\). Adding the nonnegative diagonal to the usual path matrix gives \(\Lambda\ge2t\cos(\pi/(m+1))\). Since \(t>q\), choose \(m\) large enough that \(\Lambda>q+t\). The first eigenvector equation yields \(u_2=(\Lambda-q)u_1/t>u_1\). At \(s_i=a\) the derivative of the simple top eigenvalue of \(S^{1/2} A S^{1/2}\) with respect to \(s_j\) is
\[
\tfrac12 u^{\mathsf T}(E_{jj}A+AE_{jj})u=\Lambda u_j^2.
\]
Raise only \(s_2\) to \(a+\epsilon\), with \(\epsilon>0\) sufficiently small and \(a+\epsilon\le1\). Its decreasing rearrangement raises only \(s_1\). The original killed matrix has strictly larger spectral radius by the derivative comparison. Each matrix is primitive because the path entries are positive and there is a hold at 1; its left and right Perron vectors are strictly positive. In the survival expression both Perron prefactors are positive. Thus the original survival probability is eventually strictly larger.

For an exact short witness take \(p=9/10\), \(s=(3/4,1,3/4,0,\ldots)\) and \(n=4\). Multiply position probabilities after the time \(n\) test by \(4^{n+1}10^n\). In integer variables start at \((3,0,0)\) and at each step distribute from site \(i\) to \(i+1\) with weight \(9\) (omit steps to 4) and to \(\max(1,i-1)\) with weight \(1\), then multiply the entries by \((3,4,3)\). The final vector is \((78975,107892,656100)\). For the sorted tuple start at \((4,0,0)\) and multiply by \((4,3,3)\), giving \((103408,135216,597780)\). The probability difference is \(6563/10240000>0\).

## 3. Pointwise Green occupation

It suffices initially to take \(0<p<1\) and \(s_i=0\) for \(i>m\), with \(1\le k\le m\). The killed walk on \([m]\) is transient: in \(m\) successive right moves it leaves the interval or is killed, so the substochastic matrix \(Q=SP\) has \(\rho(Q)<1\). Write \(D(s)=\det(I-Q)>0\), and \(D_{>k}(s)\) for the principal determinant on \([k+1,m]\) (the empty determinant is 1). Expanding the relevant tridiagonal cofactor in the inverse gives
\[
G_s(k)=s_k[(I-Q)^{-1}]_{1k}
       = p^{k-1}\left(\prod_{j=1}^k s_j\right)
          \frac{D_{>k}(s)}{D(s)} . \tag{2}
\]
Indeed in the cofactor deleting row \(k\), column \(1\), the first \(k-1\) rows have a triangular block with entries \(-p s_j\) on its diagonal and no entries to the right of that block. The remaining diagonal block is exactly \(I-Q\) on the tail, and the signs cancel.

First sort **only the tail** after \(k\). To see that this increases \(G_s(k)\), let \(R_j\) be the probability from \(j\) of reaching \(j-1\) before any failed test, not testing at the target upon arrival. The recurrence is \(R_j=q s_j/(1-p s_j R_{j+1})\), by repeated excursions from \(j\) to the right. The no-danger return bound is \(R_j\le\min(1,q/p)\). If consecutive survivals \(a\le b\) at \(j,j+1\) are swapped and \(z=R_{j+2}\), the difference in \(R_j\), multiplied by its two positive denominators, is
\[
q(b-a)\big[(1-paz)(1-pbz)-pq\,ab\big]\ge0.
\]
For the sign, \(pz\le\min(p,q)\), so the product is at least \(\max(p,q)^2\ge pq\,ab\). The positive denominators can also be bounded below by \(1-\min(p,q)-pq>0\). Earlier return probabilities inherit the increase by monotonicity of the recurrence. At \(k\), the first safe-arrival probability (before its own test) is unchanged by altering the tail. After each survival at \(k\), return to \(k\) before failure has probability \(q\ell+pR_{k+1}\), where \(\ell\) is the left-side safe-return probability, unchanged by the tail (and \(\ell=1\) for the hold at 1). Summing the resulting geometric occupation with survival factor \(s_k\) proves the claimed increase. Adjacent interchanges give the whole tail sort.

Let \(\widehat s\) denote the tail-sorted list with the original prefix. In (2), the prefix product increases upon passing from \(\widehat s\) to \(s^*\), and each ordered tail coordinate weakly decreases: the global tail consists of the smallest \(m-k\) entries. The principal determinant of that tail is nonincreasing in each tail survival, since on the transient tail the inverse of \(I-Q_{>k}\) is entrywise nonnegative; Jacobi's derivative is \(-D_{>k}\operatorname{tr}((I-Q_{>k})^{-1}\partial Q_{>k})\le0\). Thus the numerator in (2) increases. For the full denominator use [Pruss's Theorem 1, printed p. 85](https://numdam.org/item/AIHPB_1997__33_1_83_0.pdf#page=4): decreasing rearrangement increases the probability of reaching \(m+1\) safely. That probability is \(pG_s(m)=p^m(\prod_{j=1}^m s_j)/D(s)\), since there can be only one safe departure from \(m\) to \(m+1\) before the first kill outside. If all entries are positive, the invariant product cancels and gives \(D(s^*)\le D(\widehat s)\); if any entries vanish, replace zeros by a small positive number and use continuity of the sorted list and determinants. This finishes the comparison with the fully sorted list.

For infinite lists, truncate the original list to \([m]\) by setting all later survivals to zero. It and its decreasing rearrangement both increase to their corresponding infinite profiles. Coupling with common walk paths and independent uniform tests gives monotone convergence of surviving occupations (at each finite time almost surely no threshold is met exactly). This proves (1) without a summability assumption. If \(p=0\) only site 1 is visited and the geometric surviving count increases with \(s_1\); if \(p=1\) the number of surviving visits at \(k\) is the zero-or-one survival event of probability \(\prod_{i=1}^k s_i\). These give the endpoint cases.

## 4. Subharmonic payoffs at the killing point

Let \(0<p<1\), \(\rho=q/p\). For \(k\ge1\) define \(h_k(j)=0\) for \(j\le k\) and \(h_k(j)=\sum_{a=0}^{j-k-1}\rho^a\) for \(j>k\). It is harmonic strictly above \(k\), and its generator \(P h_k-h_k\) is \(p\,1_{\{j=k\}}\) (including the reflected boundary). For \(d_j=\Phi(j)-\Phi(j-1)\) the assumption says \(d_1=0\) and \(d_{j+1}\ge\rho d_j\). Consequently \(\Phi\) is nondecreasing and
\[
\Phi(j)=\Phi(1)+\sum_{k\ge1} c_k h_k(j),\qquad c_k=d_{k+1}-\rho d_k\ge0.
\tag{3}
\]
Check this by subtracting consecutive terms: \(d_{j+1}=\rho d_j+c_j\).

Suppose \(\prod_{j>k} s_j=0\) for every \(k\). Starting at \(k+1\), stop at the next arrival at \(k\), a failed test, or the first arrival at \(M>k+1\), not testing at an arrival boundary beforehand. Optional stopping of the bounded harmonic function on \([k,M]\) gives expected \(h_k\)-value 1. Killing tests are independent of the next step, so the random stopping rule within this finite interval is valid. The term from arrival at \(k\) vanishes. The term from arrival at \(M\) before killing is at most
\[
h_k(M)\Pr_{k+1}(T_M<T_k)\prod_{j=k+1}^{M-1}s_j
=\prod_{j=k+1}^{M-1}s_j .
\]
Here conditional on an underlying walk path reaching \(M\) first one must at least survive the first test at every intermediate site; and without killing the gambler's ruin identity follows by stopping \(h_k\) at the two boundaries. The product tends to zero. Monotone convergence of the nonnegative payoff contributed by kills before either boundary proves that one right excursion, started from \(k+1\), contributes expected payoff exactly 1 from a kill before returning to \(k\).

Starting at 1, any nonzero \(h_k\)-payoff from a kill arises during a unique excursion initiated by a surviving right departure from \(k\). At every surviving visit to \(k\), the next jump is right with probability \(p\) and such an ensuing excursion has the payoff expectation just computed, by the Markov property and independent fresh tests. Summing the nonnegative contributions over all departure times by Tonelli gives \(\mathbb E h_k(R_{L_s})=pG_s(k)\). On the product-zero profiles there is almost surely a kill: in the right-transient case the walk traverses all levels, and in the recurrent case it repeatedly visits any site where \(s_j<1\). Equations (1), (3) and Tonelli now give the proposed payoff inequality without assuming integrability of the lifetime or the subharmonic payoff.

If \(\limsup_j s_j<1\), the product-zero condition holds for both profiles; this is the entire case where \(s^*\) is not identically one under the stated order-statistic convention. If \(s^*\equiv1\), it never kills, so on this exceptional case the printed expression requires the stated no-kill convention, with which its payoff dominates any value of the nondecreasing \(\Phi\). The \(p=0\) case was described above. For \(p=1\) the path is deterministic, \(R_{L_s}=1+L_s\) including the extended convention, and the survival order follows from prefix products; the subharmonic condition is precisely monotonicity, so the payoff inequality follows. These arguments concern only the discrete half-line filtration and do not extrapolate to continuum symmetrization.
