# An \(L^2\) law for individual central patience-sorting piles

17 December 2026. Research draft, independently proof-checked.

Let \(S_n(i)\) be the number of cards in pile \(i\) of a uniform random permutation, putting each card on the leftmost pile with a larger top and using zero if pile \(i\) never opens.

**Theorem.** For every \(0<\alpha<2\) and every integer sequence \(i=i(n)\) with \(i/\sqrt n\to\alpha\),
\[
 \frac{S_n(i)}{\sqrt n}\ \longrightarrow\ \alpha\log(2/\alpha)
 \quad\text{in }L^2 .
 \tag{1}
\]
In particular, \(\operatorname{Var}S_n(i)=o(n)\). This proves the exact \(L^1\) statement of [Aldous–Diaconis, *Patience Sorting, Longest Increasing Subsequences and a Continuous Space Analog of the Simple Asymmetric Exclusion Process*, July 8, 1993, §2.3 Conjecture 16, p. 23](https://www.stat.berkeley.edu/users/aldous/Research/OP/patience.pdf#page=23). It is compatible with the separate lower bound \(\operatorname{Var} S_n(i)\ge c_\alpha\sqrt n\), which refutes the more stringent variance assertion of their 1999 Conjecture 11. No exact variance order or fluctuation limit is asserted.

The expectation input is the companion exact central-pile mean (including its Poissonized form). The old 1999 paper, Theorem 12, gives only an integrated shape, not a local law. The dynamical input here is the existing Borodin–Olshanski extended Bessel process, not a new edge-limit theorem: the needed use is a lattice-scale decorrelation of local masses at macroscopically separated, oppositely ordered rectangles. A targeted primary-source search found no prior result proving Conjecture 16 locally; this is not a certificate of priority.

## 1. A counting martingale and uniform gap moments

In the rate-one Poisson square \([0,R]\times[0,R]\), scan chronologically by the second coordinate and use the first coordinate as label. Consider integer \(i=i(R)\) with \(i/R\to\alpha\); take \(R\to\infty\). Write \(L(x,s)\) for the longest increasing chain in \([0,x]\times[0,s]\), and \(Z_R(s)\) for the number of cards put in pile \(i\) by time \(s\). By the standard minimum-ending-label invariant, a new card at \((x,s)\) joins pile \(i\) exactly when the longest strictly southwest chain has length \(i-1\). Set
\[
 D_R(s)=\int_0^R \mathbf1_{\{L(x,s)=i-1\}}\,dx.
\]
This is the gap between tops of piles \(i-1\) and \(i\), both padded by \(R\) when absent. The predictable intensity uses left limits; they do not change the Lebesgue integral. The compensated Poisson integral gives
\[
 Z_R(R)-\int_0^R D_R(s)\,ds = M_R,\qquad
 \mathbb E M_R=0,\qquad
 \mathbb E M_R^2=\mathbb E\int_0^R D_R(s)\,ds=\mathbb E Z_R(R)=O(R).
 \tag{2}
\]
The bound on the last mean follows from the companion exact Poissonized mean at parameter \(R^2\).

For any fixed \(t_*>0\) and integer \(q\ge1\),
\[
 \sup_{t\in[t_*,1]}\mathbb E D_R(Rt)^q\le C_{q,t_*,\alpha}
 \tag{3}
\]
for all large \(R\). To see this, condition on the number \(m\) of points by time \(Rt\), with Poisson mean \(R^2t\). Scan these \(m\) points instead by increasing spatial label, keeping their time order as a uniform permutation, independent of the spatial order statistics. Let \(B_r\) be the scan index that first reaches LIS length \(r\), using \(m+1\) if absent. The gap is the sum of \(B_i-B_{i-1}\) consecutive spatial spacings, including the last spacing to \(R\) if needed. In the shape filtration of the scan, RSK gives Plancherel growth: the probability of extending \(\lambda\vdash l\) to \(\mu\) is \(f^\mu/((l+1)f^\lambda)\), since a shape history fixes the recording tableau. When the first-row length is \(i-1\), the hook-length formula gives first-row extension probability at least
\[
 \prod_{j=1}^{i-1}\frac{i-j}{i-j+1}=\frac1i .
\]
Indeed these are the factors from the existing first-row hooks when the first row has no boxes below it, and boxes below only increase the respective factors. Thus \(B_i-B_{i-1}\) is stochastically bounded by a positive geometric variable with success probability \(1/i\): if the earlier index is absent the gap is zero, and the sentinel \(m+1\) just truncates an unfinished waiting time. Uniform spacings divided by \(R\) are Dirichlet with all parameters 1. Conditional on both scan indices, their sum divided by \(R\) has \(q\)-th moment \((B_i-B_{i-1})^{\overline q}/(m+1)^{\overline q}\), where the bar denotes a rising factorial. The geometric numerator has expectation at most \(q!i^q\), also when the gap is zero. On \(m\ge R^2t_*/2\) this gives (3); on the exponentially unlikely complement use \(D_R\le R\).

## 2. Macroscopically separated gap widths decorrelate

Fix distinct \(t_1,t_2\in(\alpha^2/4,1]\), say \(t_1<t_2\). For a fixed \(B>0\), restrict the \(x\)-integral defining \(D_R(Rt_r)\) to
\[
 I_r=\{0\le x\le R:\ |2\sqrt{xRt_r}-i|\le BR^{1/3}\},
 \qquad r=1,2,
\]
and write \(D_{R,r}^{B}\) for the resulting gap width. Then \(|I_r|=O_{B,t_r}(R^{1/3})\), and every \(x_1\in I_1,\ x_2\in I_2\) satisfies \(x_1>x_2\) for large \(R\), since \(x_r/R\to\alpha^2/(4t_r)\) uniformly there. Thus the southwest rectangles for \((x_1,Rt_1)\) and \((x_2,Rt_2)\) lie on a common southeast-directed admissible curve (join them by a strictly monotone line in logarithmic coordinates and extend it). Use the exact [Borodin–Olshanski, *Stochastic dynamics related to Plancherel measure on partitions*, Theorems 2.3, 3.3 and Eqs. (1.12), (3.4)](https://arxiv.org/pdf/math-ph/0402064#page=9). The interior times are
\[
 \eta_r=\tfrac12\log(x_r/(Rt_r)),\quad
 |\eta_1-\eta_2|\to\log(t_2/t_1)>0
\]
uniformly in the windows. If \(X_r=2\sqrt{x_rRt_r}\), the two slices of half-integer particles \(\{\lambda_a-a+1/2\}\) have determinantal correlations with kernel
\[
 K_{rs}(k,l)=
 \begin{cases}
 \displaystyle\sum_{a\in\{1/2,3/2,\ldots\}} e^{-a|\eta_r-\eta_s|}
       J_{k+a}(X_r)J_{l+a}(X_s),&\eta_r\ge\eta_s,\\[5pt]
 \displaystyle-\sum_{a\in\{1/2,3/2,\ldots\}} e^{-a|\eta_r-\eta_s|}
       J_{k-a}(X_r)J_{l-a}(X_s),&\eta_r<\eta_s .
 \end{cases}
 \tag{4}
\]
The sign in the backward block is part of that exact determinantal kernel; no positive contraction is assumed for the two-slice matrix. Each diagonal block is the usual discrete Bessel kernel.

For \(j=i-3/2\) the local event \(L(x_r,Rt_r)=i-1\) means that the largest particle on slice \(r\) is exactly \(j\). We need a local two-point estimate, not just joint weak convergence. Set \(w(k)=e^{-\epsilon(k-j)/R^{1/3}}\) for half-integers \(k\ge j\), with \(\epsilon>0\) a sufficiently small fixed constant. We claim that, uniformly on the windows,
\[
 |K_{rr}(k,l)|\le C R^{-1/3}w(k)w(l),\qquad
 |K_{rs}(k,l)|\le C R^{-2/3}w(k)w(l)\quad(r\ne s), \qquad k,l\ge j .
 \tag{5}
\]
For the elementary Bessel input, the real Fourier integral with phase \(m u-X\sin u\) gives \(|J_m(X)|\le C X^{-1/3}\) for all integers \(m\) and \(X\ge1\), by dividing into fixed arcs with either second or third phase derivative bounded below by a fixed multiple of \(X\), and applying van der Corput. When \(m\ge X\), shifting that periodic entire integrand by \(u\mapsto u+iX^{-1/3}\) additionally gives \(\exp(-(m-X)/X^{1/3})\): the positive factor \(\exp(X(\sinh X^{-1/3}-X^{-1/3}))\) is bounded, and the angular Gaussian from \(\exp(X\sinh(X^{-1/3})(\cos u-1))\) supplies \(O(X^{-1/3})\). Here \(X_r\asymp R\) and \(X_r-j\le C_B R^{1/3}\). Consequently
\[
 |J_{k\pm a}(X_r)|\le C_B R^{-1/3}w(k)e^{\mp\epsilon a/R^{1/3}},
\]
since \((k\pm a-X_r)_+\ge k-j\pm a-C_BR^{1/3}\), reducing \(\epsilon\) to compare the \(X_r\) and \(R\) scales. For \(r=s\), the sum in (4) has only the plus sign and gives the factor \(O(R^{1/3})\). For \(r\ne s\), the fixed time separation bounds the sum of weights by a constant even in the minus case, proving (5).

Let \(K^0\) be \(K\) with both off-diagonal blocks set to zero; it is the determinantal kernel for independent slices with these marginals. The two marked points \(\mathcal M=\{(1,j),(2,j)\}\) must be present and all points in the right tail \(\mathcal F=\{(r,k):r=1,2,\ k>j\}\) absent. For a finite tail cutoff, inclusion–exclusion expresses this probability as the sum of \((-1)^{|A|}\det K_{\mathcal M\cup A}\) over subsets \(A\) of the cutoff; the signs are identical for \(K^0\). We bound their difference absolutely, uniformly in that cutoff. With \(m=|A|+2\), take out a factor \(R^{-1/3}\) from each row and a factor \(w(k)\) from each row and column indexed by \((r,k)\). The normalized entries of the two matrices have absolute value at most \(C\); their differences are at most \(C R^{-1/3}\) by (5). Telescoping the determinants row by row and applying Hadamard gives
\[
 |\det K_{\mathcal M\cup A}-\det K^0_{\mathcal M\cup A}|
 \le m(C\sqrt m)^m R^{-(m+1)/3}
       \prod_{(r,k)\in A} w(k)^2 .
\]
The marks have weight one. Since \(\sum_{(r,k)\in\mathcal F} w(k)^2=O(R^{1/3})\), the sum over \(|A|=h\) of the weight products is at most \(O(R^{1/3})^h/h!\). Thus the total difference is at most \(C'R^{-1}\) by the convergence of \(\sum_{h\ge0}(h+2)(C''\sqrt{h+2})^{h+2}/h!\). Exhaust the tail, using monotone convergence of the joint events. We have proved that the joint probability of the two *exact* height values \(i-1\) differs from the product of its marginals by \(O_{B,t_1,t_2}(R^{-1})\). Integrating over two windows of total product area \(O(R^{2/3})\) gives
\[
 \operatorname{Cov}(D^B_{R,1},D^B_{R,2})=O_{B,t_1,t_2}(R^{-1/3}).
 \tag{6}
\]

It remains to remove the windows. Their endpoints are \(x_{r,\pm}=(i\pm BR^{1/3})^2/(4Rt_r)\) for large \(R\), since \(0<\alpha^2/(4t_r)<1\). If \(L(x_{r,-},Rt_r)\le i-2\) and \(L(x_{r,+},Rt_r)\ge i\), monotonicity in \(x\) confines the entire gap to \(I_r\). The basic Poissonized Baik–Deift–Johansson one-point law gives
\[
 \lim_{B\to\infty}\limsup_{R\to\infty}
       \mathbb P(D_R(Rt_r)\ne D_{R,r}^{B})=0:
\]
the centered endpoint thresholds for the scaled LIS distribution tend respectively to \(+B(2/\alpha)^{1/3}\) and \(-B(2/\alpha)^{1/3}\) as \(R\to\infty\), then leave every fixed compact interval as \(B\to\infty\). By (3) for \(q=4\) and Cauchy–Schwarz, \(\|D_R(Rt_r)-D^B_{R,r}\|_2\) tends to zero in this same double limit. Equation (6) therefore yields
\[
 \operatorname{Cov}(D_R(Rt_1),D_R(Rt_2))\longrightarrow0
 \quad\text{for fixed distinct }t_1,t_2>\alpha^2/4 .
 \tag{7}
\]

## 3. Integrate the covariances and remove Poissonization

First fix \(t_*=\alpha^2/(16e^2)\). The probability that \(L(R,Rt_*)\ge i-1\) is bounded by the expected number of increasing \((i-1)\)-tuples in that rectangle. With \(m=i-1\), that expectation is \((R^2t_*)^m/(m!)^2\), by Poisson factorial moments and uniform relative order. It is at most \(e^{-c_\alpha R}\) for large \(R\). Outside this event the compensator is zero throughout \([0,Rt_*]\); in all cases \(D_R\le R\). Thus \(R^{-1}\int_0^{Rt_*}D_R(s)ds\) tends to zero in \(L^2\).

For fixed \(t_*\le t<\alpha^2/4\), the usual LIS law \(L(R,Rt)/R\to2\sqrt t\) in probability shows \(\mathbb P(D_R(Rt)>0)\to0\). The fourth-moment bound (3) then gives \(\mathbb E D_R(Rt)^2\to0\). Consequently its covariance with \(D_R(Ru)\) tends to zero for any other fixed \(u\ge t_*\), by another Cauchy–Schwarz. Together with (7), the covariance tends to zero for almost all pairs \((t,u)\in[t_*,1]^2\); the diagonal and the onset line need not be estimated. The second moments (3) bound that covariance uniformly. Fubini and dominated convergence give
\[
 \operatorname{Var}\left(\frac1R\int_{Rt_*}^{R}D_R(s)\,ds\right)
   =\int_{t_*}^1\int_{t_*}^1
      \operatorname{Cov}(D_R(Rt),D_R(Ru))\,dt\,du\ \longrightarrow 0.
\]
Include the negligible initial segment and (2) using the triangle inequality for centered \(L^2\) norms. Then \(\operatorname{Var} Z_R(R)=o(R^2)\). The exact Poissonized mean gives \(R^{-1}\mathbb E Z_R(R)\to\alpha\log(2/\alpha)\), so this is the full normalized \(L^2\) law for Poisson decks of mean \(R^2\).

Finally couple all deterministic deck lengths by a single sequence of iid continuous labels. Adding a card never moves any earlier card, hence \(S_m(i)\) is nondecreasing in \(m\) at any fixed \(i\). Use independent-of-labels Poisson counts \(M_\pm\) of means \(n\pm n^{7/12}\). Except on an event of probability \(O(e^{-c n^{1/6}})\),
\[
 S_{M_-}(i)\le S_n(i)\le S_{M_+}(i).
\]
Both endpoints divided by \(\sqrt n\) converge in \(L^2\) to \(\alpha\log(2/\alpha)\), by the Poissonized result and \(\sqrt{n\pm n^{7/12}}/\sqrt n\to1\). On the good event the absolute normalized deviation of the middle term is at most the larger of the two endpoint deviations; on the bad event it is at most \(\sqrt n+|\alpha\log(2/\alpha)|\), since \(S_n(i)\le n\). This proves (1).