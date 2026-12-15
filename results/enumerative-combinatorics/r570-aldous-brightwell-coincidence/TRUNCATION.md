# A multiscale truncation improves the simultaneous-antichain lower constant

Research manuscript, companion to [the exact untruncated overlap calculation](LOWER.md). For two independent labelled two-dimensional random orders on \([n]\), let \(Z_n\) be their largest simultaneous antichain. There is an absolute constant \(c>4^{1/3}\) such that
\[
  \liminf_{n\to\infty}n^{-1/3}\mathbb E Z_n\ge c,\qquad
  \Pr\{Z_n\ge(c-\epsilon)n^{1/3}\}\longrightarrow1
  \quad(\epsilon>0).
 \tag{1}
\]
The improvement above \(4^{1/3}\) proved here is nonoptimized. The target is [Aldous–Brightwell's 2001 Subproblem 3 and main coincidence conjecture](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5); (1) is a lower bound for both, not a limit theorem. We remove correlated witness pairs using the reduced roughness of a once-typical witness when its intersecting partner is also forced to be a chain.

## 1. Witness filter and preliminary overlap bound

Reverse the second coordinate in each order. A simultaneous antichain is now a chain in both independent pairs of coordinates. The filter uses only the first pair. Conditional on a fixed \(m\)-subset being a chain in this pair, its points \((x_i,y_i)\), indexed by their common increasing order, have the two independent order-statistic arrays of \(m\) uniform points. Put \(x_0=y_0=0\). Fix \(\phi(u)=\min(u^2,240)\), bounded by \(M_0=240\) and \(2\sqrt{M_0}\)-Lipschitz. For each dyadic integer \(1\le L\le\sqrt m\), set
\[
 G_L=\frac1m\sum_{i=0}^{m-L}\phi\!\left(
       \frac m{\sqrt L}\big((x_{i+L}-x_i)-(y_{i+L}-y_i)\big)\right).
 \tag{2}
\]
Call a witness good if \(G_L\ge1.8\) for all these lags.

A single chain is good with conditional probability \(1-o(1)\). The uniform spacing representation is a sequence of \(m+1\) independent \({\rm Exp}(1)\) increments on each axis divided by their respective sums. Replacing the denominators by \(m\) gives moving sums of \(L\) independent differences of exponentials divided by \(\sqrt L\); their second moment is \(2\), and their fourth moment is \(12+12/L\le24\). Thus their mean clipped square is at least \(2-24/240=1.9\). Partition the starting indices \(i\) by residues modulo \(L\); within each residue the moving sums are independent. Hoeffding and a union bound give a lower deviation of fixed positive size for their average with probability at most \(C L\exp(-c m/L)\). The end effect \((m-L+1)/m=1-o(1)\) is uniform. To reinstate the denominators, for a monotone array of unnormalized coordinates with total length \(S\), the sum of all its lag-\(L\) increments is at most \(L S\). Hence replacing \(S_x,S_y\) by a common comparison scale \(M\) in (2) changes the average by at most \(2\|\phi\|_{\rm Lip}\eta\sqrt L\) when both sums differ from \(M\) by at most \(\eta M\). Use \(M=m\) and \(\eta=\eta_0/m^{1/4}\) for a sufficiently small fixed \(\eta_0>0\). The gamma tail of each sum about \(m+1\) costs \(\exp(-\Omega(\sqrt m))\), and a final union bound over all the lags proves the assertion.

For two \(m\)-sets with \(r\) common labels, let \(q_{m,r}\) be their joint probability of being chains in **one** coordinate pair. Put \(Q_{m,r}=(m!)^2 q_{m,r}\), and let \(p_{n,m}(r)\) be the intersection-size distribution of two independent uniform \(m\)-subsets of \([n]\). The exact formulas in §§1–2 of [LOWER.md](LOWER.md) give, uniformly \(0\le r\le m=O(n^{1/3})\),
\[
 p_{n,m}(r)Q_{m,r}^2
 \le C\sqrt{r+1}\left(\frac{m^3}{4n}\right)^r
       \exp\left(-b\,\frac{r^2}{m}\right),\qquad b=\tfrac32-\log4>0 .
 \tag{3}
\]
Indeed retain in that proof the negative term
\(-\frac{3r^2}{2m}-r\log(1-\frac{3r}{4m})\le-b r^2/m\);
the other terms in the exponent are bounded since \(r\le m=O(n^{1/3})\). This bound alone has positive exponential overlaps above \(4^{1/3}\).

## 2. Conditional representation of two chains

We prove a uniform filtering bound for these overlaps. Let \(p=r+1\) count gaps between shared vertices (including virtual endpoints \(0,1\) on each axis), \(d=m-r\), \(M=2m-r+1\), and
\[
                 \rho=\frac{p}{m+1},\qquad \lambda=\frac d p.
\]
Conditional on both fixed \(m\)-sets being chains in **one** coordinate pair, the counts \(a_j,b_j\) of their exclusive labels in gap \(j\) have weight proportional to \(\prod_j\binom{a_j+b_j}{a_j}^2\), with \(\sum a_j=\sum b_j=d\). This is the gap count in (2) of [LOWER.md](LOWER.md). Equivalently start with \(p\) independent identically distributed gap pairs \((a,b)\) with probabilities proportional to
\[
             \binom{a+b}{a}^2 z^{a+b},\qquad
                    z=\lambda/(1+4\lambda),
 \tag{4}
\]
and then impose the two sum constraints. The partition function of one gap is \((1-4z)^{-1/2}\); hence each coordinate in (4) has mean \(\lambda\). Set \(A=a+1\), \(B=a+b+1\). These are the gap's witness-\(S\) rank length and pooled rank length, respectively, counting a transition to its next anchor. Their means are
\[
       \alpha=\mathbb EA=1/\rho,\qquad
       \gamma=\mathbb EB=(2-\rho)/\rho.
 \tag{5}
\]
Given the gap counts, on each axis independently draw \(B\) independent \({\rm Exp}(1)\) spacings per gap, and mark the \(a\) ranks for the first witness via a uniform \(a\)-subset of the \(a+b\) interior ranks. Different gaps and the two shuffles are independent. Given both total sums, each axis has \(M\) pooled spacings. Divide each axis by its full sum to recover the actual coordinates. This representation follows because conditional on any ranking of the pooled labels, their sorted uniforms are independent of the ranking, and the relative interleavings inside the common-anchor gaps are independent uniform shuffles. The label permutations themselves are not used by the filter.

Two uniform estimates on (4) will be used. For \(0<\rho\le1/10\), the variable \(\rho B\) has a uniformly bounded positive exponential moment, since \(1-4z=\rho/(4-3\rho)\) and the generating function of \(a+b\) is \(((1-4z)/(1-4zu))^{1/2}\). In particular \(\mathbb E B^2\le C/\rho^2\), and for some fixed \(s>0\),
\[
                      \mathbb E e^{-s\rho A}\le e^{-s/2}.
 \tag{6}
\]
The latter follows by Taylor upper bound \(e^{-u}\le1-u+u^2/2\), \(\mathbb E\rho A=1\), and the uniform second moment.

Secondly, the two exact total constraints under the independent pairs cost at most a polynomial. The total \(\sum_j(a_j+b_j)\) is negative binomial with shape \(p/2\), success probability \(1-4z\), and mean \(2d\). Its mass at \(2d\) is bounded below by \(c/(m+1)\) by the two-sided Stirling bounds for \(\Gamma\): for \(s_*=p/2\ge1/2\), \(k=2d\ge1\), the mass at its mean is within absolute factors of \(\sqrt{s_*/(k(s_*+k))}\). Given that total, the probability its axes each have \(d\) is
\[
   4^{-d}\binom{2d}{d}
        \frac{((p+1)/2+d)_d}{(p/2+d)_d}\ \ge\ c(m+1)^{-1/2}.
 \tag{7}
\]
To see the equality, divide the diagonal coefficient computed in §1 of LOWER.md by the coefficient of degree \(2d\) in \((1-4u)^{-p/2}\), and use \((p)_{2d}=4^d(p/2)_d((p+1)/2)_d\). Thus the joint conditioning has probability at least \(c(m+1)^{-3/2}\), uniformly in this range. Only \(d>0\) is needed here.

## 3. Small lag roughness in the independent gaps

Work for a moment with the independent **unconditioned** gap data in (4). Use a bi-infinite sequence of such gaps, with the shuffle and exponential data of §2. To anchor at a typical first-witness rank, size-bias its containing gap by \(A\), then start at a uniformly chosen one of its \(A\) positions (left anchor included, right anchor excluded), with iid gaps on either side. This gives a stationary law under advancing the first-witness rank by one. Indeed the expectation of a test is the expected sum of its values over the \(A\) positions of one gap, divided by \(\alpha\); advancing by one telescopes the difference to the two successive gap anchors, which have the same law by iid gap reindexing.

Let \(D_i\) be the difference of the two unnormalized coordinates at first-witness rank \(i\), and \(U_i\) their difference at its preceding common anchor (the rank itself if it is a common anchor). These are defined up to a common additive constant, immaterial to their differences. A unit advance adds \(B\) to the preceding-anchor pooled rank only at the last position of a gap. Under the stationary rank law its mean is \(\gamma/\alpha\). Therefore the expected pooled length between the preceding anchors at ranks \(i\) and \(i+L\) is \(L\gamma/\alpha\). Conditional on the lengths, the coordinate differences of the two anchors are sums of independent centered exponential differences, so
\[
                       \|U_{i+L}-U_i\|_2^2=2L\gamma/\alpha .
 \tag{8}
\]
For an interior rank \(j\) within a gap of counts \(a,b\), its pooled rank on either axis is the \(j\)-th order statistic from a uniform \(a\)-subset of \([a+b]\). Its variance equals
\[
          \frac{j(a+1-j)(a+b+1)b}{(a+1)^2(a+2)}
            \ \le\ \frac{Bb}{4(a+2)} .
\]
For example, the numbers of unchosen positions in the \(a+1\) spacings are uniform over weak compositions of \(b\); they are the Dirichlet-multinomial for parameters all one. The sum of the first \(j\) spacings has the beta-binomial variance shown. A rank at the left anchor has zero offset. Given either of the two interior ranks, the corresponding unnormalized coordinate offset is a sum of that many exponentials. The shifts on the two axes are independent with equal law. Consequently their difference has second moment at most \(2B+Bb/(2(a+2))\). Size-biasing by \(A=a+1\) and using the uniform second moment of \(B\) gives
\[
                       \|D_i-U_i\|_2^2\le C/\rho .
 \tag{9}
\]
The same holds at rank \(i+L\) by rank stationarity.

Apply the triangle inequality to (8)–(9). The rank-stationary mean of the raw clipped statistic with comparison denominator \(M\) is bounded by
\[
 \mathbb E_{\rm rank}\phi\!\left(\frac{m}{M\sqrt L}(D_{i+L}-D_i)\right)
    \le \frac{m^2}{M^2 L}
                  \left(\sqrt{2L\gamma/\alpha}+2\sqrt{C/\rho}\right)^2
    \le 1.4
 \tag{10}
\]
whenever \(0<\rho\le1/10\) and \(\rho L\ge C_0\), where \(C_0\) is a sufficiently large absolute constant. Here \(m/M\le 1/(2-\rho)\), so the limiting bound as \(\rho L\) grows is \(2/(2-\rho)\le2/1.9\). This reduction of coarse roughness is not an approximation of the dependent pooled ranks by independent witness spacings. The pooled exponentials are independent only after conditioning the full gap counts, while the internal rank mismatches are included through (9).

## 4. From expectation to an exponential filter bound

Let \(C_0/\rho\le L\le 2C_0/\rho\) and \(0<\rho\le1/10\). Use the \(p\) iid gaps in a cyclic list before imposing the total constraints. Choose two large absolute constants \(H,D\), with \(D\) an integer. If \(\rho A_j\le H\) and the sum of the next \(D\) first-witness gap lengths is at least \(L\), let \(W_j\) be the sum of the raw clipped contributions over all \(A_j\) positions of gap \(j\), computed with comparison factor \(m/M\). Otherwise put \(W_j=M_0 A_j\) if \(\rho A_j\le H\), and \(W_j=0\) if \(\rho A_j>H\). This definition uses only gap data at indices \(j,\dots,j+D\) (modulo \(p\)). Assume \(p>2D+1\), as will hold in the overlap range where we apply it. On the conditioning event **all** raw contributions of (2) are bounded by
\[
                     \sum_j W_j+M_0\sum_j A_j1_{\{\rho A_j>H\}} .
 \tag{11}
\]
Indeed adding cyclic starts only adds nonnegative terms, and if the next \(D\) witness lengths total at least \(L\), every lag starting in the current gap is decided within those \(D+1\) gaps. The separate tail covers the omitted large starts.

For each \(j\), the truncated local data have exactly the same iid law as in the infinite array. The mean sum of raw contributions per gap in the infinite array is at most \(1.4\alpha\) by the size-bias identity and (10). The only added term is \(M_0 A_j\) on failure of the next-gap length test, whose expectation is at most \(M_0\alpha e^{s\rho L-sD/2}\) by (6) and independence of the next gaps from \(A_j\). Choose \(D\) so large that this is at most \(0.01\alpha\) for all \(\rho L\le2C_0\). Hence \(\sum_j\mathbb E W_j\le1.41(m+1)\). All \(\rho W_j\) are bounded by \(M_0 H\) and are functions of at most \(D+1\) consecutive iid gap data. Partition the cycle indices into at most \(2D+1\) color classes with disjoint such windows inside each class. Within a class the \(W_j\)'s are independent; Hoeffding and a union bound then give
\[
                   \Pr\{\sum_j W_j>1.55(m+1)\}\le C e^{-\kappa p}.
\]
For the unbounded tail in (11) choose \(H\) so large that the uniform exponential-moment bound on \(\rho B\) gives
\[
                   \Pr\{M_0\sum_j A_j1_{\{\rho A_j>H\}}>0.05(m+1)\}
                         \le C e^{-\kappa p}.
\]
Explicitly, if \(\mathbb E e^{s_0\rho B}\le C_1\), then for \(V=\rho A1_{\{\rho A>H\}}\), \(\mathbb E e^{s_0 V/2}\le1+C_1 e^{-s_0H/2}\). Apply Chernoff with threshold per gap \(0.05/M_0\), using \(p/\rho=m+1\). The constants in both exponential bounds are uniform in \(\rho,L,m\).

Apply (7) to pass to the required conditioning on \(a,b\) totals; the resulting cost factor is at most \(C(m+1)^{3/2}\). Actual coordinate denominators are independent gamma-\(M\) totals conditional on the counts. The probability of either differing from \(M\) by more than \(\eta_0 M/\sqrt L\) is at most \(C\exp(-c M/L)\le C\exp(-c'p)\), since \(L\rho\le2C_0\). On the complement the same deterministic telescoping estimate as in §1 bounds the change of the raw average by \(2\|\phi\|_{\rm Lip}\eta_0\), taken below \(0.05\). Equations (10)–(11) thus give the following bound under the true conditional laws, for large \(m\) and the indicated range of \(L\):
\[
 \Pr\{G_L(S)\ge1.8\mid S,T\ \text{both chains in one pair}\}
                          \le C(m+1)^{3/2}e^{-\kappa (r+1)} .
 \tag{12}
\]
No independence of the two filtered witnesses is used: testing goodness of \(S\) alone suffices for (12).

## 5. The truncated second moment and conclusion

Set \(c=4^{1/3}e^{\delta/3}\) with a sufficiently small fixed \(\delta>0\), and \(m=\lfloor c n^{1/3}\rfloor\). Let \(Y\) count good simultaneous antichains of size \(m\). From §1 its first moment is \(1-o(1)\) times the unfiltered first moment \(\binom nm/(m!)^2\). The independent second coordinate pair is unaffected by the filter. In the second-moment ratio, each summand remains bounded by (3) up to a common \(1+o(1)\) factor, with the additional multiplier (12) wherever available.

There are three overlap ranges. For \(r+1<4C_0\sqrt m\), (3) gives total at most \(\exp(O(\sqrt m))\). For \(r+1\ge4C_0\sqrt m\) and \(\rho\le1/10\), choose a dyadic \(L\in[C_0/\rho,2C_0/\rho]\) tested by the filter, since \(2C_0/\rho\le\sqrt m\) for all sufficiently large \(m\). The polynomial prefactor in (12) is absorbed in \(e^{-\kappa r/2}\) uniformly for this range. Since \(m^3/(4n)\le e^\delta\), choosing \(\delta<\kappa/4\) controls its contribution by a summable bound. Finally for \(\rho>1/10\), \(r/m\ge1/11\) eventually; (3) decays exponentially when \(\delta<b/22\). Thus
\[
                         \frac{\mathbb E Y^2}{(\mathbb EY)^2}
                              \le \exp(o(m)).
\]
Paley–Zygmund implies \(\Pr(Z_n\ge m)\ge\exp(-o(m))\).

The largest simultaneous antichain size is a self-bounding function of the independent label-vectors: deletion of one label changes it by zero or one, and the sum of all deletion decrements is at most \(Z_n\), as only labels in a fixed optimum can give positive decrements. The [Boucheron–Lugosi–Massart self-bounding inequality](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/690/690-2335-1-PB.pdf#page=2) therefore gives an \(\exp(-\Omega_\epsilon(m))\) upper bound on \(\Pr(Z_n\ge m)\) along any subsequence where \(\mathbb E Z_n\le(1-\epsilon)m\). This contradicts the preceding lower probability. Hence \(\liminf n^{-1/3}\mathbb E Z_n\ge c\). The variance estimate in [LOWER.md](LOWER.md), or the lower-tail self-bounding inequality, yields the high-probability assertion in (1). The constants were chosen in order \(C_0,D,H,\kappa,\delta\), with all first four independent of \(\delta\), so there is a genuine strictly positive improvement.
