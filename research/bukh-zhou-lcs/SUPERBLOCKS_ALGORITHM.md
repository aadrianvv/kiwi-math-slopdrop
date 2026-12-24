# A Las Vegas construction at the log-free synchronization exponent

Companion algorithm to [the superblock theorem](SUPERBLOCKS.md). We use its log-free choice, and the [computable primary permutation law and majorants](APPLICATIONS_ALGORITHM.md). This is an existence-and-algorithm claim at exponent \(65/43\), not at the lower exponent \(3/2\).

**Theorem.** For rational \(0<\epsilon<1\) and positive \(n\), an \(\epsilon\)-synchronization string of length \(n\) on \(O(\epsilon^{-65/43})\) symbols can be sampled by a Las Vegas algorithm whose expected time is polynomial in \(n\), \(1/\epsilon\) and the input bit length. The absolute constants are large. No enumeration of the support of a permutation law, nor any computation of an optimal law, is involved.

## 1. A computable rational bound on the superblock cost

Use an odd prime \(q\), \(P=q^{22}\), \(s=q^{21}\), and \(K=sP^2=q^{65}\). Construct the degree-22 and degree-21 fields by enumerating monic polynomials and testing irreducibility, for example by trying all monic potential factors of degree at most half the fixed degree. This takes polynomial time in \(q\), and constructs the norm graph \(X\) of [§3.2](SUPERBLOCKS.md). Use its prescribed coordinate order and bins throughout. The extra parity tags will bring the alphabet size to at most \(4K\).

At the primary size \(P\), the previous algorithm constructs a law \(\mu_P\) and a nonincreasing rational step function \(P_P(u)\), supported in \([0,P)\), that dominates the conditional tail
\[
  \max_{\sigma\in \operatorname{supp}\mu_P}
          \Pr_{\tau\sim\mu_P}(\operatorname{LCS}(\sigma,\tau)>u).
\]
Its integral after taking the square root is \(O(P^\gamma)\), with \(\gamma=(19-\sqrt{217})/12\). Regard \(P_P(j)\), \(j=0,\ldots,P\), as the tail of an integer-valued variable \(Z\): the mass at \(j+1\) is \(P_P(j)-P_P(j+1)\), and a possible remaining mass \(1-P_P(0)\) is at zero. Thus every conditional primary LCS variable is stochastically dominated by \(Z\). This auxiliary law only provides exact bounds; we do not use it to generate actual permutation orders.

Sample superblocks exactly as in the superblock theorem. Let \(c(Y,Y')\) be its equal-index cost. Fix any first superblock \(Y=y\). The conditional concentration in [§4](SUPERBLOCKS.md) gives, with \(R=2048s\lceil P^{1/3}\rceil\),
\[
 c(y,Y')\ \le\ R V_1V_2
 \quad\text{except with probability at most }P^{-10},
\]
where \(V_1,V_2\) are the LCS lengths for the two pairs of primary orders. The failure probability is available whenever \(s\ge 12\lceil\log_2 P\rceil\lceil P^{2/3}\rceil\), a sufficient and computable cutoff. Before any conditioning on the good event, \(V_1,V_2\) are independent. Compare them to two independent copies \(Z_1,Z_2\) of \(Z\), for example by coupling each coordinate separately through its quantiles. It follows that
\[
  \max_y \Pr(c(y,Y')>u)\le
   T(u):=\min\big(1,\,\Pr(RZ_1Z_2>u)+P^{-10}\big)
   \qquad(0\le u<PK).
\]
Set \(T(u)=0\) for \(u\ge PK\). For each integer \(u\) below this cutoff the rational value is computable by enumerating \(P^2\) pairs of support values, or by first tabulating their products. Denominator and numerator bit lengths are polynomial by the preceding algorithm and rational multiplication. The number of integers in the table is polynomial in \(q\).

The product-tail integration argument of [§4](SUPERBLOCKS.md) applies to \(Z_1,Z_2\) and gives
\[
 \int_0^\infty \sqrt{T(u)}\,du
 \le 4R\left(\int_0^\infty\sqrt{P_P(u)}\,du\right)^2
            +PK\,P^{-5}=O(P^2).
\]
Here \(21/22+1/3+2\gamma<2\), as in that proof. Take \(b(z)\) to be the least integer power of two at least \(\sqrt z\) for \(z>0\), with \(b(0)=0\), and set \(E=\sum_{j=0}^{PK-1} b(T(j))\). This is a polynomially computable positive rational and
\[
 \int\sqrt T\le E\le2\int\sqrt T=O(P^2).
\]

## 2. Alphabet selection and resampling

Keep only thresholds \(E\le2^h<PK\), with \(\rho_h=T(2^h)\), ignoring zero probabilities. Half-dyadic integration gives \(\sum_h 2^h\sqrt{\rho_h}\le2E\) and \(\sum_h \sqrt{\rho_h}\le2\). Thus the support-sensitive local alignment lemma applies with \(D=2^{20}\), just as in the earlier algorithm. Charging costs at most \(2E\) directly and the larger costs dyadically, the total equal-index cost of any monotone list in an interval of \(l\) superblocks is at most \(l A\), with \(A=(4+4D)E\).

The proof of [§5](SUPERBLOCKS.md) bounds matches between different indices by \(6 C_2 |I|P/K\) on every letter interval \(I\), where \(C_2=42\cdot 2^{21}\) suffices for the norm-graph construction. It bounds the equal-index matches by \(3|I|A/(PK)\) on the same interval. Starting at a constant \(q\), double the lower bound for the next trial prime until the concentration cutoff in §1 and
\[
 2\left(6C_2 P/K+3 A/(PK)\right)<\epsilon
\]
hold. Trial division and Bertrand's postulate suffice to find an odd prime in the required interval. This terminates at \(q=O(\epsilon^{-1/43})\) since \(E=O(P^2)\) and \(P/K=q^{-43}\). Thus the alphabet has size \(4K=O(\epsilon^{-65/43})\). The test uses only computable quantities.

Use \(N=\lceil n/(PK)\rceil\) independent superblock labels. For each trial interval of these labels and each retained threshold, find a violating monotone list by the northeast-path dynamic program of the earlier algorithm. For a pair of labels, compute all same-index constituent LCS lengths by ordinary dynamic programming, then compute \(c\) as the maximum-weight common subsequence of their two index orders with those lengths as weights. This is polynomial in the parameters. The maximum over monotone marked lists is computed by northeast-path DP with marks precisely where \(c>2^h\) and indices are different. Recover a violating list if its count exceeds \(D |J|\sqrt{\rho_h}\); this comparison needs only squaring nonnegative quantities. Use the actual support of the list, not its entire spanning interval, as the variables in its bad event.

Resample that support from the independent superblock law. The [Moser–Tardos bound](https://arxiv.org/pdf/0903.0544#page=3) from the earlier algorithm applies unchanged: the total expected number of resamplings is at most \(N/3\), since the event weights have sum at most \(N/4\) and are each at most \(1/4\). Generating a superblock uses two primary-law draws and a polynomial number of explicitly sampled inner orders. These operations and each violation scan take expected polynomial time. When no violation remains, attach the two parity tags and output the desired prefix. The tested inequality makes the LCS of adjacent intervals strictly less than \(\epsilon/2\) times their combined length, so every emitted string is valid.
