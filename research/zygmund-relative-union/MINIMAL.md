# A minimal compact set of relative multiplicity

Research draft. Companion to the [two-set construction](PROOF.md). The envelope is chosen as part of the example.

**Theorem.** There exist a positive, strictly decreasing convex $\epsilon_n\to0$ with $\sum_{n\ge1}n^{-2}\log(1/\epsilon_n)<\infty$ and a compact nowhere dense set $K\subset\mathbb T$ of positive Lebesgue measure such that $K$ is not a $U(\epsilon)$-set, but **every proper closed subset of $K$ is a $U(\epsilon)$-set**. The measure of $K$ can be as close to one as desired, for normalized Lebesgue measure.

## 1. The arc version of the estimate

In §§2–5 of the two-set construction fix, before choosing $\lambda$, any finite list of closed arcs $I$ of positive length lying off $\overline{G^{2\eta}}$. Replace the assumption on the semicircle in §5 by the assumption that $\mathrm{supp}\,S$ is disjoint from an open neighborhood of one of the listed arcs. For uniformity one can use the middle half of each arc: it has a fixed buffer to the complement of the original arc. The bound (10) then holds there by the bump test using only this buffer. Everything after (10) uses only a fixed positive-length arc with the bound and with $h=0$ there. Thus (9) holds uniformly over such $S$, by taking the worst constants over the finite list. The construction of the polynomial was independent of the choice of the testing arc.

## 2. Diagonal construction

Enumerate a countable base $U_1,U_2,\ldots$ of open arcs, for instance arcs with rational endpoints in turns. At step $j$, with old open gaps $G=G_{j-1}$, consider the indices $i\le j$ for which $U_i\setminus\overline G$ is nonempty. For each choose a closed positive-length subarc $I_{i,j}$ in this open difference. Take $\eta_j$ small enough for all these subarcs to miss $\overline{G^{2\eta_j}}$, **in addition** to every old requirement on $\eta_j$. Then choose $\lambda_j$ large enough for (9) to be below $2^{-j}$ with every one of these tests. Only finitely many requirements occur before each choice. Retain the other requirements, including mesh below $2^{-j}$. If the desired total measure loss is $\beta>0$, take the initial gaps of measure below $\min(\beta/2,1/100)$ and each added measure below $\min(\beta\,2^{-j-1},2^{-j-4})$. No step needs a lower bound on the measure of the new gaps.

The proof in §§6–7 gives the envelope and $K$, with a nonzero admissible distribution supported on it. Let $F\subsetneq K$ be closed. Choose $x\in K\setminus F$ and $U_i$ containing $x$ disjoint from $F$. At **every** step $j\ge i$, $x\notin G_{j-1}$. Even if $x$ is an endpoint of an old gap, $U_i\setminus\overline{G_{j-1}}$ contains an open subarc: there are finitely many old gaps with disjoint closures, so at the endpoint one side is clear for a positive length. Thus the test $I_{i,j}$ is included. It need not survive future deletions; the support of any distribution on $F$ misses the entire $U_i$ independently of the deletions. For any such distribution with the required coefficient bound, the real-part reduction and rescaling of §7 give the hypotheses of the arc test at every $j\ge i$. The endpoint cutoff and Fourier coefficient estimates of §7 are unchanged and prove that the distribution vanishes. This proves the theorem.

## 3. Why ordinary smooth localization does not settle this case

For comparison, put $\epsilon_{-n}=\epsilon_n$ and suppose that for some $C,m$,
$$
 \epsilon_{|n-k|}\le C(1+|k|)^m\epsilon_{|n|}
 \quad(n,k\in\mathbb Z).
 \tag{1}
$$
Then multiplication by any smooth function preserves the coefficient bound, by summing the absolutely convergent weighted Fourier coefficients of the multiplier. In particular a minimal compact example as above is impossible for polynomial decay $\epsilon_n=(1+n)^{-a}$, $a>0$: a smooth cutoff localizes any such nonzero distribution to a smaller closed subset of its support if that support has at least two points. A distribution supported on a singleton cannot have nontrivial Fourier coefficients tending to zero, by the point-support structure theorem. For a closed union of countably many closed U(ε)-sets, the same localization and the Baire category theorem give closure under that union: one member must cover a nonempty relatively open subset of the support of any hypothetical witness, so a smooth bump supported in the corresponding ambient neighborhood gives a nonzero admissible witness on that member.

The convex envelope of §6 of the two-set construction does not even satisfy (1) for a single shift $k=1$. At $n=N_j+1$ its ratio is
$$
 \frac{\epsilon_{N_j}}{\epsilon_{N_j+1}}
   =1+\frac{q_{j-1}-q_j}{(N_j-N_{j-1})q_j}
   \longrightarrow\infty,
$$
taking the new parameters sufficiently large at each stage, since $q_j=\lambda_j\exp(-\lambda_j)$ and $N_j=\lceil\lambda_j^{9/8}\rceil$ (require the ratio above $j$ explicitly). This failure is not only a lack of an easy sufficient estimate. For example the distribution with coefficients $\widehat S(n)=\epsilon_{|n|}$ leaves the class on multiplication by $e^{ix}$. And for any nonzero admissible distribution supported on the minimal $K$, a bump that is one near one point of $K$ and zero near another necessarily destroys the bound: the distribution has full support $K$ by minimality, and the product is nonzero with a proper closed support. Convexity of the numerical sequence is not logarithmic convexity or moderation. This construction makes no negative claim for envelopes satisfying (1).
