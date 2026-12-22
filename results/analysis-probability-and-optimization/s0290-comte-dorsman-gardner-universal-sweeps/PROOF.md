# Which deterministic intra-queue rules preserve the order-independent product law?

Proposed proof, not externally refereed. [Comte–Dorsman, *Pass-and-swap queues* (2021), Remark 2 and Appendix A](https://arxiv.org/pdf/2009.12299#page=11) ask whether there are other intra-queue routing mechanisms giving the order-independent stationary law; [Dorsman–Gardner, *New directions in pass-and-swap queues* (2024), §6 Conjecture 4](https://link.springer.com/article/10.1007/s11134-024-09914-1) explicitly conjecture such mechanisms. We give an if-and-only-if for **all rate-independent deterministic conservative departure rules** in the original open order-independent queue, with arrival by appending and a universal quantifier over all order-independent service rates and positive arrival vectors. The mechanisms are exactly adjacent involution sweeps, with arbitrary context-dependent decisions symmetric in the tested pair. They include rules not given by any fixed swapping graph. A weighted path criterion also classifies rate-independent randomized rules.

## 1. Precise formulation

The finite alphabet of job classes is \(I\). The word \(d=(d_1,\ldots,d_N)\) is read head to tail, and \(S_j(d)\) is its prefix multiset of length \(j\). A service rate function \(\mu\) on multisets satisfies \(\mu(\varnothing)=0\), is strictly positive elsewhere, and is nondecreasing under addition. The service completion intensity at position \(p\) is \(\mu(S_p(d))-\mu(S_{p-1}(d))\). Independent Poisson arrivals at rates \((\lambda_i)_{i\in I}\) append their job. A deterministic departure rule sends each pair \((d,p)\) to a shorter word \(c\) and departed class \(i\), retaining exactly the multiset of \(d\) after removal of this one class \(i\). The rule can otherwise depend on the whole word and position, but not on \(\mu\) or on \(\lambda\). For convenience encode the result by the length-\(N\) word \(u=(c,i)\).

For every \(N\ge1\), each multiset \(M\) of size \(N\), and each \(j<N\), let \(J_j\) be an involution on the words of multiset \(M\) which acts independently on every orbit of the adjacent transposition of positions \(j,j+1\): it fixes both words or interchanges them; a singleton is fixed. Thus whether to interchange the pair may depend arbitrarily on \(N,M,j\), the untouched letters and the unordered tested pair. The characterization is that the original rule must be
\[
 (d,p)\longmapsto u=J_{N-1}\cdots J_p(d),
 \tag{1}
\]
with the empty composition for \(p=N\). In words, sweep from the completed position to the right, use the specified involution at every adjacent pair, then eject the last job. The \(J_j\)'s of a given \(N,M\) are uniquely determined by the deterministic rule.

Here preservation means that the classical law proportional to
\[
 \Phi_\mu(c)\prod_{k=1}^{|c|}\lambda_{c_k},\qquad
 \Phi_\mu(c)=\prod_{k=1}^{|c|}\mu(S_k(c))^{-1},
 \tag{2}
\]
is stationary for every such \(\mu,\lambda\) whenever its normalizer is finite. The necessity only needs the stationarity assumption at all sufficiently small positive arrival vectors for each \(\mu\); no separate partial-balance assumption is made.

## 2. Balance as a unit path on incomplete prefix flags

The candidate at every nonempty word \(c\) satisfies the first balance identity: its mass times \(\mu(S_{|c|}(c))\) equals the mass of its one append predecessor times the arrival rate of its last letter. In the remaining global balance equation, divide by the common factor \(\prod_k\lambda_{c_k}\) and by the normalization constant factor. Incoming departures of class \(i\) carry an additional factor \(\lambda_i\) by conservation of multisets. Comparing coefficients of the varying \(\lambda_i\) consequently gives, for \(u=(c,i)\),
\[
 \sum_{\{(d,p):\, (d,p)\mapsto u\}}
   \Phi_\mu(d)\big(\mu(S_p(d))-\mu(S_{p-1}(d))\big)
       =\Phi_\mu(c).
 \tag{3}
\]
Small arrival vectors range over an open set where (2) is summable, since \(\mu\) is bounded below on nonempty multisets by its smallest singleton rate. Conversely, (3) together with the first identity gives stationarity. There is no explosion, because the count can increase only via the finite-rate arrivals, and every service event reduces it. Moreover, under the normalized candidate the sum of state mass times its total departure rate is \(\sum_i\lambda_i\), by the same append identity summed over words. Thus the balance equations indeed give an invariant probability for the process.

Fix \(M\) and introduce independent formal variables \(q_A\) indexed by its nonempty submultisets. For a word \(d\) of \(M\), define its incomplete flag monomial of missing rank \(j\) by
\[
 m_j(d)=\prod_{\substack{1\le r\le N\\ r\ne j}}q_{S_r(d)}
 \quad (1\le j\le N).
\]
For \(p=1\) the summand in (3) is \(m_1(d)\) under substitution \(q_A=1/\mu(A)\). For \(p\ge2\) it is \(m_p(d)-m_{p-1}(d)\). The right hand side is \(m_N(u)\). Equation (3) is a polynomial identity in these variables: strictly increasing admissible rates contain an open set of independent values on the finitely many submultisets, by independent small perturbations of their cardinalities. Such finite perturbations extend to valid global rates, for example by using unperturbed cardinality elsewhere and perturbations of size less than \(1/3\).

Monomials with distinct missing ranks are different, since their multiset cardinalities present in the variables differ. A marked pair \((d,p)\) is an edge from \(m_{p-1}(d)\) to \(m_p(d)\), with a formal common source when \(p=1\) (whose coefficient is omitted from the polynomial). Every edge rises one layer. For fixed \(u\), the selected pairs assigned to it are integer edge multiplicities, with zero net flow at every intermediate monomial and net inflow one at \(m_N(u)\), zero at every other last-layer monomial. Summing coefficients shows there is exactly one first-layer edge. Conservation and acyclicity then force a single path, one edge at each position \(p\), with no extra edges. In particular the edge at \(p=N\) comes from the unique word \(u\), since the full chain up to rank \(N-1\), together with \(M\), recovers every letter.

Write \(L_p(u)\) for the unique word at position \(p\) in this path. Consecutive edges agree at the corresponding incomplete flag:
\[
 m_p(L_p(u))=m_p(L_{p+1}(u)).
 \tag{4}
\]
Indeed monomial equality determines each prefix multiset at every present rank by its size. The only ambiguity is the order of the letters at positions \(p,p+1\); the difference of prefix multisets at ranks \(p-1,p+1\) determines the unordered pair. Both \(L_p\) and \(L_{p+1}\) are bijections on the words of \(M\), since each marked pair \((d,p)\) has precisely one output word, and \(L_N\) is the identity. Hence \(J_p=L_p L_{p+1}^{-1}\) is a permutation which does not leave any adjacent-transposition orbit. Each orbit has size at most two, so it is exactly an involution as specified. Solving \(d=L_p(u)\) gives (1).

In the other direction, arbitrary choices of these involutions make every \(L_p=J_p\cdots J_{N-1}\) a bijection. Equation (4) holds by construction, so the path from each output gives one telescoping contribution, exactly \(m_N(u)\). This proves (3) for all rates and hence (2). The proof includes repeated letters because variables refer to prefix **multisets**, and an adjacent-transposition orbit is then allowed to be a singleton.

The same calculation for a rate-independent randomized routing kernel gives the following exact extension: assign the edge \((d,p)\) weight equal to its probability of output \(u\). For each output \(u\), these weights must form a unit nonnegative flow from the source to \(m_N(u)\); across outputs the probabilities for each edge sum to one. These are sufficient as well as necessary, and equivalently each output is assigned a distribution on complete flag paths with those edge marginals. In finite layers this is ordinary splitting of nonnegative flow along paths. We make no claim that every randomized rule is a mixture of universal deterministic rules.

## 3. A genuine nongraph example and priority

In ordinary pass-and-swap the moving position is advanced by comparing the currently ejected job with the next one. With a swappable pair the left letter stays in the left slot of the shortened word and the right letter becomes active; with an unswappable pair the left job passes the right one and remains active. Thus (1) takes \(J_p\) to be the adjacent transposition for unswappable pairs, and the identity for swappable pairs, independently of the position and the other letters. To obtain a different rule, instead interchange every different adjacent pair at odd indices and none at even indices. Take two distinct classes \(a,b\). A completion on the penultimate pair \(a,b\) ejects \(a\) in the two-letter queue but ejects \(b\) in a three-letter queue ending in the same pair. No fixed graph makes that pair both swappable and unswappable, and an exogenous mixture of graphs cannot produce these opposite deterministic outputs. By the theorem this rule nevertheless preserves the same law for every order-independent rate function. It therefore answers the existence question as well as classifying deterministic universal rules.

The earlier Remark 2 explicitly points to other backwards completion sequences satisfying a telescoping identity; its Appendix A, Lemma 1 and equation (30), give the telescoping identity for arbitrary decreasing backward completion sequences. The issue posed there is how to obtain a globally compatible mechanism. Dorsman–Gardner Remark 6 already observes that randomizing the graph can preserve the law. The new point here is permitting arbitrary contextual adjacent involutions and proving necessity from stationarity by comparing independent incomplete-flag monomials. [Comte–Dorsman–Gardner (2026), arXiv:2612.25243, Appendix A](https://arxiv.org/html/2612.25243v1#A1) reviews the original OI/P&S balance and uses it for skill-based network models; the scope is not an alternative-rule necessity theorem. The separate capped-swap Conjecture 1, including the 2026 Evidence Press counterexamples, is not addressed here. We do not assert necessity if the service functions are restricted to a special subclass (for example, dependence only on a set of distinct classes), if the rule is tuned to the service rates, or if a different stationary measure is allowed.
