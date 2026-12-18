# Expectation form of the mean-field light-path limit

Use the fixed-budget theorem's notation for iid exponential mean-\(n\) weights on \(K_n\). Its uniform convergence in probability of the normalized fixed-length costs \(C_n(x)\) to \(C(x)\) also holds in \(L^1\) in the uniform norm. In particular, for each \(0<\delta<1\),
\[
 \lim_{n\to\infty}\mathbb E\min_{\substack{P\ {\rm simple}\\ |P|\ge\delta n}}\frac{w(P)}{|P|}
   =\frac{C(\delta)}{\delta}.
\tag{1}
\]
This is the expected minimum-average formulation of [Aldous 2005, Eq. (1)](https://arxiv.org/pdf/cond-mat/0501473#page=2), whose passage to a limit was left heuristic. At \(\delta=1\), use Hamilton paths (length \(n-1\)), the natural endpoint of the threshold convention. The limit there is \(L^*\). This companion is about uniform integrability, not the proposed cavity fixed point or a new TSP constant.

## Interior: elementary domination

For any fixed \(y<1\), the path which starts from a fixed vertex and always goes to the cheapest not-yet-visited vertex gives an upper bound on \(C_n(y)\) after division by \(n\). At each step the current vertex and every still-available vertex were previously unvisited as outgoing vertices, so all their mutual edges are fresh. The successive normalized costs for a path stopped at \(\lfloor yn\rfloor\) steps are independent exponentials of means \(1/(n-1),1/(n-2),\ldots,1/(n-\lfloor yn\rfloor)\). The sum has bounded second moment for each \(y<1\). This proves uniform integrability away from full coverage without an assignment theorem.

## Endpoint: all vertices at bounded second moment

Represent every final edge weight as the minimum of three independent exponentials, each of mean \(3n\), using three independent arrays across the whole graph. Set \(m=\lfloor n/2\rfloor\) and split \(2m\) vertices into halves of size \(m\). Take an optimal bipartite perfect matching in each of the first two arrays restricted to those halves. Their two normalized costs have the law of three times the optimal rate-1 exponential \(m\)-assignment cost. [Wästlund 2009, Eq. (2) and §4](https://projecteuclid.org/journals/electronic-communications-in-probability/volume-14/issue-none/An-easy-proof-of-the-zeta2-limit-in-the-random/10.1214/ECP.v14-1475.pdf#page=5) gives its bounded mean and \(O(1/m)\) variance; these normalized matching costs therefore have uniformly bounded second moments.

Each optimal matching is unique almost surely by the continuous independent costs. Its permutation is uniform by symmetry under column permutations, and the two permutations are independent. Their union, retaining the two edge copies if they match the same vertex pair, decomposes into alternating cycles: a \(k\)-cycle of their relative uniform permutation gives a \(2k\)-vertex alternating cycle, including a two-vertex double-edge cycle when \(k=1\). Condition on the first two arrays. Choose a deterministic cycle order (for example by smallest label). For odd \(n\) start the path at the unused singleton; otherwise open the first cycle at an arbitrary vertex by removing one of its incident cycle edges and taking the path around all its vertices. For each next cycle, expose in the third array the edges from the current endpoint to every vertex of that cycle. Choose the cheapest bridge, enter at its selected vertex, remove one of the two cycle edges there, and follow the remaining route through the whole cycle. A double-edge cycle contributes a single path edge. No vertex is lost and no vertex is revisited.

The examined third-array pairs are fresh: each earlier bridge query joined its then-current endpoint in an already entered component to the *next* cycle, whereas both the present endpoint and the present target cycle were unentered on the prior queries to earlier cycles, except when the present endpoint's own cycle served as target. In that query the other endpoint was in a strictly earlier component, not in the present target. Conditional on the first two arrays and any third-array history, the query from the current endpoint to a \(2k\)-vertex cycle therefore has an independent exponential minimum of normalized mean \(3/(2k)\). Induction on the history-measurable queries retains the product law on all unexposed pairs. Since the sequence of target sizes is fixed by the first two arrays, these conditional minima are independent. The cost of the constructed Hamilton path under the final weights is bounded above by the sum of both matching costs plus all the third-array bridge costs.

Let \(N_k\) count \(k\)-cycles in a uniform permutation of \(m\) letters. Direct counting of ordered disjoint marked cycles gives \(\mathbb EN_k=1/k\), \(\mathbb E(N_k)_2\le1/k^2\), and \(\mathbb EN_kN_j\le1/(kj)\) for \(j\ne k\); if a collection cannot fit on \(m\) labels the corresponding moment is zero. Thus
\[
 \mathbb E\left(\sum_{k\le m}\frac{N_k}{k}\right)^2
 \le \left(\sum_{k\ge1}k^{-2}\right)^2+\sum_{k\ge1}k^{-3}<\infty .
\]
Conditionally, the normalized bridge sum has second moment at most twice the square of the sum of its means, which is at most \(\frac92(\sum_k N_k/k)^2\). Along with the assignment bound this gives \(\sup_{n\ge2}\mathbb E[C_n(1)^2]<\infty\).

## Consequences

Monotonicity gives \(0\le C_n(x)\le C_n(1)\). The probability limit in uniform norm and the second-moment envelope therefore give \(\mathbb E\sup_{0\le x\le1}|C_n(x)-C(x)|\to0\). For a positive lower length fraction the ratio error is at most that uniform error divided by the minimum grid fraction. Since \(C(x)/x\) is increasing, the deterministic minimum on the grid \(k/n\) above \(\delta\) converges to \(C(\delta)/\delta\); the same reasoning allows \(\delta\uparrow1\) with the grid convention of truncating the required length to \(n-1\). This proves (1), in fact uniformly over \(\delta\) bounded away from zero with that convention. The longest feasible length fraction's uniform probability convergence is automatically uniform in \(L^1\) because the fractions are bounded by one.
