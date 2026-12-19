# Infinite accessibility on trees: path-count growth and the actual continuity law

*Research draft. Independently checked; no external peer review.*

Let \(T\) be a locally finite infinite rooted tree, with independent uniform \([0,1)\) fitnesses \(U_v\) (equivalently, any common atomless fitness law after the probability integral transform). A path from the root is accessible if the fitnesses strictly increase. Let \(N_n\) count such paths to level \(n\), \(D_n=|T_n|\), and let \(M_\infty\) denote the minimum infinite-ray passage time in the uniform-cost representation below, independent of \(U_\rho\). Write \(x_+=\max(x,0)\), with \((a-\infty)_+=0\).

**Results.** (i) For the spherically symmetric trees \(f_i\asymp i^\alpha\), \(\alpha>1\), where \(f_i\) is the number of children of every level-\((i-1)\) vertex, almost surely
\[
        \left(\frac{N_n}{D_n/n!}\right)^{1/n}
                   \longrightarrow (1-U_\rho-M_\infty)_+ .           \tag{1}
\]
The right side is strictly positive on accessibility survival, up to a null event. For **every** locally finite tree, the normalization \(N_n/\mathbb E N_n\) itself tends to zero almost surely. (ii) For the original family \(f_i(\alpha)=\lceil i^\alpha\rceil\), \(\alpha\ge0\), its percolation probability is left-continuous at every \(\alpha>0\). Its right-discontinuity set is precisely
\[
        \{\alpha>1:\ i^\alpha\in\mathbb N\text{ for some integer }i\ge2\},              \tag{2}
\]
a countable dense subset of \((1,\infty)\), including the noninteger \(\log_2 3\). It is continuous at the critical exponent \(1\).

**Primary scope and priority.** [Coletti–Gava–Rodríguez, *On the existence of accessibility in a tree-indexed percolation model*, Physica A 492 (2018), 382–388](https://doi.org/10.1016/j.physa.2017.10.019), first circulated October 2014, ask in [final Remark 3.1, PDF p. 5](https://arxiv.org/pdf/1410.3320v3#page=5) for necessary and sufficient conditions for **any** spherical growth function. Section 5, PDF pp. 7–8, asks about the asymptotic path count and continuity; Proposition 3.3 claims right continuity away from integer \(\alpha\). The exact spherical criterion in §1 is a corollary of [Martinsson's 2015 Theorem 1.4 and §2](https://arxiv.org/pdf/1501.02206#page=5) and [Pemantle–Peres's 1994 Theorems 3–4 and Proposition 7](https://arxiv.org/pdf/math/0404044#page=5). It is included to clarify the old question, not claimed as a new theorem or coupling. [Bertacchi–Rodriguez–Zucca, Theorem 3.3](https://arxiv.org/pdf/1611.03286#page=11) already imply sufficiency of \(\sum 1/f_i<\infty\) by using disjoint ordered label intervals. [Bartos's thesis, §1.1.3 and Chapter 3](https://purehost.bath.ac.uk/ws/portalfiles/portal/278089859/Thomas_Bartos_Thesis.pdf#page=18) revisits the spherical question and proves distinct general-tree factorial-branching-number results and the linear-degree negative case. Here the new claims are the growth law (1) and the precise correction (2), not the uniform passage representation.

## 1. Credited passage representation and the spherical criterion

For \(v\ne\rho\), set \(C_v=\{U_v-U_{\operatorname{par}(v)}\}\), where braces denote fractional part. Conditional on the previous levels, the new \(C_v\)'s are independent uniform variables, by invariance of uniform measure under rotation of the circle. Their conditional law is independent of the past, so the entire collection is independent uniform and independent of \(U_\rho\). Conversely \(U_v=\{U_\rho+\sum_{\rho<w\preceq v}C_w\}\). Along the unique root path a step is a descent exactly when that step crosses an integer of the unwrapped sum; this holds almost surely since all increments are strictly between zero and one and the labels are distinct. Consequently, with \(a=1-U_\rho\), accessibility of the whole path to \(v\) is equivalent to its total cost being less than \(a\). This is the tree specialization of Martinsson's fractional-part construction; here site costs at nonroot vertices are equivalently costs on their unique incoming edges.

Let \(M_n\) be the least cost to level \(n\), and \(M_\infty=\lim_n M_n\). If the limit is finite, there is an infinite ray of cost exactly \(M_\infty\): prefixes with cost at most this number form an infinite locally finite tree, and any ray in it has cost at least \(M_\infty\) by the definition of \(M_n\). Its finite prefixes are strictly below its total cost since costs are strictly positive. Thus accessibility of an infinite ray with root fitness \(u<1\) is equivalent to \(M_\infty\le1-u\). Integrating the independent uniform root gives
\[
                            \theta(T)=\mathbb E(1-M_\infty)_+.          \tag{3}
\]
If explosion, \(M_\infty<\infty\), has positive probability, then for **every** fixed budget \(b>0\) there is positive probability that \(M_\infty<b\). Indeed, an explosive ray has a suffix of cost less than \(b/2\); among the countably many possible starting vertices for such suffixes, one deterministic vertex has a short suffix with positive probability. Its finite root prefix uses independent costs and has positive probability of length below \(b/2\). The converse is immediate. Therefore positive accessibility and positive explosion are equivalent on any locally finite rooted tree. We do not claim a degree-only criterion for nonspherical trees.

On a spherical tree, let \(\widetilde H\) be the lower convex envelope of \(H(n)=\sum_{i\le n}\log f_i\), with \(H(0)=0\), and put \(q_i=\exp(\widetilde H(i)-\widetilde H(i-1))\). Pemantle–Peres's criterion for uniform edge costs (their power-law lower-endpoint case) shows that the exact answer to final Remark 3.1 is
\[
                         \theta(T)>0\quad\Longleftrightarrow\quad
                         \sum_{i\ge1} q_i^{-1}<\infty .                \tag{4}
\]
For nondecreasing \(f_i\) this is exactly raw reciprocal summability. It need not be raw reciprocal summability for general growth: for \(f_{2j-1}=1,\ f_{2j}=j^4\), the lower-envelope slopes over \([2j-1,2j+1]\) are \(2\log j\), so \(q_{2j}=q_{2j+1}=j^2\) and (4) holds while \(\sum f_i^{-1}=\infty\).

## 2. Number of paths: the random slack determines the exponential rate

Write \(N_n(a)\) for the number of paths with cost at most a fixed budget \(a\in(0,1]\). The distinction between \(\le a\) and \(<a\) almost surely does not matter for a fixed \(a\), or for \(a=1-U_\rho\) independent of the costs. We prove (1) first for deterministic \(a\) with limit \((a-M_\infty)_+\). Write \(T_v\) for the passage cost to \(v\) and \(\mathcal F_k\) for the costs through depth \(k\). The probability for \(\ell\) independent uniforms to sum to at most \(b\in[0,1]\) is \(b^\ell/\ell!\), by simplex volume. Spherical symmetry thus gives for \(n>k\),
\[
 \mathbb E[N_n(a)\mid\mathcal F_k]
       = \frac{D_n}{D_k(n-k)!}\sum_{|v|=k}(a-T_v)_+^{\,n-k}
       \le \frac{D_n}{(n-k)!}(a-M_k)_+^{\,n-k}.                       \tag{5}
\]
For fixed \(k\) and any \(b>(a-M_k)_+\), Markov's inequality at level \(b^nD_n/n!\) gives summable conditional probabilities, by a polynomial times an exponentially decreasing ratio. Formally take each rational \(b>0\) on the \(\mathcal F_k\)-measurable event \((a-M_k)_+<b\), and use conditional Borel–Cantelli. Thus the almost sure limit superior of \((N_n(a)/(D_n/n!))^{1/n}\) is at most \((a-M_k)_+\), then at most \((a-M_\infty)_+\) by \(k\to\infty\).

For the lower bound assume \(c\,i^\alpha\le f_i\le C\,i^\alpha\) for all large \(i\), \(\alpha>1\), and put \(k=\lfloor n^\eta\rfloor\) with \(1/\alpha<\eta<1\). Choose a depth-\(k\) minimizing vertex under \(\mathcal F_k\), in fixed order if there is a tie. Its future has the fresh spherical law. For each of its children consider the length-\(m=n-k-1\) suffix below that child, with fixed budget \(b\in(0,1]\). Its count \(Y\) has mean
\[
                           \mu_n=\frac{D_n}{D_{k+1}}\frac{b^m}{m!}.
\]
If two suffix paths share \(j\ge1\) initial edges, their joint acceptance probability, by integrating the common cost against its simplex density, is
\[
 \frac{1}{(j-1)!(m-j)!^2}\int_0^b x^{j-1}(b-x)^{2(m-j)}\,dx
 =\frac{b^{2m-j}(2m-2j)!}{(2m-j)!(m-j)!^2}.
\]
Dividing by \((b^m/m!)^2\) yields at most \((m/b)^j\): the factorial ratio is the product over \(h=0,\ldots,j-1\) of \((m-h)^2/(2m-j-h)\le m-h\). For \(j=0\) acceptance is independent, and the same displayed estimate includes the diagonal \(j=m\). Two independent uniform suffix leaves share at least \(j\) edges with probability \((\prod_{i=1}^j f_{k+1+i})^{-1}\). Hence
\[
        \frac{\operatorname{Var}Y}{\mu_n^2}
               \le\sum_{j=1}^m
                      \frac{(m/b)^j}{\prod_{i=1}^j f_{k+1+i}}=o(1),
\]
since all the displayed degrees are at least \(c k^\alpha\gg n\). In particular \(\mathbb P(Y\ge\mu_n/2)\ge1/2\) for large \(n\).

Independently for each child, its connecting edge costs at most a fixed \(\delta\in(0,1)\) with probability \(\delta\), independently of the suffix. Conditional on the minimizing prefix, the probability that none of its children has both this cheap connecting edge and \(Y\ge\mu_n/2\) is at most \(\exp(-\delta f_{k+1}/2)\), summable in \(n\). Thus almost surely for all large \(n\) one child works. If \(b+\delta<a-M_\infty\), then \(M_k+b+\delta<a\) and those suffixes all count. Their contribution normalized by \(D_n/n!\) is at least
\[
                          \frac{n!\, b^m}{2D_{k+1}m!}.
\]
Its \(n\)-th root tends to \(b\): \(m/n\to1\), \(\log(n!/m!)=O(k\log n)\), and \(\log D_{k+1}=O(k\log n)=o(n)\). Taking countable \(b,\delta\) from inside the available slack proves the lower limit. First establish both bounds for rational budgets and then squeeze by monotonicity and continuity of \(a\mapsto(a-M_\infty)_+\) (with \(a=1\) included as a rational budget). This proves the limit at the independent random budget \(1-U_\rho\). On survival the slack is positive almost surely since the independent root fitness has no atoms. In particular for the original \(\lceil i^\alpha\rceil\) degrees the equivalent statement is \(N_n^{1/n}/n^{\alpha-1}\to e^{1-\alpha}(1-U_\rho-M_\infty)_+\).

The final paper also proposes \(N_n/\mathbb E N_n\) as a martingale and asks about a positive limit. In fact for all finite \(D_n>0\), unconditional expectation is \(D_n/(n+1)!\), but conditional on a uniform root of fitness \(u\) the expectation is \(D_n(1-u)^n/n!\). For almost every \(u\), the conditional expectations of the normalized counts are \((n+1)(1-u)^n\), summable in \(n\). Conditional Markov and Borel–Cantelli imply almost sure convergence to zero, regardless of the growth function. There is generally no asserted martingale increment with the full level filtration: the expected number of accessible children depends on the fitnesses of the already accessible level endpoints.

## 3. The ceiling parametrization has dense right jumps

Couple all \(T_\alpha\), \(\alpha\ge0\), by allowing the first \(\lceil i^\alpha\rceil\) child slots at level \(i\) of the universal labelled tree, with the same uniform passage weights on common edges. The right-limit tree \(T_\alpha^+\) has one child at level \(1\) and \(\lfloor i^\alpha\rfloor+1\) children at levels \(i\ge2\). For any \(\alpha_j\downarrow\alpha\) with \(\alpha_j>\alpha\), these nested trees have intersection \(T_\alpha^+\). Their minimum infinite-ray costs increase to that of the intersection: if their limit is finite, the closed sets of rays in the locally finite \(T_{\alpha_1}\) with total cost at most that limit and belonging to each successive tree are nested, nonempty, and compact. Nonemptiness follows by attainment of each finite minimum as in §1, and closedness of the cost constraint follows by nonnegativity and the continuity of the finite prefix costs on the ray space. If the limit is infinite the assertion is automatic. Applying (3) and bounded convergence shows \(\theta(\alpha+)=\theta(T_\alpha^+)\).

For left continuity at \(\alpha>1\) take \(1<\alpha_0<\alpha\). For any fixed depth \(k\) the finite trees \(T_\beta\) and \(T_\alpha\) agree through \(k\) for all \(\beta<\alpha\) sufficiently close to \(\alpha\), since each ceiling is left-continuous. From the minimizing depth-\(k\) vertex, extend greedily using only the first \(\lceil i^{\alpha_0}\rceil\) available child slots at each subsequent level \(i\), all of them in \(T_\beta\) for \(\beta\ge\alpha_0\). Its added expected cost is at most \(\sum_{i>k}(\lceil i^{\alpha_0}\rceil+1)^{-1}=o(1)\), by the mean of the minimum of independent uniforms and independence of the next unused generation. Since \(x\mapsto(1-x)_+\) is 1-Lipschitz, (3) gives
\[
     \theta(\beta)\ge \mathbb E(1-M_k(T_\alpha))_+
                             -\sum_{i>k}(\lceil i^{\alpha_0}\rceil+1)^{-1}.
\]
Send \(\beta\uparrow\alpha\) then \(k\to\infty\); monotonicity yields left continuity. For \(\alpha\le1\) both \(T_\alpha\) and \(T_\alpha^+\) are nonexplosive by (4), since their degrees are nondecreasing and \(O(i^\alpha)\). This includes right continuity at \(1\) and at \(0\).

When \(\alpha>1\) and \(i^\alpha\) is not integral at any \(i\ge2\), the right-limit tree is the same tree. Otherwise fix any one extra child in \(T_\alpha^+\) of a vertex in \(T_\alpha\) at depth \(i-1\). Use the equivalent coupled fitnesses. With positive probability, the old finite prefix to this parent followed by the new child has strictly increasing fitnesses confined to disjoint subintervals of \((0,1/2)\). At the same time require all old off-prefix children along the prefix, including all old children of the final parent, to have fitnesses below their respective parent's. These impose only finitely many constraints of positive conditional probability. Now no infinite accessible ray exists in the old tree. In the new subtree below the extra child, whose fitness is below \(1/2\), there is positive conditional probability of an infinite continuation by (4) and the arbitrary-budget observation in §1; those descendant labels are independent of the finite restrictions. Thus \(\theta(T_\alpha^+)>\theta(T_\alpha)\), as claimed. The set in (2) is countable and dense above \(1\), since for each \(1<u<v\) and large integer \(i\) the interval \((i^u,i^v)\) contains an integer. In particular the literal right-continuity claim of Proposition 3.3 for all noninteger parameters is false for its printed ceiling convention.
