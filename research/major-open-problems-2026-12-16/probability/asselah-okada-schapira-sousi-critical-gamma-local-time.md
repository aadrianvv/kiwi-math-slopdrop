# A Gamma law for additive random-walk local times at the critical dimension

Let \(r\geq1\), \(d=2r\), and let \(S^1,\dots,S^r\) be independent walks on \(\mathbf Z^d\), each started at the origin. Their increment laws may differ, but each is symmetric, finite-range, and has support generating \(\mathbf Z^d\) as a group. Write \(\Sigma_i\) for the covariance of the \(i\)-th increment law and let \(d\sigma\) denote ordinary spherical surface measure. Define
\[
 L_n(a)=\sum_{0\le t_1,\ldots,t_r\le n}{\bf1}\{S^1_{t_1}+\cdots+S^r_{t_r}=a\},
 \quad C=\frac{1}{2(2\pi)^d}
       \int_{S^{d-1}}\prod_{i=1}^r(\tfrac12\omega^\top\Sigma_i\omega)^{-1}\,d\sigma(\omega),
 \qquad \theta=2^{1-r}.
\]

**Theorem.** For every finite set \(A\subset\mathbf Z^d\),
\[
 \left(\frac{L_n(a)}{C\log n}:a\in A\right)\ \Longrightarrow\ (Z:a\in A),
 \qquad Z\sim\operatorname{Gamma}(\text{shape }\theta,\ \text{scale }1/\theta).
 \tag{1}
\]
All joint polynomial moments converge. In particular each fixed finite target has the same mean-one limit after division by \(|A|C\log n\) if \(A\ne\varnothing\). For simple symmetric nearest-neighbor walks \(C=(d/(2\pi))^r/\Gamma(r)\); the cases \(r=1,2,3\) have unit-mean shapes \(1,1/2,1/4\), respectively. The coordinates in (1) have one *common* random limit, not independent ones.

**Scope and antecedents.** This is a fixed-scale local-time limit in the critical additive models singled out by [Asselah–Okada–Schapira–Sousi, §7, “Critical models”](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=32). It does not assert a moving-tail large-deviation law or address their variance and folding questions. The planar exponential law is classical [Erdős–Taylor](https://link.springer.com/article/10.1007/s00440-024-01267-3) (the linked paper records it as Theorem A). For two identical symmetric walks, replacing one by its negative identifies the \(d=4\) additive count at zero with the mutual intersection count, whose normal-square limit was proved by [Le Gall, 1986](https://doi.org/10.1007/BF01210953). For the precise count and coefficient see also [Chen, §5, (5.3)](https://web.math.utk.edu/~xchen3/ChenXia.pdf#page=27). Le Gall's separate three-*mutual*-intersection law, cited in Chen (5.6), is in dimension three and does not describe the sum of three walks in dimension six. In the two-walk case, Le Gall's Lemma 2.5 as used in [Marcus–Rosen, 1997, §2, Lemma 1, especially pp. 44–46](https://www.numdam.org/item/AIHPB_1997__33_1_37_0.pdf#page=9), already characterizes leading configurations by a bijection of largest terms and counts the odd double factorial. [Chen, 2007, Theorem 1.2 and condition (1.5)](https://web.math.utk.edu/~xchen3/AOP0171.pdf#page=4) studies the same additive process using time-ordering and Fourier methods in the strict range \(d<\alpha r\). The critical calculation here simultaneously applies the largest-term test to all \(r\) orders, evaluates its count by a binary splitting tree, and includes joint sites and nonidentical covariance matrices.

## 1. Geometric horizons and normalized logarithmic radius

Take independent integer horizons \(T_i\), independent of the walks, with \(\Pr(T_i\ge t)=e^{-\lambda t}\) for integers \(t\ge0\). Let \(L_\lambda(a)\) be the corresponding count in the random rectangle \(\prod_i[0,T_i]\). Use normalized Haar measure \(dH(\xi)=(2\pi)^{-d}d\xi\) on \(\mathbb T^d\), with fundamental domain \((-\pi,\pi]^d\). Put
\[
 Q_i(\xi)=\frac1{1-e^{-\lambda}\widehat p_i(\xi)},\qquad
 J=\int_{\mathbb T^d}\prod_iQ_i\,dH,\qquad J_i=\int_{\mathbb T^d}Q_i^r\,dH .
\]
Here and below \(Q_i,J,J_i\) depend on \(\lambda\). The characteristic functions are real and \(\widehat p_i(\xi)=1\) only at \(0\), by the generating-support assumption. Thus each \(Q_i>0\) and is uniformly bounded off any fixed neighborhood of zero. Periodicity at \(\widehat p_i=-1\) introduces no other singularity. In a fixed small neighborhood of zero the denominator is
\[
 \lambda+\tfrac12\xi^\top\Sigma_i\xi
 +O(\lambda^2+\lambda|\xi|^2+|\xi|^4).
 \tag{2}
\]
In particular it is comparable to \(\lambda+|\xi|^2\), and the covariances are positive definite.

Polar integration in dimension \(2r\) gives \(J\sim C\log(1/\lambda)\), with \(C\) as in (1), and \(J_i\sim C_i\log(1/\lambda)\) with \(C_i\) the same formula using \(\Sigma_i\) for all \(r\) factors. More specifically, under any of the probability densities \(\prod_iQ_i/J\) or \(Q_i^r/J_i\), the log-radius variable
\[
 b_\lambda(\xi)=1+\frac{2\log|\xi|}{\log(1/\lambda)}
\]
converges to \(\operatorname{Unif}[0,1]\). To see all these assertions, on an annulus \(e^{-\omega}\ge|\xi|\ge\sqrt{\lambda}e^\omega\), where \(\omega=\sqrt{\log(1/\lambda)}\), (2) allows replacement by the homogeneous factors, with a uniform relative error tending to zero. The radial integral is \(ds/s\); the inside and outside parts have total mass \(O(1+\omega)\), by comparability to \((\lambda+s^2)^{-r}\) near zero and boundedness elsewhere. The same computation for any fixed interior interval of scaled log-radii gives the uniform limit. For \(m\) independent samples from one such density, with probability tending to one they are all in this annulus and distinct radii differ by a ratio of at least \(e^\omega\) in one direction. For the latter, use the product uniform limit, under which the limiting log-radii have no ties, and \(2\omega/\log(1/\lambda)\to0\). Call this annulus and pair-separation event for a list of \(m\) arguments “good”.

## 2. Ordered moment integrals and their leading sectors

Fix \(m\ge1\) and sites \(a_1,\dots,a_m\), allowing repetitions. For each \(i\) order the associated \(m\) observation times weakly by a permutation \(\pi_i\in\mathfrak S_m\). Independence of increments, Fourier inversion, and summation over the \(m\) nonnegative time gaps in each walk give for this term
\[
 I_\pi=\int_{(\mathbb T^d)^m} e^{-{\rm i}\sum_j \xi_j\cdot a_j}
            \prod_{i=1}^r B_i(\xi)\,\prod_j dH(\xi_j),\quad
 B_i(\xi)=\prod_{j=1}^m Q_i(v_{ij}),\qquad
 v_{ij}=\xi_{\pi_i(j)}+\cdots+\xi_{\pi_i(m)} .
 \tag{3}
\]
The horizon survival factor for each ordered list is the exponential in the sum of its gaps. For fixed \(\lambda>0\), the gap sums can be interchanged with integration by absolute domination by geometric series. A changed deterministic starting position in a walk would only shift the fixed \(a_j\); it is immaterial.

There is overcounting only when consecutive ordered times tie. Its total size is at most the sum, over the fixed number of order-and-tie choices, of the weak-order terms with that particular gap forced to zero. This assertion is in the original nonnegative time sum. Forcing a gap to zero omits one \(Q_i\) in (3). The transformation to any one list \(v_{i1},\dots,v_{im}\) is unimodular and therefore preserves torus Haar measure. Hölder over the \(r\) factors \(B_i\), ignoring the modulus-one phase, bounds the deleted-factor term by
\[
 J_i^{(m-1)/r}\prod_{h\ne i} J_h^{m/r}
 =O((\log(1/\lambda))^{m-1/r})=o(J^m).
\]
It follows that the mixed moment is \(\sum_\pi I_\pi+o(J^m)\).

For each \(i\) the normalized law of \((v_{ij})_{j=1}^m\) under \(B_i^r/J_i^m\) is a product with one-point density \(Q_i^r/J_i\). Hence by §1 and Hölder, the integral of \(\prod_iB_i\) over the union of the events “the \(i\)-th list is not good” is \(o(J^m)\): for any one event use the same Hölder bound \(\prod_h J_h^{m/r}\) times the \(1/r\) power of that event's probability under \(B_i^r/J_i^m\).

Use \(u_j=v_{1j}\) as the first list. On a good region sort it in increasing radial order \(u_{\tau(1)},\dots,u_{\tau(m)}\). In another suffix list, each argument is a fixed integer linear combination of the \(u_j\). Its largest present input in the order \(\tau\) dominates all the other inputs, to relative error \(O_m(e^{-\omega})\) times a constant depending only on the fixed basis matrices. There is no modular wrap on the good region, since all \(u_j\) tend to zero uniformly. If two arguments of one list have the same largest input, their radii have bounded ratio, so that list is not good. If the largest-input indices are all distinct in that list, reordering its rows by these indices gives a triangular integer change-of-basis matrix. Its determinant is \(\pm1\), so each diagonal coefficient is \(\pm1\).

Call a radial order compatible if the largest-input indices form a bijection for every other list. On a compatible first-list good region, for each \(i\) pair its arguments with the corresponding inputs \(u_j\). For the paired arguments (2) and positive definiteness give \(Q_i(v)/Q_i(u_j)=1+o(1)\) uniformly: \(v=\pm u_j+O(e^{-\omega}|u_j|)\), and \(\lambda/|u_j|^2\to0\) uniformly. The phase in (3) tends uniformly to one, since the inverse first-list basis gives \(\xi_j\to0\). Thus on this full good region the integrand is \(1+o(1)\) times \(\prod_{j=1}^m\prod_iQ_i(u_j)\), regardless of whether another list satisfies exact annulus and ratio thresholds. Under the normalized density of this product, the good region has probability tending to one, and its \(m!\) radial orders have equal weight by exchangeability. The incompatible sectors and the first-list bad part have negligible integral by the Hölder argument. We conclude
\[
 \frac{I_\pi}{J^m}\ \longrightarrow\
 \frac{\#\{\text{compatible radial orders for }\pi\}}{m!}.
 \tag{4}
\]

## 3. Counting the compatible orders

Relabel the observation indices to fix \(\pi_1=(1,\dots,m)\). In coefficient space the first suffix vectors are \(s_j={\bf1}_{\{j,j+1,\dots,m\}}\). For a radial order \(\tau\), let \(V_k=\operatorname{span}\{s_{\tau(1)},\dots,s_{\tau(k)}\}\). Append a formal position \(0\) with coefficient fixed at zero. Then \(V_k\) consists exactly of coefficient vectors constant on the blocks of \(\{0,1,\dots,m\}\) formed by cutting immediately before \(\tau(1),\dots,\tau(k)\), with coefficient zero on the block containing \(0\). There are \(k\) other blocks.

A suffix vector from another list lies in \(V_k\) if and only if it is the indicator of a nonempty union of whole non-anchor blocks. The largest-input map is bijective if and only if exactly \(k\) suffix vectors lie in \(V_k\) for every \(k\): the number in \(V_k\) counts precisely the rows with largest input among the first \(k\), and taking differences enforces one per index. Since the alternate suffixes form a strictly nested chain, exactly \(k\) such unions occur precisely when each non-anchor block is a contiguous chunk in the alternate permutation and all the labels of the anchor block appear first. Indeed, \(k\) nested nonempty unions of \(k\) blocks must add one whole block at a time, finishing at the union of all \(k\); the complement of the largest suffix consists of the remaining anchor labels. The statement permits an empty anchor chunk after deleting the formal position \(0\).

The sequential cuts describe a binary tree: start from \(\{0,\dots,m\}\) and split its current interval blocks according to \(\tau\). The chunk condition at every stage is equivalent to ordering the two children independently at every split, except that the child containing \(0\) must precede its partner. For necessity, consecutive partitions keep the parent contiguous and both children contiguous, so each parent expands by one of its two child orders; for sufficiency recursive expansion gives the required chunks at every stage. This representation has no double counting: both children at a non-anchor split contain distinct genuine labels, whose relative order detects the choice. The forced splits are precisely the insertions of a new leftmost cut, including the first cut. Write \(R(\tau)\) for their number, the number of record minima in the list \(\tau(1),\dots,\tau(m)\). Each other walk has \(2^{m-R(\tau)}\) possible compatible orders, independently of the choices for other walks.

Summing (4) over the \((m!)^r\) lists cancels the denominator \(m!\) against the initial relabeling. The mixed moment after division by \(J^m\) tends to
\[
 \sum_{\tau\in\mathfrak S_m} 2^{(r-1)(m-R(\tau))}
 =\theta^{-m}\,\theta(\theta+1)\cdots(\theta+m-1).
 \tag{5}
\]
For the equality, \(\sum_\tau x^{R(\tau)}=x(x+1)\cdots(x+m-1)\) by inserting the largest label into a permutation of size \(m-1\): only first position creates an additional record and the other \(m-1\) choices leave the count unchanged. Formula (5) consists exactly of the moments of the mean-one Gamma in (1).

## 4. Distribution and moment convergence at deterministic times

At the geometric rectangle the method of moments applies at each fixed site since the limiting Gamma has a moment generating function near zero. The normalized difference between any two site counts tends to zero in \(L^2\) by the three mixed second-moment limits in (5). This gives joint convergence there with all coordinates equal.

At a deterministic integer \(n\), fix \(0<\delta<1\). For \(\lambda=n^{-(1+\delta)}\) all geometric horizons exceed or equal \(n\) with probability tending to one. For \(\lambda=n^{-(1-\delta)}\) all are at most \(n\) with probability tending to one. Monotonicity in every horizon, on the same underlying walks, sandwiches each joint lower-orthant probability for \(L_n(a)/(C\log n)\) between the corresponding geometric probabilities up to \(o(1)\). Relative to \(C\log n\), the geometric normalization \(J\) tends to \(1+\delta\) or \(1-\delta\), respectively. Now let \(\delta\downarrow0\); the shared Gamma vector has continuous lower-orthant probabilities, yielding (1).

For uniform integrability of every polynomial in the normalized counts, use \(\lambda=1/n\). The event \(\{T_i\ge n \text{ for all }i\}\) has probability \(e^{-r}\) and is independent of the walks. Consequently for each positive integer \(k\),
\[
 {\mathbb E}\left[\left(\sum_{a\in A} L_n(a)\right)^k\right]
 \ \le\ e^r\,{\mathbb E}\left[\left(\sum_{a\in A} L_{1/n}(a)\right)^k\right]
 =O((\log n)^k).
\]
Use a strictly higher power than the polynomial degree to conclude uniform integrability and hence convergence of all stated moments. In the simple symmetric case \(\Sigma_i=I/d\); inserting the spherical area \(2\pi^r/\Gamma(r)\) gives the stated \(C\). \(\square\)
