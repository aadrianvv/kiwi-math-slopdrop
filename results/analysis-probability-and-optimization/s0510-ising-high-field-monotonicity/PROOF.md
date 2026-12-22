# A uniform field reverses mean-field Ising relaxation monotonicity

Research draft, 18 December 2026. [Kargin, *Relaxation time is monotone in temperature in the mean-field Ising model*, Statist. Probab. Lett. **81** (2011), 1094–1097](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/kargin/publications/kargin11_relaxation_monotone.pdf#page=2), Theorem 1, asserts for the heat-bath chain on every complete graph, at every fixed uniform external field, that strengthening the common ferromagnetic coupling cannot increase the spectral gap. This statement is **false for nonzero uniform field**. The published proof uses reflection of all spins on [p. 1097](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/kargin/publications/kargin11_relaxation_monotone.pdf#page=4), which intertwines \(H\) and \(-H\), not the chain with itself unless \(H=0\). The zero-field theorem is not challenged. In particular [Levin–Peres–Wilmer, Question 2](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=375), stated without field, is not refuted. Targeted searches, the journal landing page, and the author's current publications page found no erratum or matching calculation; this is not a certification of priority.

**Theorem.** Use the Gibbs law with weight \(\exp(J\sum_{i<j}\sigma_i\sigma_j+H\sum_i\sigma_i)\) and one rate-one heat-bath clock per spin. Write \(\gamma_n(J,H)\) for its spectral gap in continuous time; the single-update discrete-time gap is \(\gamma_n/n\). Set \(z=e^{2J}>1\) and \(h=e^{-2H}\). For each fixed \(n\ge2\) and fixed \(J>0\),
\[
 \gamma_n(J,H)=1-(n-1)h\,z^{-(n-3)}(1-z^{-2})+O_{n,J}(h^2)
 \qquad(H\to+\infty).
 \tag{1}
\]
For every \(n\ge4\) and any fixed \(J_2>J_1>\frac14\log((n-1)/(n-3))\), one has \(\gamma_n(J_2,H)>\gamma_n(J_1,H)\) for every sufficiently large fixed \(H\). For a small exact witness, use \(n=4\), \(e^{2H}=64\), \(e^{2J_1}=2\), \(e^{2J_2}=4\). Then
\[
 \gamma_4(J_1,H)<\frac{123}{125}<\gamma_4(J_2,H).
 \tag{2}
\]
In the convention of Kargin's Eq. (2), this says the discrete-time \(\lambda_2\) strictly **decreases** as the common \(J\) is increased while \(H\) is held fixed.

## 1. Transfer of the full-chain gap

Let \(P_t\) be the continuous-time heat-bath semigroup. For \(J\ge0\) it sends increasing functions to increasing functions, by common update clocks and uniforms and the monotonicity of the single-spin conditional probabilities. Choose an increasing function with nonzero projection onto the first nonconstant eigenspace of \(-\mathcal L\), where \(\mathcal L\) is the full generator. Such a function exists because indicators of principal upper sets of the Boolean cube linearly span all functions by finite triangular inversion. Subtract its stationary mean, apply \(P_t\), multiply by \(e^{t\gamma_n}\), and send \(t\to\infty\). The spectral theorem gives an increasing, nonconstant eigenfunction for \(\gamma_n\). Averaging it over all coordinate permutations preserves that eigenvalue and does not make it constant, because its values at the all-plus and all-minus states are distinct and unchanged by the average. This is the magnetization reduction also cited by Kargin; the argument works at every field.

Writing \(k\) for the number of plus spins, the lumped process on \(0,\ldots,n\) has up/down rates
\[
 b_k=(n-k)p_k,\qquad d_{k+1}=(k+1)(1-p_k),\qquad
 p_k=(1+h z^{n-1-2k})^{-1}\quad(0\le k<n);
 \qquad b_n=d_0=0.
 \tag{3}
\]
The full gap is exactly the smallest positive eigenvalue of this birth–death generator with sign reversed: the averaging just proved one inequality, and every lumped eigenfunction lifts for the other.

Write \(u_k=f(k+1)-f(k)\) for \(0\le k<n\). The difference map is an isomorphism after quotienting by constants, so the nonzero eigenvalues of the negative generator are exactly those of
\[
 Au(k)=(b_k+d_{k+1})u_k-b_{k+1}u_{k+1}-d_k u_{k-1}.
 \tag{4}
\]
Terms outside the index range are omitted. For \(h>0\), \(A\) is diagonally similar to a real symmetric tridiagonal matrix with diagonal \(D_k=b_k+d_{k+1}\) and off-diagonal entry \(-\sqrt{b_kd_k}\) between \(k-1\) and \(k\). All gaps here are for the original chain, not merely a bound from testing one observable.

## 2. High-field perturbation

The **unsymmetrized** entries in (4) are analytic at \(h=0\). There the matrix is upper triangular, with diagonal \(n,n-1,\ldots,1\); hence the simple eigenvalue near \(1\) is analytic in \(h\). For small positive \(h\) it is the smallest eigenvalue, by continuity and separation from all the other eigenvalues at \(h=0\).

For its first derivative, let \(B(\lambda,h)\) be the leading \((n-1)\times(n-1)\) block of \(A-\lambda I\). It is invertible near \((1,0)\), and the last diagonal entry of \(B(1,0)^{-1}\) is exactly \(1/(2-1)=1\), since \(B(1,0)\) is upper triangular. The Schur complement at \(\lambda=\gamma_n\) therefore says
\[
 0=D_{n-1}-\gamma_n
    -b_{n-1}d_{n-1}\big[B(\gamma_n,h)^{-1}\big]_{n-2,n-2}.
\]
Now
\(D_{n-1}=1+(n-1)h z^{-(n-1)}+O(h^2)\) and
\(b_{n-1}d_{n-1}=(n-1)h z^{-(n-3)}+O(h^2)\), directly from (3). The inverse entry is \(1+O(h)\), giving (1).

For \(n\ge4\), \((n-1)z^{-(n-3)}(1-z^{-2})\) is strictly decreasing for \(z^2>(n-1)/(n-3)\), by differentiation. Subtract (1) at two fixed such couplings and then take a sufficiently large \(H\). This does not require a limit in the graph size. The gap is actually nonmonotone at those fields: it equals \(1\) at \(J=0\), drops strictly below \(1\) at each chosen positive fixed \(J\) when \(H\) is sufficiently large, and tends to zero as \(J\to\infty\) at that fixed \(H\) (use the Rayleigh quotient of the all-plus indicator; the equilibrium all-plus and all-minus masses both converge to strictly positive limits, while the rate of leaving all-plus tends to zero).

## 3. Exact four-spin certificate

Set \(r=123/125\). For \(n=4\) and \(h=1/64\), the following table records exact diagonals and squared off-diagonals of the symmetric representative of (4), and signs of the leading principal minors \(M_1,\ldots,M_4\) of that representative minus \(rI\). Write \(C_k=b_kd_k\).
\[
\begin{array}{c|c|c|c}
z&(D_0,D_1,D_2,D_3)&(C_1,C_2,C_3)&
        \big(\operatorname{sgn} M_i\big)_{i=1}^4\\ \hline
2&(11/3,\ 98/33,\ 259/129,\ 172/171)&
       (32/99,\ 512/4257,\ 512/22059)&(+,+,+,-)\\
4&(5/2,\ 50/17,\ 515/257,\ 4100/4097)&
       (24/17,\ 1024/4369,\ 12288/1052929)&(+,+,+,+)
\end{array}
\]
These signs follow from \(M_0=1\), \(M_1=D_0-r\),
\(M_{k+1}=(D_k-r)M_k-C_k M_{k-1}\) for \(k=1,2,3\). The respective final minors are
\(-667663534616/59240478515625\) and \(10686072198438/4370066650390625\).
At \(z=2\) the determinant is negative, so some eigenvalue of the shifted matrix is negative. At \(z=4\) all leading principal minors are positive, so every eigenvalue of the shifted matrix is strictly positive. This proves (2) without a numerical eigenvalue calculation.
## Earlier related counterexample

Yan Ru Pei (9 December 2026), [DOI 10.5281/zenodo.24993928](https://doi.org/10.5281/zenodo.24993928), already gives a high-field reversal on a three-vertex path with unequal couplings and explicitly notes that Kargin’s Theorem 1 is not contradicted. The distinct result here concerns the actual complete-graph/common-coupling setting and arbitrary-graph first-order expansion. We do not claim first reversal for arbitrary bonds.
