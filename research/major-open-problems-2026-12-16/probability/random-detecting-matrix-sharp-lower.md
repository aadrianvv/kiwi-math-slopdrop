# A matching lower threshold for independent random detecting matrices

Research companion to *The Poisson threshold for random distinct subset sums*, December 2026. The novelty claim is the iid failure direction, not the classical Erdős–Rényi iid upper bound.

**Theorem.** Let \(\mathcal D\subset\mathbb Z\) be finite, symmetric, contain zero, and have gcd one, with \(b=|\mathcal D|\ge3\). Let \(A\) be an \(m\times n\) matrix of iid entries from a fixed, nonconstant integer distribution with a finite fourth absolute moment. For every fixed \(\epsilon>0\),
\[
 \begin{array}{ll}
 m\le(2\log b-\epsilon)n/\log n
 &\Longrightarrow\ \mathbb P(\ker A\cap(\mathcal D^n\setminus\{0\})\ne\varnothing)\longrightarrow 1,\\
 m\ge(2\log b+\epsilon)n/\log n
 &\Longrightarrow\ \mathbb P(\ker A\cap(\mathcal D^n\setminus\{0\})\ne\varnothing)\longrightarrow 0 .
 \end{array}
\]
All logarithms in this formula are natural. For Bernoulli-\(1/2\) entries and \(\mathcal D=\{-1,0,1\}\), this gives a sharp all-input threshold \(2\log_2(3)n/\log_2 n\) for independent uniform coin weighings (equivalently, injectivity on \(\{0,1\}^n\)). For an iid signed query matrix it gives the same sharp threshold for independent uniform reference vertices to resolve the Hamming cube, since differences of Hamming distances are signed linear sums. Sampling the \(m=O(n/\log n)\) binary rows or reference vertices without replacement has the same threshold, by conditioning on the rows being distinct, an event of probability \(1-O(m^2/2^n)\). This is not a random pair-of-inputs guarantee or a lower bound on optimized deterministic coin weighing schemes.

## 1. Type and binomial estimates

One may shift and divide the entry law by the lattice span of its support, obtaining an integer law \(Y\) of span one and variance \(\sigma^2>0\). For the lower proof all chosen relations have coefficient sum zero, so this change does not affect their kernel event. For the upper direction, shifting changes an output target by a fixed multiple of the coefficient sum, and division either leaves an integer target or makes the event impossible. It therefore suffices to bound maximal atoms for the normalized law.

Write \(d(t)=\operatorname{dist}(t,2\pi\mathbb Z)\). Its characteristic function satisfies \(|\phi_Y(t)|\le \exp(-c_0 d(t)^2)\) for some fixed \(c_0>0\): Taylor expansion using positive finite variance gives the local bound, and span one means modulus strictly below one at every nontrivial point modulo \(2\pi\), giving a uniform compact remainder. Therefore the sum of \(h\) independent copies of \(Y\) has maximal atom at most \(C/\sqrt h\), by Fourier inversion. Conditioning on all except one variable also bounds a nonzero scalar-row kernel probability by the maximal atom of the entry law, a constant \(\rho_0<1\).

The classical upper in the binary model, and the same estimate in this generality, follows directly. For coefficient vectors of support \(h\ge n/\log^2 n\), one nonzero coefficient occurs at least \(h/(b-1)\) times. Condition on the other coordinates and use the preceding atom bound. The total probability over such vectors is at most \(b^n(C\log n/\sqrt n)^m=o(1)\) at the upper threshold. For smaller support there are \(\exp(O_{\mathcal D}(n\log\log n/\log^2 n))\) choices by binomial counting, and the factor \(\rho_0^m\) suffices.

For the lower choose \(\mathcal T_n\subset\mathcal D^n\) to have the fixed type in which each nonzero letter occurs \(r=\lfloor n/b\rfloor\) times and zeros take the remainder. Thus all rows have sum zero and common squared norm \(L_n=r\sum_{a\in\mathcal D}a^2\asymp n\). Stirling gives \(|\mathcal T_n|=\exp(n\log b+O(\log n))\). For \(\xi,\eta\in\mathcal T_n\) put \(\rho=\xi\cdot\eta/L_n\). Conditional on fixed \(\xi\) and uniform \(\eta\in\mathcal T_n\),
\[
 \mathbb P(|\rho|>t)\le 2e^{-c_1nt^2}. \tag{1}
\]
For example expose the random permutation of the fixed multiset of \(\eta\) letters one position at a time. The conditional possibilities for the next letter can be coupled by a transposition in the remaining multiset (swap with a uniformly chosen matching occurrence), changing the dot product by at most \(4(\max|\mathcal D|)^2\). Azuma gives (1) since the expected dot product is zero. Say a pair is typical if all the two-dimensional axis column types \((a,0),(0,a)\), \(a\ne0\), occur at least \(\gamma n\) times, for a fixed small \(\gamma>0\) depending only on \(\mathcal D\). For fixed \(\xi\), the counts of each type in its position class are hypergeometric with means bounded below by a constant times \(n\), so the atypical probability is \(O(e^{-c_2 n})\).

## 2. Uniform return estimates in one and two coordinates

For a single \(\xi\in\mathcal T_n\), let \(q_n\) be its kernel probability in one random row; for a pair let \(q_{\xi,\eta}\) be their joint return probability. With the same fixed law as above,
\[
 q_n=(2\pi\sigma^2L_n)^{-1/2}(1+O(n^{-1})),\qquad
 q_{\xi,\eta}=q_n^2(1-\rho^2)^{-1/2}(1+O(n^{-1})) \tag{2}
\]
uniformly on typical pairs in the second formula. Here is the needed relative error and lattice localization. For either dimension \(k=1,2\), let \(v_i\) denote the columns of the coefficient matrix. Fourier inversion uses \(\prod_i\phi_Y(v_i\cdot t)\) on \([-\pi,\pi]^k\). The abundant axis column types and Bézout's identity for \(\mathcal D\) give \(\max_{a\in\mathcal D}d(a t_j)\ge |t_j|/C\) for each \(j\); the characteristic bound therefore majorizes the full integrand by \(e^{-c n|t|^2}\). There are no other common Fourier peaks. The abundant axis types also give \(\sum_i v_iv_i^\top\ge c'n I\).

Write \(\psi\) for the centered characteristic function. It may replace \(\phi_Y\) in the product since \(\sum v_i=0\). A local logarithm has
\[
 \log\psi(s)=-\sigma^2s^2/2+i\gamma_3 s^3+O(|s|^4)
\]
with real \(\gamma_3\), by the finite fourth moment and conjugate symmetry. Set \(t=u/\sqrt n\), and truncate the integral to the symmetric box \(|u|_\infty\le n^{1/12}\); the discarded tail is Gaussian-small. On this box the summed cubic is imaginary odd of size \(O(|u|^3/\sqrt n)\), and the summed remainder \(O(|u|^4/n)\). Expanding their exponential to first order in the cubic, the odd term integrates to zero against the even Gaussian. The integrated remaining error is \(O(1/n)\) relative to the main term: it is bounded by \(C n^{-1}\int (|u|^4+|u|^6)e^{-c|u|^2}\,du\), while the main rescaled Gaussian integrals are bounded below by a positive constant. The covariance is \(\sigma^2 L_n\) in dimension one and \(\sigma^2L_n\begin{pmatrix}1&\rho\\ \rho&1\end{pmatrix}\) in dimension two. This proves (2), including the absence of a phase/mean error.

If \(|\rho|\le1-\delta\) for any fixed \(\delta>0\), even for atypical pairs we have \(q_{\xi,\eta}\le C_\delta/n\). Indeed the two-coordinate covariance has least eigenvalue of order at least \(\delta n\). There must therefore be two nonparallel column types each with positive-order multiplicity (constant depending only on \(\mathcal D,\delta\)): otherwise all types with frequency at least a small constant would span at most a line, and projection perpendicular to that line leaves only the small-frequency types, contradicting the eigenvalue lower bound. Condition on the variables outside the two chosen types. Their two independent scalar outputs are uniquely specified by the joint equation since their direction vectors are independent, and the product of their maximal atom bounds is \(O(1/n)\).

## 3. Second moment at the lower threshold

Count \(W=\sum_{\xi\in\mathcal T_n}\mathbf1_{A\xi=0}\), keeping both signs (irrelevant to whether there is a witness). Its normalized second moment is
\[
 \frac{\mathbb E W^2}{(\mathbb E W)^2}=
 \mathbb E_{\xi,\eta\ {\rm uniform\ independent\ in}\ \mathcal T_n}
        \left(\frac{q_{\xi,\eta}}{q_n^2}\right)^m .
\]
These are *uniform balanced coefficient rows*, not independent random inputs to the coin problem; every one defines an actual pair of different inputs when \(\mathcal D=\{-1,0,1\}\). The typical event gives \(|\rho|\) bounded away from one through its axis counts. Formula (2) and \(m=O(n/\log n)\) bound its contribution by
\[
 (1+o(1))\mathbb E e^{C m\rho^2}=1+o(1).
\]
The last estimate follows directly by integrating the tail (1), giving \(1+O(m/n)\). The atypical pairs with \(|\rho|\le1-\delta\) contribute at most \(O(e^{-c n})C_\delta^m=o(1)\) by §2.

For \(|\rho|>1-\delta\), \(\eta\) has Hamming distance at most \(2\delta L_n\le C\delta n\) from \(\xi\) or \(-\xi\), since the squared Euclidean distances are \(2L_n(1\mp\rho)\) and distinct integer letters differ by at least one. The probability of that neighborhood, for either fixed center, is at most \(\exp[-n\log b+\omega(\delta)n+O(\log n)]\) with \(\omega(\delta)\to0\), by a Hamming ball count divided by \(|\mathcal T_n|\). The joint probability always satisfies \(q_{\xi,\eta}\le q_n\), so its multiplier is bounded by \(q_n^{-m}=\exp(\tfrac12 m\log n+O(m))\). With the stated lower bound on savings in \(m\), choose \(\delta\) fixed small enough that \(\omega(\delta)<\epsilon/4\); this contribution is then exponentially small. This includes the diagonal and sign-repeated pairs and does not treat them as independent. The second moment ratio tends to 1, so \(W>0\) with high probability. This is the lower threshold.

## 4. Priority and exact model difference

[Erdős–Rényi (1963), §§2–3](https://www.renyi.hu/~p_erdos/1963-12.pdf) already obtain all-input iid **success** at \((\log_2 9+o(1))n/\log_2 n\) for random binary testing, as explicitly summarized by [Martinsson (2023), p. 2](https://escholarship.org/content/qt5cb9m4f1/qt5cb9m4f1.pdf#page=3). Their smaller \((2+o(1))n/\log_2 n\) number for random testing refers to an unknown input recovered with high probability rather than one random matrix injective on every input. Optimized deterministic all-input testing also has a smaller leading constant via the Cantor–Mills and Lindström constructions, so the lower here is not a new optimal-design lower bound. I did not locate the matching iid all-input failure direction in targeted primary searches around these works, random detecting matrices and hypercube resolving sets; the provisional claim is the lower direction and its alphabet/entry-law scope, not the known upper direction.
