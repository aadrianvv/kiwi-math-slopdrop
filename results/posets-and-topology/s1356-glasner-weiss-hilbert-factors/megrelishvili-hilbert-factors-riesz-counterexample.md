# A binary factor of a compact Hilbert-representable system is not Hilbert representable

**Theorem.** There is a compact metrizable Hilbert-representable \(\mathbb Z\)-space with a continuous equivariant factor onto a countable binary subshift that is not Hilbert representable. Both spaces have a dense two-sided orbit. In particular the answer to Megrelishvili's Question 7.6 is no, already for the discrete group \(\mathbb Z\).

The exact published target is [Megrelishvili, *Topological transformation groups: selected topics*, Open Problems in Topology II (2007), Question 7.6, printed p. 433](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=11), on closure of compact metric Hilbert-representable \(G\)-spaces under factors. It was reiterated by [Glasner–Megrelishvili, *Representations of dynamical systems on Banach spaces*, Question 5.12(3)](https://www.math.tau.ac.il/~glasner/papers/GM290413.pdf#page=23) and by [Ben Yaacov–Ibarlucía–Tsankov, *Eberlein oligomorphic groups*, Question 1.7](https://math.univ-lyon1.fr/~tsankov/papers/Eberlein-oligom.pdf#page=8). [Glasner–Megrelishvili, *More on tame dynamical systems*, immediately before Remark 4.9](https://u.cs.biu.ac.il/~megereli/finalt250417.pdf#page=12) states the precise \(\mathbb Z\)-question and asks also whether the cyclic subshift of a Hilbert function must be Hilbert representable. This example answers both questions negatively. No claim is made on the narrower recurrent-transitive alternatives in [Glasner–Weiss, *On Hilbert dynamical systems*, Problems 8.1–8.2](https://arxiv.org/pdf/1005.0230#page=13) (whose broad factor reformulation cites the same 2007 question as Problem 996).

Here Hilbert representability means a continuous injective equivariant map to a Hilbert space with its weak topology and a linear isometric \(\mathbb Z\)-action. Equivalently one can use the weak-star dual ball of a real Hilbert space and the induced action; Riesz identification, and rescaling a bounded compact image if needed, yield this formulation.

## 1. Isolating the powers of three with a Hilbert coefficient

Put \(D=\{0\}\cup\{\pm 3^j:j\ge 0\}\) and define the probabilities
\[
   d\mu_N(\theta)=\prod_{j=0}^{N}(1+\cos(3^j\theta))\,\frac{d\theta}{2\pi}
\]
on the circle. In the expansion, each frequency is a sum of distinct powers of three with coefficients in \(\{-1,0,1\}\). Such finite digit strings have distinct sums: at the highest place of disagreement, a difference of at least \(3^j\) dominates the lower sum of absolute differences, at most \(2\sum_{i<j}3^i=3^j-1\). In particular only the all-zero choice gives frequency zero, proving total mass one. Every integer \(m\) has a finite such expansion, by choosing the residue in \(\{-1,0,1\}\) modulo three and iterating on the quotient, which strictly decreases \(|m|\) for \(|m|\ge2\). Let \(w(m)\) be its number of nonzero digits. Every subsequential weak limit \(\mu\) of the probabilities has
\[
   \widehat\mu(m)=2^{-w(m)}.
\]
Indeed the relevant Fourier coefficient of the product is this value once the digit string fits. In particular it is at least \(1/2\) precisely on \(D\) and at most \(1/4\) off \(D\).

Let \(H=L^2(\mu;\mathbb C)\), regarded as a real Hilbert space with inner product the real part of the complex inner product. Let \(U\) multiply by \(e^{i\theta}\), and let \(Y\) be the weak closure in \(H\) of \(\{U^n1:n\in\mathbb Z\}\). The operator \(U\) is orthogonal and the weak unit ball is compact metrizable, since \(H\) is separable. Thus \(Y\) is a compact metrizable Hilbert-representable \(\mathbb Z\)-space.

Choose continuous \(q:\mathbb R\to[0,1]\), equal to zero on \((-\infty,1/4]\) and one on \([1/2,\infty)\). For the shift \(Tx(k)=x(k+1)\), the map
\[
   \pi(y)(k)=q\big(\langle U^k y,1\rangle_H\big)
\]
is continuous in the product topology and equivariant. For \(x_0=1_D\) it sends \(U^n1\) to \(T^nx_0\). By continuity and compactness, its image is exactly \(X_D=\overline{\{T^nx_0:n\in\mathbb Z\}}\), contained in the closed binary product. In particular \(1_D\), a continuous observable pulled back from \(Y\), is a Hilbert function in the uniform-closure sense of [Ben Yaacov–Ibarlucía–Tsankov, Remark 1.6(2)](https://math.univ-lyon1.fr/~tsankov/papers/Eberlein-oligom.pdf#page=8). Directly, uniform polynomial approximation to \(q\) on \([-1,1]\), and the fact that powers of \(\widehat\mu\) are Fourier transforms of convolution powers, give the same assertion.

## 2. The obstruction to any Hilbert embedding

Write \(e_k\) for the binary sequence with its only one at \(k\), and \(\mathbf0\) for the zero sequence. For \(d_j=3^j\), the distance from \(d_j\) to the other elements of \(D\) tends to infinity; hence
\[
   T^{d_j}x_0\longrightarrow e_0,\qquad
   T^{-d_j}e_0=e_{d_j}\longrightarrow\mathbf0 .
\]
The three points belong to \(X_D\), and \(\mathbf0\) is fixed. In fact the only orbit limits outside the dense orbit itself are \(\mathbf0\) and the \(e_k\): along \(|n_j|\to\infty\), two fixed distinct coordinates cannot both lie in \(D-n_j\) infinitely often, because the gaps between consecutive elements of \(D\) tend to infinity at both ends. This shows countability.

Suppose an equivariant weak Hilbert embedding exists, with vectors \(\xi,\zeta,\eta\) for \(x_0,e_0,\mathbf0\) and orthogonal generator \(V\) (or unitary in a complex realization). Then \(V\eta=\eta\), and equivariance and weak continuity give \(V^{d_j}(\xi-\eta)\rightharpoonup\zeta-\eta\) and \(V^{-d_j}(\zeta-\eta)\rightharpoonup0\). It follows that
\[
   \|\zeta-\eta\|^2
   =\lim_j\langle \zeta-\eta,V^{d_j}(\xi-\eta)\rangle
   =\lim_j\langle V^{-d_j}(\zeta-\eta),\xi-\eta\rangle
   =0 .
\]
This violates injectivity. The obstruction is the same pair of forward and inverse times, not merely a general failure of Fourier–Stieltjes representability of one observable.

## Scope and prior

The Riesz product and the weak Hilbert orbit construction are classical. The distinction from [Megrelishvili, *Reflexively representable but not Hilbert representable compact flows and semitopological semigroups* (2008)](https://www.impan.pl/shop/en/publication/transaction/download/product/87528) is that his compact metrizable example for Downarowicz's question is obtained from a weakly almost periodic function outside the Hilbert function algebra; it does not give a factor of a Hilbert-representable compact flow, and his Question 3.20 asks the factor question separately. For Eberlein oligomorphic groups the affirmative result of Ben Yaacov–Ibarlucía–Tsankov is in a different group class. The present example retains the Hilbert-function algebra under the quotient while losing the Hilbert embedding. A targeted literature search did not locate this factor counterexample in an earlier source; the claim is a complete answer to the stated question, not an exhaustive certification of priority.
