# No random sparse reconstruction despite an exponentially small Glauber gap

Proposed proof, not externally refereed.

[Galicza–Pete, Question 8.11](https://arxiv.org/pdf/2406.09232#page=71) ([published form](https://doi.org/10.1007/s00440-025-01395-4)) asks whether, for any spin system on a sequence of finite transitive graphs, a uniformly positive rate-one single-site Glauber spectral gap is equivalent to no random sparse reconstruction. The authors add the finite energy condition, but do not assume a finite-range Gibbs specification. The implication from no random sparse reconstruction to a positive gap is false. We construct dihedrally invariant binary spin laws on simple cycles; the conditional probability of each spin value is bounded below by the same positive constant at every volume, and the laws have fair independent marginals on every subset of at most \(\epsilon n\) sites. For *every* real observable \(f\) and every independent random reveal set \(U\), the expected \(L^2\) clue is at most \(C\max_x\mathbb P(x\in U)\). Yet the rate-one heat-bath spectral gap is at most \(C n e^{-cn}\). The counterexample is a nonlocal spin law, not a local Gibbs or ferromagnetic example. We do not decide whether a positive gap implies no random sparse reconstruction. A targeted search did not locate the same counterexample; the ingredients are ordinary product Fourier characters, random binary subspaces, and Hamming concentration.

## 1. Linearly many independent coordinates preclude random sparse reconstruction

Suppose a law \(\mu\) on \(\{0,1\}^n\) has every marginal of size at most \(t\) equal to independent fair bits. Put \(\ell=\lfloor t/2\rfloor\) and \(\chi_S(x)=(-1)^{\sum_{i\in S}x_i}\). The entire collection of characters \(|S|\le\ell\) is orthonormal in \(L^2(\mu)\), because the product of two distinct characters has nonempty support of size at most \(2\ell\). For each \(A\) of size at most \(\ell\), these characters with support in \(A\) form a basis for its revealed-coordinate space. Thus for centered \(f\),
\[
 \operatorname{Var}_\mu(\mathbb E_\mu[f\mid X_A])
    =\sum_{\varnothing\ne S\subseteq A}\langle f,\chi_S\rangle_\mu^2 .
\]
Let \(U\) be independent of \(X\) and \(\eta=\max_i\mathbb P(i\in U)\). Each nonempty \(S\) is included in \(U\) with probability at most \(\eta\). Therefore Bessel's inequality bounds the expectation of the right-hand side restricted to \(|U|\le\ell\) by \(\eta\operatorname{Var}_\mu(f)\). On the remaining event the normalized clue is at most one, and \(\mathbb P(|U|>\ell)\le n\eta/(\ell+1)\). Hence
\[
             \mathbb E_U\,\operatorname{clue}_\mu(f\mid U)
                  \le (1+n/(\ell+1))\eta.                                  \tag{1}
\]
This is uniform in \(f\) without a nondegeneracy or boundedness assumption. In particular it applies to events whose probabilities tend to zero. If both \(f\) and the law are invariant under a transitive group, independently translating a fixed \(A\) preserves the clue, so (1) also bounds deterministic invariant-observable clue by \(C|A|/n\). The theorem only needs the independent random-reveal convention of Galicza–Pete Definition 1.3.

## 2. A symmetric family of well-separated centers

For every large \(n\), index coordinates by the vertices of the cycle \(C_n\) and let \(D_n\) be its dihedral group of coordinate permutations. Take an \(n\times k\) matrix \(A\) of independent fair binary entries over \(\mathbb F_2\), with \(k=\lfloor n/20\rfloor\). For \(a\in\mathbb F_2^k\), \(g\in D_n\), \(e\in\{0,1\}\), call
\[
                        c(a,g,e)=g A a+e{\bf1}
\]
a center. Addition in this expression is binary. We show that for suitable fixed \(\epsilon,\delta>0\) the matrix can be chosen so that:

* The uniform vector \(A a\), where \(a\) is uniformly distributed, has uniform marginal on every coordinate set of size \(\le t=\lfloor\epsilon n\rfloor\).
* Every two distinct centers have Hamming distance at least \(\delta n\), and centers coming from distinct \(a\)'s cannot coincide.

Let \(h_2\) be binary entropy in base two. A fixed nonzero vector \(w\in\mathbb F_2^n\) is orthogonal to all columns of \(A\) with probability \(2^{-k}\). The union bound over weights \(\le t\) is at most \(2^{n h_2(\epsilon)-k}=o(1)\) if \(h_2(\epsilon)<1/20\). Having no such vector means the restriction of the map \(a\mapsto Aa\) to any \(t\) coordinates is surjective, proving the first property.

For the second, after applying a common inverse permutation it suffices to bound the weights of
\(Aa-gAa'+e{\bf1}\) for all \(a,a',g,e\). If the two messages are distinct, this vector is uniform: two distinct nonzero messages are linearly independent over \(\mathbb F_2\), and when one is zero the other image is uniform. If \(a=a'\ne0\) and \(g\ne1\), it is uniform on a translate of the image of \(I-g\). On the binary space this image has dimension \(n-\#\{\text{coordinate cycles of }g\}\), since the kernel consists exactly of vectors constant on each cycle. For a nontrivial rotation there are no fixed coordinates; a reflection has at most two, and all other cycles have length at least two. Thus the dimension is at least \((n-2)/2\). The remaining cases (\(a=a'=0\), or same message and identity relative permutation) are zero or \({\bf1}\); zero only identifies centers with the same message. In every genuinely random case the chance of weight below \(\delta n\), including weight zero, is at most \(2^{n h_2(\delta)-(n-2)/2}\). The union bound over at most \(4n 2^{2k}\) tests tends to zero if \(h_2(\delta)<1/4\). Hence choose a deterministic matrix satisfying both properties. No efficient construction or optimization over matrices is needed.

## 3. Uniform finite energy and the bottleneck

Choose mutually independent \(a,g,e\) uniformly and let \(X=c(a,g,e)+Z\), where the \(Z_i\) are independent Bernoulli(\(p\)) bits, independent of the center, with fixed \(0<p<q<\delta/4\). The law is invariant under the full automorphism group \(D_n\) of \(C_n\), and under global spin flip from the extra bit \(e\). Each shifted or complemented center law has the \(t\)-wise uniformity of §2; independent site noise preserves it, and so does their mixture. Consequently (1) holds with a volume-independent prefactor and there is no random sparse reconstruction in the stated sense. In fact the local weak limit of the spin laws on the cycles is an independent fair-spin field on the line. Finite energy is uniform: conditional on the center, the conditional probability that \(X_i=1\) even after all other coordinates are given is either \(p\) or \(1-p\). Averaging the posterior center distribution leaves it in \([p,1-p]\) for every conditioning configuration, all of which have positive mass.

The balls of Hamming radius \(R=\lfloor q n\rfloor\) about distinct centers are disjoint. Give each center the label \(a_1\) of its message, well-defined by §2, and let \(F=1\) on the radius-\(R\) balls of label-one centers and \(F=0\) elsewhere. Conditionally on the sampled center, with probability \(1-e^{-cn}\) the binomial noise size is at most \(R-1\); on that event \(F(X)=a_1\). In particular \(\operatorname{Var}_\mu(F)\) is bounded away from zero. Let \(B\) be the complement of the union of **all** radius-\((R-1)\) balls. Its stationary probability is at most \(e^{-cn}\), again by comparing to the true sampled center. A single-site resampling cannot change \(F\) starting from outside \(B\), because the resulting configuration still lies in the same radius-\(R\) ball. Thus its continuous-time Dirichlet form, with each site clock having rate one, is bounded by
\[
 \mathcal E(F,F)=\tfrac12\sum_{i=1}^{n}
             \mathbb E[(F(X^{(i)})-F(X))^2]
              \le \tfrac n2 \mu(B)\le C n e^{-cn},
\]
where \(X^{(i)}\) retains the other sites and resamples site \(i\) from its conditional law. The variational spectral-gap formula gives the same exponential upper bound on the gap. This proves the claimed separation with full support, uniform finite energy, and transitivity, under the exact single-site clock convention of Question 8.11.
