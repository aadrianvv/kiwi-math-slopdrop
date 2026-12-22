# The sharp standard log-Sobolev constant on logarithmically balanced multislices

Research manuscript, 17 December 2026. Independently proof-checked. Targeted searches located the precedents credited below but no matching sharp multislice asymptotic. This is the **standard**, not modified, log-Sobolev inequality.

## 1. Statement and normalizations

Let \(k=(k_1,\ldots,k_m)\), \(m\ge2\), have positive integer entries summing to \(n\). Let \(\Omega_k\) be the words with those multiplicities, \(\pi_k\) their uniform law, and \(w^{ab}\) the word obtained by exchanging positions \(a,b\). Give each unordered transposition rate one, and write
\[
 \mathcal E_k(f)=\frac12\mathbb E_{\pi_k}\sum_{a<b}(f(w^{ab})-f(w))^2,\qquad
 C_k=\sup_{\mathcal E_k(f)>0}\frac{\operatorname{Ent}_{\pi_k}(f^2)}{\mathcal E_k(f)}.
\]
Here \(\operatorname{Ent}_{\pi}(g)=\mathbb E_\pi[g\log g]-\mathbb E_\pi[g]\log\mathbb E_\pi[g]\), \(0\log 0=0\), and logs are natural. Write \(p_i=k_i/n\), \(p_*=\min_i p_i\), \(p^*=\max_i p_i\), \(H(p)=\sum_i p_i\log(1/p_i)\).

**Theorem.** Uniformly over profiles with \(p_*\to0\),
\[
 \limsup \frac{nC_k}{\log(1/p_*)}\le 2.
 \tag{1}
\]
For every sequence with \(p_*\to0\) and \(H(p)/\log(1/p_*)\to1\),
\[
 n C_k=(2+o(1))\log(1/p_*).
 \tag{2}
\]
In particular this holds with \(\log m\) in place of \(\log(1/p_*)\) for any \(m\to\infty\) with
\[
 \log(1/p_*)=(1+o(1))\log m,\qquad
 \log(1/p^*)=(1+o(1))\log m.
 \tag{3}
\]
There is no further restriction on how fast \(m\) grows with \(n\) or on how small the minimum color multiplicity is. Bounded-ratio multiplicities, including all equal multiplicities and the permutation chain, satisfy (3).

In [Salez's normalization](https://doi.org/10.5802/ahl.99) each swap has rate \(1/n\), so \(\tau_{\rm LS}=n C_k=(2+o(1))\log m\) under (3). With one uniformly random unordered swap attempted per unit time, the optimal entropy-to-energy constant is \(\binom n2 C_k=(1+o(1))n\log m\). If one defines the log-Sobolev constant as the infimum of energy divided by entropy, these constants are inverted.

### Lower bound and sharpness

Let \(Z=n!/\prod_i k_i!\). The delta function at any word has entropy \(Z^{-1}\log Z\) and energy \(D_k/Z\), where \(D_k=\sum_{i<j} k_i k_j\) is the number of unordered swaps that change that word. The two directions of each incident edge cancel the factor \(1/2\) in \(\mathcal E_k\). Thus
\[
 C_k\ge \frac{2\log Z}{n^2(1-\sum_i p_i^2)}.
 \tag{4}
\]
Uniformly in all profiles, Stirling's estimate gives \(\log Z=n H(p)+O(n)\): the total logarithmic error is \(O(\log(n+1)+\sum_i\log(k_i+1))=O(n)\). If \(H(p)/\log(1/p_*)\to1\), then \(p^*\to0\), since \(H(p)\le \log 2+(1-p^*)\log(m-1)\le\log 2+(1-p^*)\log(1/p_*)\). Hence \(\sum_i p_i^2\le p^*\to0\), and (4) and (1) imply (2). Under (3), \(H(p)\) lies between the two extreme logarithms (and between \(\log(1/p^*)\) and \(\log m\)), as needed.

## 2. Fidelity of one-site conditioning

For a finite refresh chain with positive weights \(p\), the stationary Dirichlet form of \(K_{st}=p_t\) is exactly \(\operatorname{Var}_p\). [Diaconis–Saloff-Coste, Theorem A.1](https://doi.org/10.1214/aoap/1034968224) give
\[
 \operatorname{Ent}_p(g^2)\le c(p_*)\operatorname{Var}_p(g),
 \qquad c(x)=\frac{\log((1-x)/x)}{1-2x},\ 0<x<1/2,\quad c(1/2)=2 .
 \tag{5}
\]
The function is \(\log(1/x)+O(1)\) uniformly on this interval, including its continuous right endpoint. A one-color state is trivial, with \(C=0\), and its recursion can stop.

Fix a position \(a\), let \(g_s=(\mathbb E[f^2\mid w_a=s])^{1/2}\), and apply entropy decomposition:
\[
 \operatorname{Ent}_{\pi_k}(f^2)
 =\mathbb E[\operatorname{Ent}(f^2\mid w_a)]+\operatorname{Ent}_p(g^2).
\]
For \(s\ne t\), choose \(w\) uniformly in the fiber \(s\), then choose uniformly one of its \(k_t\) sites \(b\) of color \(t\) and swap \(a,b\). The resultant word is uniform in the fiber \(t\): edge reversal is a bijection, and each fiber-\(t\) word has exactly \(k_s\) incoming labeled edges. The reverse triangle inequality in \(L^2\) gives \((g_s-g_t)^2\le \mathbb E[(f(w^{ab})-f(w))^2]\) under this coupling. Since \(k_t=np_t\), the form \(\mathcal D_a=\frac12\mathbb E\sum_{b\ne a}(f(w^{ab})-f(w))^2\) is at least \(n\operatorname{Var}_p(g)\). Also \(\sum_a\mathcal D_a=2\mathcal E_k\). Averaging over \(a\), the marginal entropy terms cost at most \(2c(p_*)\mathcal E_k/n^2\).

For the conditional entropy term, apply the log-Sobolev inequality on \(\Omega_{k-e_{w_a}}\), with the unnormalized swap rates unchanged. Thus for a fixed word and a fixed exchange of distinct colors \(s,t\), the averaged conditional coefficient multiplying that exchange's contribution to \(\mathcal E_k\) is
\[
 \frac1n\sum_\ell(k_\ell-\mathbf1_{\ell=s}-\mathbf1_{\ell=t})C_{k-e_\ell}.
\]
Indeed, the conditioning site cannot be either swapped position; count the available sites of each color in the word. Swaps of equal colors give zero. Omit all summands of weight zero. With \(A(k)=n(n-1)C_k\) for profiles of size \(n\), we obtain for \(n\ge3\)
\[
 A(k)\le \frac{2(n-1)}n c(p_*)+\max_{s\ne t}
   \sum_\ell\frac{k_\ell-\mathbf1_{\ell=s}-\mathbf1_{\ell=t}}{n-2}
             A(k-e_\ell).
 \tag{6}
\]
The maximum is over distinct present colors. At size two with two colors, its swap has raw Dirichlet form twice the symmetric refresh form, so \(C=1\), \(A=2\).

**Policy interpretation.** At each size \(N\ge3\) the player chooses distinct protected colors \(s,t\), then one remaining unit is deleted according to the displayed conditional law. The choice may depend on the whole previous history (even allow randomization revealed before deletion). The protected colors remain present in that deletion, so at least two colors survive through size two. Finite-horizon backward induction in (6) bounds \(A(k)\) by the supremum of the expectation of the sum of the displayed costs plus the base value 2. No independence of the deletion indicators is asserted.

## 3. Permutation bound and the small-population regime

If \(k=\mathbf1_n\), the successor is again all singletons and the state size drops by one. Formula (5) and (6) give exactly
\[
 A(\mathbf1_n)\le 2+2\log((n-1)!)+2\sum_{j=2}^{n-1}\frac{\log j}{j-1}.
\]
On the other hand (4) gives \(A(\mathbf1_n)\ge2\log(n!)\). In particular,
\[
 C_{\mathbf1_n}=\frac{2\log(n!)+O((\log n)^2)}{n(n-1)}
 =\frac{2\log n+O(1)}n .
 \tag{7}
\]
The uniform permutation word projects to any \(\Omega_k\) by grouping the original labels into prescribed colors. The projection intertwines each transposition of positions and has exactly \(\prod_i k_i!\) preimages per word. Pulling back functions preserves entropy and the raw form, so \(C_k\le C_{\mathbf1_n}\). If \(np_*<(\log n)^3\), then \(\log(1/p_*)\ge\log n-3\log\log n\), and (7) implies (1) on this regime.

## 4. Adaptive deletion, uniformly over policies

Suppose now \(np_*\ge(\log n)^3\) and put \(N_0=\lceil n/\log n\rceil\). Consider any policy from Section 2. For a fixed original color \(j\) with proportion \(p_j\), write \(M=K/N\) for its current proportion at size \(N\). Conditional on the past and chosen protected colors, let \(r\in\{0,1\}\) indicate protection of \(j\). The deletion indicator \(X\) has conditional mean \((K-r)/(N-2)\); the proportion increment and its conditional drift are
\[
 M_{\rm next}-M=\frac{M-X}{N-1},\qquad
 \mathbb E[M_{\rm next}-M\mid \text{past, choice}]
 =\frac{r-2M}{(N-1)(N-2)} .
 \tag{8}
\]
One may fix deterministic historical policies, which suffice by the maximizing induction, or include independent randomness for the choices in the pre-deletion sigma fields. These formulas are conditional, not a replacement by hypergeometric samples.

Stop this color on first exiting \([p_j/2,2p_j]\), or on reaching size \(N_0\). Before stopping, sum of absolute drifts is at most \(2/(N_0-1)\); the bound follows by telescoping \(1/((N-1)(N-2))\). The centered increment is at most \(1/(N-1)\) in absolute value. Its conditional variance is at most \(4p_j/(N-1)^2\) for large \(n\), because \((K-r)/(N-2)\le4p_j\). Include the potential crossing increment, whose bound is valid at its live starting state. Thus increments are bounded by \(O(1/N_0)\), and total predictable variance by \(O(p_j/N_0)\). Freedman's maximal martingale inequality, in the two directions, at level \(p_j/4\) bounds the probability of a martingale excursion exceeding that level by \(2\exp(-c_0p_j N_0)\) with an absolute \(c_0>0\). The accumulated drift is at most \(p_j/4\) for all large \(n\) since \(p_jN_0\ge(\log n)^2\). A first exit requires these bounds to fail (or at the boundary one may use \(p_j/5\) and strict drift slack).

Union over at most \(n\) original colors gives probability \(e^{-\Omega((\log n)^2)}\), uniformly in the policy, of any failure anywhere before size \(N_0\). On the good event, all original colors remain and their proportions are within a factor two, so the cost at every such step is at most \(2\log(1/p_*)+O(1)\) by (5). On the bad event use the deterministic \(O(\log n)\) cost bound, because each currently positive count is at least one. Finally the last \(O(n/\log n)\) steps always contribute \(O(n)\). Consequently \(A(k)\le 2n\log(1/p_*)+O(n)\) in the large-population regime, uniformly in \(k\). Dividing by \(n-1\) gives (1) because \(\log(1/p_*)\to\infty\). The two finite-population regimes together cover all subsequences, including arbitrarily alternating growth rates.

## 5. Exact priority and open scope

* P. Diaconis and L. Saloff-Coste, [Logarithmic Sobolev inequalities for finite Markov chains](https://doi.org/10.1214/aoap/1034968224), Ann. Appl. Probab. 6 (1996), §4.3 and Appendix Theorem A.1. Appendix gives the exact input (5), used here without loss. Section 4.3 treats the uniformly chosen transposition chain by heat-kernel bounds, not the leading coefficient in (7).
* T.-Y. Lee and H.-T. Yau, [Logarithmic Sobolev inequality for some models of random walks](https://doi.org/10.1214/aop/1022855885), Ann. Probab. 26 (1998), Theorem 1 and §3. This is the direct methodological predecessor of conditioning and iterating for permutations; the theorem states order, and its proof uses a nonoptimal complete-graph constant. The refined permutation statement (7) directly follows from using the exact 1996 one-site refresh theorem in that framework. We do not count it as an independent result.
* Y. Filmus, R. O'Donnell and X. Wu, [A log-Sobolev inequality for the multislice, with applications](https://arxiv.org/abs/1804.04181), and J. Salez, [A sharp log-Sobolev inequality for the multislice](https://doi.org/10.5802/ahl.99), Ann. H. Lebesgue 4 (2021), Theorems 1.5 and 2.1. Salez proves the correct order for all profiles, with upper factor \(4/\log2\) against \(\log(1/p_*)\); his key recursion exposes an entire color and descends over the number of colors. The new step here is retention of the full one-site conditional profile in (6) and concentration under any two-protected-color adaptive policy, giving both the general leading upper factor two and the exact leading asymptotic in (2).
* A. Bristiel and P. Caputo, [Entropy inequalities for random walks and permutations](https://arxiv.org/abs/2109.06009), Theorems 1.9 and 1.12 and §4.6. Their exact entropy-factorization constants concern block conditional entropy on the energy side, not the standard squared-increment form; the comparison only gives constant factors here. Neither modified log-Sobolev results nor entropy decay mixing results identify this constant.
* D. A. Freedman, [On tail probabilities for martingales](https://doi.org/10.1214/aop/1176996452), Ann. Probab. 3 (1975), Theorem 4.1, supplies the maximal concentration step. Any equivalent usual bounded-differences/predictable-variance form works.

Targeted paper and repository searches did not locate (2); keyword searches for multislice and log-Sobolev constants in the Solved Conjectures and Kiwi default-branch code indexes returned no matches. This is not a general exact formula for arbitrary profiles or fixed numbers of substantial colors, nor a claim about a modified log-Sobolev inequality. The technical work is primarily the adaptive argument; exact permutation asymptotics alone are a refinement of the classical method.
## Reviewed companion from the December campaign

# K1396 independent targeted audit GROUP with K1007. Sparse Boolean standard (not modified) log-Sobolev constants have leading factor one when k/n→0, distinct from balanced multislices. Salez [A sharp log-Sobolev inequality for the multislice](https://ahl.centre-mersenne.org/articles/10.5802/ahl.99/) provides universal multiplicative comparison, not this leading asymptotic. One-site test, conditional exposure of uniform occupied index, entropy chain and reverse norm triangle yield Dirichlet recursion kC≤(k−1)C'+(log(n/k)+3)/n in stated normalization; Taylor control of g² with g²≤n/k bounds marginal entropy via variance. Summation gives sharp leading lower. Recent Bristiel–Caputo pair entropy and modified-LSI are different. Attach to project, not independent entry. See [bernoulli-laplace-standard-log-sobolev-sparse](supporting/bernoulli-laplace-standard-log-sobolev-sparse.md).
