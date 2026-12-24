# Spectral compactness with escaped trace, correcting the normalized Aldous–Towsner limit

Research draft, December 18, 2026.

Let \(P_t^{(n)}\) be finite irreducible reversible continuous-time Markov semigroups with stationary laws \(\pi_n\). Write \(p_t^{(n)}(x,y)=P_t^{(n)}(x,y)/\pi_n(y)\) for the transition densities and \(G_n(t)=\operatorname{Tr}P_t^{(n)}\). Assume \(\sup_n G_n(t)<\infty\) separately for every \(t>0\). An array is obtained by sampling iid \(\pi_n\)-points \(U_i\) and recording \(p_t^{(n)}(U_i,U_j)\), including \(i=j\).

**Theorem.** There is a subsequence whose sampled arrays converge in distribution, locally uniformly in positive time (on every finite set of index pairs), to those of a reversible measured Markov semigroup with finite heat traces and diagonal Chapman–Kolmogorov. This conclusion does not require uniform integrability of its sampled diagonals. After a further subsequence along which the ordered finite-chain rates converge in \([0,\infty]\), let \(m_\lambda\) be the number with limit \(\lambda<\infty\) and \(r_\lambda\) the multiplicity retained in the measured Markov semigroup. Then \(0\le r_\lambda\le m_\lambda\) and
\[
    \lim_n G_n(t) - G_\infty(t)
       = \sum_{\lambda<\infty}(m_\lambda-r_\lambda)e^{-t\lambda},\qquad t>0.
       \tag{1}
\]
In particular the trace loss is an integer-multiplicity spectral sum, rather than arbitrary loss at different times. If \(G_n(1)=2\), the limit on an array-convergent subsequence is normalized, i.e. \(G_\infty(1)=2\), **if and only if** the time-one sampled diagonals on that subsequence are uniformly integrable. Without this condition there are symmetric, trace-normalized finite chains satisfying all the boundedness hypotheses whose arrays converge to the constant \(1\) array.

This corrects the normality conclusion of [Towsner, EJP 20 (2015), no. 77, Theorem 3.4 p.10, DOI 10.1214/EJP.v20-4188](https://doi.org/10.1214/EJP.v20-4188) ([journal page 10 mirror](https://citeseerx.ist.psu.edu/document?doi=a00ba9aeb7a93296cbeb66bb6bc874cefba850ab&repid=rep1&type=pdf#page=10), [Definitions 2.5–2.6 pp.3–4](https://citeseerx.ist.psu.edu/document?doi=a00ba9aeb7a93296cbeb66bb6bc874cefba850ab&repid=rep1&type=pdf#page=4)). The **published** theorem assumes the finite density arrays already converge in distribution. Its definition still demands \(G_\infty(1)=2\); the example below checks that stronger convergence hypothesis too. The analogous [arXiv version, Theorem 3.4](https://arxiv.org/pdf/1404.3815#page=10) also has the trace-normality obstruction. Towsner's spectral representation and the measured formulation are the starting point; the proof below uses weak compactness and bounded test functions rather than ultraproduct moment transfer. It thus gives the standard-probability proof sought in [Aldous's 2018 slides, p.4](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=4), with the necessary normalization correction. No erratum or equivalent repair was found by targeted DOI, title, and concentration searches.

## 1. Two increasingly rare sticky states: exact counterexample

Take \(n\) bulk states and two further states \(a,b\). The stationary law is uniform since all rates are symmetric. Give each ordered distinct bulk pair rate \(1\), each bulk–sticky pair rate \(\alpha_n/n\) in both directions, and give the sticky pair rate zero. For \(\alpha_n>0\) the chain is irreducible. The nonnegative generator rates (negatives of the generator eigenvalues) are
\[
     0,\quad \alpha_n,\quad
     \alpha_n(1+2/n),\quad n+2\alpha_n/n\ \text{with multiplicity }n-1.
\]
Indeed the two single slow modes are the sticky difference and the bulk-vs-sticky contrast, and bulk mean-zero vectors are the last eigenspace. Choose the unique \(\alpha_n>0\) with \(G_n(1)=2\): the trace is continuous and strictly decreasing from a value larger than 2 when \(\alpha_n=0\) to 1 as \(\alpha_n\to\infty\). It follows from
\[
 e^{-\alpha_n}+e^{-(1+2/n)\alpha_n}+(n-1)e^{-n-2\alpha_n/n}=1
\]
that \(\alpha_n\to\log2\). For example the third term tends to zero uniformly and the two exponentials sandwich \(2e^{-\alpha_n}\) and \(2e^{-(1+2/n)\alpha_n}\), bounding \(\alpha_n\) before taking the limit. In particular \(G_n(t)\le3+(n-1)e^{-nt}\) uniformly for each \(t>0\), and \(G_n(t)\to1+2^{1-t}\); there is no step-shaped \(L^2\) cutoff.

For any bulk \(x,y\) the exact spectral formula is
\[
 p_t^{(n)}(x,y)=1+\frac2n e^{-\alpha_n(1+2/n)t}
 +(n+2)e^{-(n+2\alpha_n/n)t}\bigl({\bf1}_{x=y}-1/n\bigr).
\]
The normalized bulk-vs-sticky eigenvector takes a value with square \(2/n\) on bulk, the sticky difference vanishes there, and the displayed third term is the projection onto the bulk mean-zero subspace in the uniform density convention. Thus all bulk entries converge uniformly to 1 for \(t\ge\epsilon>0\), even when \(x=y\). Any fixed finite set of sampled labels is in the bulk with probability tending to one, so the entire array converges to 1, locally uniformly on all finite collections of entries. No realization of this law can have a diagonal expectation different from 1. This refutes the literal normalized conclusion, and identifies the concentration issue: the \(L^2\) mass of the two slow eigenvectors escapes into a set of stationary mass \(2/(n+2)\). In particular the equality between limiting eigenvalue sum and measured trace at the start of the journal [Lemma 5.6, p.15](https://citeseerx.ist.psu.edu/document?doi=a00ba9aeb7a93296cbeb66bb6bc874cefba850ab&repid=rep1&type=pdf#page=15) cannot hold in general.

## 2. Joint coordinate limits and offdiagonal semigroup

List rates \(0=\lambda_{n,0}\le\lambda_{n,1}\le\cdots\) with real orthonormal eigenfunctions \(\phi_{n,j}\) in \(L^2(\pi_n)\), including \(\phi_{n,0}=1\). Pad missing indices with rate \(+\infty\) and zero functions. Pass to a subsequence with \(\lambda_{n,j}\to\lambda_j\in[0,\infty]\) for every \(j\). The joint laws of \((\phi_{n,j}(U))_{j\ge0}\) are tight on \(\mathbb R^{\mathbb N}\) since all coordinate second moments are at most one: choose a product of compact coordinate intervals with summable tail-probability bounds. Take a weak limit \(\nu\) and write \(\phi_j\) for its coordinate functions on \(\mathbb R^{\mathbb N}\). Retain only \(I=\{j:\lambda_j<\infty\}\) as spectral indices. The finite linear-combination \(L^2\) inequality by lower semicontinuity under weak convergence shows that the map \(A e_j=\phi_j\) extends to a contraction \(\ell^2(I)\to L^2(\nu)\), not necessarily an isometry. Linear means converge by the uniform \(L^2\) bound, so the retained \(j>0\) have mean zero, and \(\phi_0=1\).

The heat tails are uniformly small. If \(B_t=\sup_n G_n(t)\), for \(j>J\) monotonicity gives \(e^{-t\lambda_{n,j}/2}\le B_{t/2}/(J+1)\), and hence
\[
       \sup_n\sum_{j>J}e^{-t\lambda_{n,j}}\le B_{t/2}^2/(J+1).
       \tag{2}
\]
By finite-sum limits and monotone convergence the same tail bound holds for the limiting rates. The series
\[
       p_t(x,y)=\sum_{j\in I}e^{-t\lambda_j}\phi_j(x)\phi_j(y)
       \tag{3}
\]
has almost surely absolutely and locally uniformly convergent sample rows at iid pairs and at diagonal pairs: for \(t\ge\epsilon\) use the summed absolute bound with \(e^{-\epsilon\lambda_j}\) and \(E|\phi_j(x)\phi_j(y)|\le1\) by Cauchy–Schwarz, also on the diagonal. One can define it pointwise on a single conull set in each variable where the row-square series at all positive rational times converge, again by Cauchy–Schwarz. The uniform expected bound (2) for tails, combined with weak convergence of finite coordinate arrays, proves convergence in law to (3) for finite collections of sampled pairs, as functions on every compact positive-time interval. For a finite term with \(\lambda_j=\infty\), its coefficient goes uniformly to zero on each such interval and the coordinate product is tight. This proves the claimed local-uniform array convergence (equivalently use countably many intervals and the product topology).

The limit kernel is nonnegative a.e. by this convergence, symmetric, and stochastic by the coordinate means and absolute integrability. Its operator is \(P_t=A D_t A^\ast\) with \(D_t=\operatorname{diag}(e^{-t\lambda_j})_{j\in I}\). To prove the semigroup relation without assuming that norms of eigenfunctions survive, use bounded continuous cylinder tests \(f,g\) on \(\mathbb R^{\mathbb N}\) and apply them to the finite feature vectors to obtain \(f_n,g_n\). For every fixed \(j\in I\), the coefficients \(a_{n,j}=\langle f_n,\phi_{n,j}\rangle\) converge to \(\langle f,\phi_j\rangle\) by uniform integrability of **linear** eigenfunctions times bounded tests. Indeed all these products have uniformly bounded second moments and the finite coordinates converge weakly. The same is true for \(g\). In the finite identity
\[
  (P_s^{(n)} f_n)(U)
     =\sum_j e^{-s\lambda_{n,j}}a_{n,j}\phi_{n,j}(U),
\]
the \(L^2\) tail norm is at most \(e^{-s\lambda_{n,J+1}}\|f\|_\infty\) by finite orthonormality. This goes to zero uniformly by the trace bound. In the limiting expansion \(A D_s A^\ast f\) the corresponding estimate uses only that \(A\) is a contraction. Contributions with \(\lambda_j=\infty\) vanish as before. Hence for fixed \(s,t>0\), both \(P_s^{(n)} f_n(U)\) and \(P_t^{(n)}g_n(U)\) converge jointly in law to their limiting spectral expansions. Include \(f_n(U)\) and \(P_{s+t}^{(n)}g_n(U)\) in the same joint convergence. Markov contraction bounds all these evaluated functions by their sup norms, so the finite semigroup identity passes to expectations:
\[
       \langle P_s f,P_t g\rangle_\nu
           =\langle f,P_{s+t}g\rangle_\nu.
\]
Bounded continuous cylinder tests are \(L^2(\nu)\)-dense, and \(A D_t A^\ast\) are bounded self-adjoint contractions. The identity gives \(P_sP_t=P_{s+t}\) for all \(s,t>0\). In particular this argument does not transfer potentially concentrated quadratic eigenfunction moments directly.

## 3. Orthogonal surviving subspaces, diagonal and normality

Let \(B=A^\ast A\), so \(0\le B\le I\). Using \(P_{2t}=P_t^2\) in the spectral expansion yields
\[
    A D_t(I-B)D_t A^\ast=0,\qquad
    (I-B)^{1/2}D_t A^\ast=0. \tag{4}
\]
On the finite-rate index space \(D_t\to I\) strongly as \(t\downarrow0\). Thus \((I-B)^{1/2}A^\ast=0\) and \(B^2=B\). The range of \(A^\ast\) is the range of this projection (one inclusion follows from (4) at zero, the other from \(B=A^\ast A\)). Also (4) states that this range is invariant under \(D_t\); by self-adjointness \(B\) commutes with \(D_t\). Consequently \(B\) is an orthogonal projection within each common-rate block, of some integer rank \(r_\lambda\), and \(A\) on its range is an isometry. All blocks are finite by the positive-time trace bounds.

Choose an orthonormal basis of the range of each block projection and apply \(A\), obtaining real orthonormal functions \(\psi_{\lambda,h}\), \(1\le h\le r_\lambda\). In each block the original \(\phi_j=A e_j\) are finite linear combinations of these functions, with coefficients from the orthonormal basis, since \(A\) annihilates \(\ker B\). All the identities can be imposed on a single conull set, as the blocks are countable. It follows that (3) equals
\[
        \sum_\lambda e^{-t\lambda}
            \sum_{h=1}^{r_\lambda}\psi_{\lambda,h}(x)\psi_{\lambda,h}(y)
            \tag{5}
\]
also on the measured diagonal, not just for independent \(x,y\). This yields diagonal Chapman–Kolmogorov by taking the \(L^2(\nu)\) row product, and \(L^2\) time continuity by summability on compact positive-time intervals. Thus every condition in Towsner's Definition 2.6 except the prescribed trace value has been recovered. The separate Polish Feller realization applies to (5), since its hypotheses do not use normality.

Formula (2) also gives \(\lim_n G_n(t)=\sum_\lambda m_\lambda e^{-t\lambda}\) on this subsequence, while (5) gives \(G_\infty(t)=\sum_\lambda r_\lambda e^{-t\lambda}\). This proves (1). Finally when \(G_n(1)=2\), the nonnegative diagonals converge in law along the convergent sequence. Equality of the limiting mean with 2 is equivalent to uniform integrability along that sequence: pass to expectations of the bounded truncations \(z\wedge M\) and use \(z{\bf1}_{z>2M}\le2(z-M)_+\). Thus the normalization goes through precisely when its single necessary diagonal moment does not escape; adding full \(L^2\) convergence of all eigenvectors is unnecessary. If the original sequence has already-convergent arrays, the argument on a refined subsequence realizes that same array law, and the same criterion for its normalization applies to the original convergent sequence.
