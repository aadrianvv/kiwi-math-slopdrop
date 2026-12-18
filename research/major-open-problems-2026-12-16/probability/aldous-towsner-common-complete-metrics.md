# Common complete metrics for the finite Aldous–Towsner approximants and their Feller limit

Research draft, December 18, 2026.

**Theorem.** Let \(P_t^{(n)}\) be finite reversible continuous-time Markov semigroups, with strictly positive stationary laws \(\pi_n\), satisfying \(\sup_n\operatorname{Tr}P_t^{(n)}<\infty\) for each \(t>0\). After subselection there are metrics on the finite state spaces and a common complete separable metric space in which all these finite spaces and the twin-free ultra-Feller limit embed isometrically. The embedded stationary probabilities converge weakly in this common complete metric, hence in Gromov–Prokhorov distance. The topology on the limit has a jointly continuous positive-time transition density and total-variation-continuous positive-time rows, with joint Feller continuity at zero. In the same common space, stationary Markov chain trajectories converge in finite-dimensional distributions at fixed times. No Hausdorff convergence of supports or path-space tightness is claimed, and escaped trace does not invalidate the assertion.

This addresses the last suggestion on [Aldous’s April 2018 slides, p.5](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=5), about giving distances to the finite approximating networks in addition to finding a Polish Feller representation. In contrast to the original displayed integral, this metric stays finite and separates every finite-chain vertex. The Gromov–Prokhorov terminology is as in [Greven–Pfaffelhuber–Winter, 2009, Definition 5.1](https://arxiv.org/pdf/math/0609801). We use the measured compactness/trace-escape and excessive-coordinate topology constructions in the two companion notes; the new point here is to choose their coordinates so as to have convergence in one **common complete metric**, including when normality is lost. The metric uses rate order, a choice of real orthonormal eigenbasis within ties, and fixed enumerations. No canonical independence of these choices is asserted.

## 1. Stable excessive features

Take the subsequence furnished by the standard compactness/trace-escape proof: the rates \(\lambda_{n,j}\) converge (possibly to \(+\infty\)), and all finite vectors of eigenfunctions \(\phi_{n,j}(U)\) converge jointly at a stationary sample \(U\). The proof applies verbatim to a reducible chain with strictly positive reversible law: include the constant function as the first zero-rate eigenfunction and allow other zero-rate modes, without using simplicity or irreducibility. Pad missing coordinates by zero and rate \(+\infty\). On the limiting measured space let \(I=\{j:\lambda_j<\infty\}\), with limiting coordinates \(\phi_j\). The companion proof showed that \(A e_j=\phi_j\) on \(\ell^2(I)\) is a contraction, \(A^\ast A\) a projection commuting with all \(D_t=\operatorname{diag}(e^{-t\lambda_j})\), and \(P_t=A D_t A^\ast\). In particular even with trace escape, \(P_t\phi_j=e^{-t\lambda_j}\phi_j\) for every \(j\in I\): \(A(A^\ast A)=A\), and use the commutation. Their spectral series represents the limiting density, including its diagonal.

Let \(\theta(v)=v/(1+v)\), \(R_nf=\int_0^\infty e^{-u}P_u^{(n)}f\,du\), and \(D_{n,s}(x)=\sum_j e^{-2s\lambda_{n,j}}\phi_{n,j}(x)^2\); analogous untilded limit quantities use the finitely-rated \(\phi_j\). Define the following primary coordinates in \([0,1]\) at each finite or limiting vertex:
\[
  g_{j,\pm}^{(n)}=\theta(e^{-\lambda_{n,j}}R_n\phi_{n,j}^{\pm}),\qquad
  g_{s}^{(n)}=\theta(R_n\sqrt{D_{n,s/2}}),\quad s=1,1/2,\ldots . \tag{1}
\]
The limit uses the analogous formulas, with the \(j\)-coordinate zero if \(\lambda_j=\infty\). Add all rational caps \(g\wedge a\) of primary coordinates, and to each primary or capped coordinate \(g\) add \(h_{g,q}=e^{-q}P_qg\), \(q>0\) rational, for its own chain. These form one fixed countable indexed list \(\mathcal J\). Repeated or identical coordinates are allowed.

The square **root** in (1) is important. The trace assumptions bound the \(L^2\) norms of \(\sqrt{D_{n,s/2}}\), so its large values can be uniformly removed in \(L^1\) even when \(D_{n,s/2}\) itself loses mass. The root potential still controls row norms, by the triangle inequality for the \(\ell^2\) vector \(\Phi_v(x)=(e^{-v\lambda_j}\phi_j(x))\):
\[
 \sqrt{D_s(x)}
 \le \|\Phi_{s/2+u}(x)\|_2
 \le P_u\sqrt{D_{s/2}}(x)\quad(0<u<s/2).
\]
Here \(P_u\Phi_{s/2}=\Phi_{s/2+u}\) coordinatewise; Jensen for the vector norm can first be applied to finite truncations, then extended by monotone convergence. The first inequality is spectral monotonicity. Integrating in \(u\) gives
\[
      \sqrt{D_s}\le (1-e^{-s/2})^{-1}R\sqrt{D_{s/2}}. \tag{2}
\]
This also holds in each finite chain. Every primary and capped \(g\) is \(1\)-excessive (\(e^{-t}P_tg\le g\)), since resolvent potentials are, and \(\theta\) is increasing concave with \(\theta(cv)\le c\theta(v)\), \(c\ge1\). Caps preserve the same inequality by positivity. For finite-rate \(j\), inverting the two coordinates of (1) recovers \(\phi_j\) by multiplying the difference of inverse values by \(e^{\lambda_j}(1+\lambda_j)\). In particular in a finite chain all genuine basis functions are recovered, so distinct vertices, distinguishable by an indicator expanded in the full basis, get different feature vectors. This includes finite chains with repeated eigenvalues.

## 2. Joint feature-law convergence without restoring lost trace

We give the approximation details; throughout, joint convergence means joint with the original eigenfunction feature vector in the topology of coordinatewise convergence. In the finite chains \(\|\phi_{n,j}\|_2\le1\), the boundedness of all traces gives \(\inf_n\lambda_{n,J+1}\to\infty\) (use the time-one bound and order), and the heat-tail bound in the companion proof is uniform. For a fixed bounded continuous function \(f_n\) of finitely many sampled eigenfunction coordinates, its coefficients \(E[f_n\phi_{n,j}]\) converge to the analogous limiting coefficients by weak convergence and uniform integrability of linear eigenfunctions. The same holds with coefficients or bounded continuous cylinder formulas varying with \(n\) but converging uniformly on compact sets. The expansions of \(R_n f_n\) and \(P_q^{(n)}f_n\) have respective multipliers \((1+\lambda_{n,j})^{-1}\) and \(e^{-q\lambda_{n,j}}\). Their tail \(L^2\) norms are at most the largest omitted multiplier times \(\|f_n\|_2\); in the limit the same is true using the contraction \(A\). Finite-rank convergence and then the uniform tail estimates establish joint convergence of the evaluated \(R_n f_n(U)\) and \(P_q^{(n)} f_n(U)\) for any finite collection of such inputs and \(q\)'s.

For \(R_n\phi_{n,j}^\pm\) first cap the input at \(M\); the discarded input has \(L^1\) norm at most \(1/M\) uniformly, and \(R_n\) is an \(L^1\) contraction. The same tail bound holds in the limiting input. If \(\lambda_j=\infty\), the *scaled* \(e^{-\lambda_{n,j}}R_n\phi_{n,j}^\pm(U)\) goes to zero in \(L^1\) irrespective of its unscaled limit. Otherwise the scale converges and the clipped convergence gives (1). For \(R_n\sqrt{D_{n,s/2}}\), first truncate the series at \(J\); the \(L^1\) input error is at most
\[
    \bigl(E[D_{n,s/2}-D_{n,s/2}^{(\le J)}]\bigr)^{1/2}
          =\biggl(\sum_{j>J}e^{-s\lambda_{n,j}}\biggr)^{1/2}
\]
or less if padding occurs, which tends to zero uniformly. In the limit the squared coordinate means may be less than 1, so the same upper bound with limiting rates works. Then cap the finite-series root at \(M\), with \(L^1\) input error at most \(\sup_n G_n(s)/M\). Both errors survive application of \(R_n\) only at their original size. The resulting fixed finite-feature bounded input has the joint convergence just proved. It follows that the primary coordinates in (1), and their caps by continuity, converge jointly.

Finally each such \(g^{(n)}\) is uniformly bounded. Its coefficients \(E[g^{(n)}\phi_{n,j}]\) therefore converge by the established joint convergence of \(g^{(n)}\) and eigenfunctions and the same linear uniform integrability. The \(P_q^{(n)}\) spectral tail estimate then gives joint convergence of every finite collection of the extra \(h_{g,q}^{(n)}\), jointly with the primary features. In particular the probability laws of all coordinates converge weakly in the compact metric product \(K_*=[0,1]^{\mathcal J}\): finite-coordinate convergence suffices on a compact countable product. The reasoning is also joint with the positive-time sample arrays at any finite collection of sample pairs and times. Indeed independent samples of enlarged feature vectors converge jointly, every finite spectral truncation of the array is a continuous expression in those samples’ eigenfunctions and the deterministic rates, and the uniform heat-tail estimate removes the truncation, including on the diagonal.

## 3. One complete ambient state space and its induced limit topology

For a vector \(x\in K_*\) interpret the labels \(g(x),h_{g,q}(x)\) just as coordinate values. Let
\[
 S=\bigcap_{\text{primary }g}\{g<1\}
     \cap
     \bigcap_{g,\ell\ge1}\bigcup_{q\in\mathbb Q_{>0}}
       \{g-h_{g,q}<1/\ell\}, \tag{3}
\]
where the second intersection uses all primary and capped coordinates. This is a fixed \(G_\delta\) subset of \(K_*\). It contains the image of every finite chain state, since its potentials are finite and the finite semigroup is continuous at zero. The limiting feature law \(m\) also gives it full measure: its potentials are finite a.e. and the coordinates are measurable with respect to the heat-distinguished information, on which the limit semigroup is strongly continuous in \(L^2\). Together with the monotone limit \(e^{-q}P_q g\uparrow g\) a.e. for excessive coordinates as \(q\downarrow0\), this proves the claim. To see the measurability assertion directly, the coordinate functions of all finite-rate modes, including rate zero generate the \(L^2\) range sigma-field after identifying twins. This follows from the zero-time Markov projection argument in the Polish realization note and the fact that those \(\phi_j\) span the same range as the surviving orthonormal basis. Formulas (1) and all their extensions use only that sigma-field.

Fix an enumeration \(S=\bigcap_\ell O_\ell\) as open subsets of \(K_*\), and a bounded complete product metric \(d_*\) on \(K_*\). Give \(S\) the complete metric
\[
 d(x,y)=d_*(x,y)+\sum_\ell 2^{-\ell}
      \min\!\left(1,\left|\frac{1}{\operatorname{dist}_{d_*}(x,K_*\setminus O_\ell)}
                      -\frac{1}{\operatorname{dist}_{d_*}(y,K_*\setminus O_\ell)}\right|\right),
 \tag{4}
\]
omitting empty complements. The formula induces the relative topology, and a \(d\)-Cauchy sequence has a \(d_*\)-limit with each reciprocal bounded, so the limit belongs to all \(O_\ell\). Separability follows from the relative metric topology. The finite metric is the pullback of \(d\) by its injective feature map; no limiting transition coefficients are needed to compute those coordinates on a given finite network.

Let \(K=\operatorname{supp}_{K_*}m\) and \(X=K\cap S\). The support of \(m\) as a law on \(S\) is exactly \(X\): relative open neighborhoods lift to open neighborhoods in \(K_*\) and \(m(S)=1\). In particular \(X\) is closed in \(S\) and complete with its inherited metric. On \(Y=K\cap\bigcap_{\text{primary }g}\{g<1\}\), inversion of (1) recovers all finite-rate \(\phi_j\) and the root potentials. The finite partial inequalities from (2) extend from the dense conull set of actual features to \(Y\). They imply that for \(t\ge2s\) the \(L^2\) spectral row tails squared are bounded by \(e^{-2s\lambda_{J+1}}D_s(x)\) with \(D_s\) locally bounded. Thus the jointly continuous heat kernel, row total-variation continuity, positivity and pointwise Markov identities follow on \(Y\) by the spectral construction in the Polish realization note. On \(Y\) the capped coordinates are their displayed caps and the extra coordinates satisfy \(h_{g,q}=e^{-q}P_q g\) *everywhere*, not just at typical points: both sides are continuous there and agree on a dense conull set. The unused infinite-rate features are identically zero by the same support argument.

It follows that (3) cuts out exactly the nonbranching Polish set of the excessive-coordinate construction. The extra coordinates induce no stronger topology there: in the topology of the original coordinates alone, the spectral row continuity already holds by (2), so each added \(h_{g,q}\) is continuous as a function of the original coordinates. This also shows they do not introduce artificial twins: the zero-time weak convergence to \(\delta_x\) from the capped coordinates separates points, as in the companion. The process on \(X\) therefore has all the stated Feller properties.

## 4. Measured and stationary finite-dimensional convergence

All the pushforward finite probabilities \(m_n\) and \(m\) are carried by \(S\), and \(m_n\Rightarrow m\) in \(K_*\) by §2. This implies weak convergence in the relative topology of \(S\), not just weak convergence on the larger coordinate space: every open \(A\subset S\) has the form \(A=U\cap S\) for an open \(U\subset K_*\), whence \(m_n(A)=m_n(U)\) and \(m(A)=m(U)\). Portmanteau on \(U\) proves the desired relative inequality. Because (4) gives that relative topology, these are weakly convergent measures in one common complete metric. The ordinary Prokhorov distance in this metric goes to zero and upper-bounds the Gromov–Prokhorov distance under the proved isometric embeddings. In particular this is genuine measured convergence, not merely finite coordinate convergence in an unspecified completion.

For the stationary Markov chains and any fixed ordered times with positive gaps \(s_i\), evaluate products of bounded continuous tests on \(S\). Their expectation equals the iid stationary sample integral of those tests times the product of consecutive edge densities \(p_{s_i}(U_{i-1},U_i)\). First cap each edge density at \(M\). Joint array and feature convergence in §2 is also valid in the relative \(S\)-product for the feature coordinates by the same open-set argument, so the resulting bounded expectation converges. The cap error for a given edge is bounded, up to the product of test norms, by
\[
    E\!\left[p_{s_i}(U_{i-1},U_i)\,{\bf1}_{p_{s_i}(U_{i-1},U_i)>M}\right]
       \le \operatorname{Tr} P_{2s_i}/M.
\]
Indeed integrate the other factors away from that edge, using the row integrals and symmetry, then apply the squared-row trace identity. This is uniform for the finite chains. Sum over the finitely many edges and let \(M\to\infty\). Tests with repeated times are combined at that time. The marginals are the same weakly convergent \(m_n\), hence are tight jointly at every finite list of times, and the product test identities identify the limit. This proves stationary finite-dimensional convergence in the common metric without implying convergence of the trajectories on path space.
