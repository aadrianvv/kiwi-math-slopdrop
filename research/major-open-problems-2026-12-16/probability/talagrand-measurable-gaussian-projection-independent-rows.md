# Arbitrary measurable Gaussian projections for independent non-Haar rows

Research proof, 18 December 2026. Not externally refereed. Same Gaussian-projection package as the distinct convex positive-radius theorem.

[Talagrand, Problem 4.9, p. 10](https://michel.talagrand.net/Korea15.pdf#page=10) asks for a Gaussian-measure gain under projections onto a Haar-random codimension \(L\sqrt N\) subspace. [Ouimet, *A partial solution to Problem 4.9 in Talagrand's My favorite problems: Exponential Haar-measure bounds for Gaussian projections*, §4, especially Lemmas 4.4–4.5; §5](https://www.researchgate.net/doi/10.13140/RG.2.2.15725.76003) already proves the arbitrary-measurable Haar result with exponentially small failure and the sharp-order codimension obstruction. The theorem here concerns a different, non-Haar random kernel, including discrete signs, and extends Ouimet's Hermite proof by a normalized second- and fourth-tensor estimate. It is not priority for the original Haar problem. It neither assumes convexity nor proves a positive-radius conclusion.

**Theorem.** Let \(A\subset\mathbb R^N\) be Gaussian measurable with \(\gamma_N(A)\ge3/4\). Let \(Y_1,\dots,Y_k\), \(k\le N\), be independent centered isotropic vectors in \(\mathbb R^N\), not necessarily identically distributed. Suppose, for every real symmetric matrix \(Q\) and every \(i\),
\[
 \operatorname{Var}(Y_i^{\mathsf T}QY_i)\le K\|Q\|_{\rm HS}^2.                 \tag{1}
\]
Put \(W=\bigcap_i Y_i^\perp\), with no full-row-rank assumption. There are constants \(c_K,L_K>0\) such that, for \(k\ge L_K\sqrt N\),
\[
 \mathbb P^*\{\gamma_{W,*}(P_W A)\le 9/10\}\le e^{-c_K k}.                  \tag{2}
\]
Here \(\gamma_W\) is the standard Gaussian on the actual subspace \(W\), \(\gamma_{W,*}\) is inner measure, and \(\mathbb P^*\) is outer probability. Independent centered variance-one coordinates with uniformly bounded fourth moments satisfy (1), since
\[
 \operatorname{Var}(Y_i^{\mathsf T}QY_i)
 =2\|Q\|_{\rm HS}^2+\sum_j(\mathbb E Y_{ij}^4-3)Q_{jj}^2.
\]
Thus the result includes arbitrary independent signs and independent entries with bounded fourth moments, without subgaussian tails. Isotropic row laws with a uniform Poincaré constant also satisfy (1), by applying their inequality to \(Y_i^{\mathsf T}QY_i\) and using \(\mathbb E\|QY_i\|^2=\|Q\|_{\rm HS}^2\). No assertion is made for arbitrary dependent-coordinate subgaussian rows absent (1).

## 1. One row and a symmetric tensor

For a fixed \(m\)-dimensional subspace \(V\), set \(X=P_VY_i\). Then \(X\) is centered isotropic on \(V\); (1) holds there by extending a form by zero on \(V^\perp\). Let \(G=\{m/2\le\|X\|^2\le2m\}\), so \(\mathbb P(G^c)\le 4K/m\), and set \(v=X/\|X\|\) on \(G\), arbitrary unit otherwise. Constants and the lower cutoff on \(m\) below depend only on \(K\).

For a symmetric degree-\(d\) tensor \(T\) on \(V\), write \(a(X)=\|T(X,\cdot)\|^2\). It is a positive quadratic form whose matrix has trace \(\|T\|^2\) and Hilbert–Schmidt norm at most that trace. Thus \(\mathbb E a=\|T\|^2\) and \(\mathbb E a^2\le(1+K)\|T\|^4\). By Cauchy–Schwarz, the contribution to \(\mathbb E a\) off \(G\) is at most \((1+K)^{1/2}\|T\|^2(4K/m)^{1/2}\). In particular,
\[
 c_K\|T\|^2/m\ \le\ \mathbb E[1_G\|T(v,\cdot)\|^2]\ \le\ 2\|T\|^2/m.      \tag{3}
\]
For \(d\ge2\), sum (1) over quadratic slices of \(T\) to get
\[
 \mathbb E\|T(X,X,\cdot)\|^2\le K\|T\|^2+\|R_dT\|^2,
\]
where \(R_d\) contracts two indices against the identity; the sums of squared Hilbert–Schmidt norms and squared traces of the slices are respectively \(\|T\|^2\) and \(\|R_dT\|^2\). The trace bound (Ouimet's Lemma 4.5) is
\[
 \|R_dT\|^2\le[(m+d-2)/(d-1)]\|T\|^2.                                    \tag{4}
\]
Indeed for \(p_T(x)=T(x,\ldots,x)\), contraction corresponds to \(\Delta/[d(d-1)]\) and \(R_d^*\) corresponds to multiplication by \(\|x\|^2\). The product rule and homogeneity give
\[
 d(d-1)R_d R_d^*=2(m+2d-4)I+(d-2)(d-3)R_{d-2}^*R_{d-2}.
\]
The second term is zero for \(d=2,3\). The squared norms are \(m\) and \((m+2)/3\) in the two base cases, and substitution in this recurrence proves (4) by induction. Consequently
\[
 \mathbb E[1_G\|T(v,v,\cdot)\|^2]\le C_K m^{-2}(1+m/d)\|T\|^2.              \tag{5}
\]

Define \(h_T(v)=\|T\|^2-\|P_{v^\perp}^{\otimes d}T\|^2\), with the perpendicular taken within \(V\). Normalize temporarily to \(\|T\|=1\). Conditional on \(X\in G\), let \(J\) be the number of \(v\)-coordinates in the following finite experiment: the \(d\) commuting orthogonal resolutions into \(\mathbb R v\) and \(v^\perp\), acting in the respective tensor slots, give orthogonal product projections; sample a product projection with probability its squared norm applied to \(T\). Put \(J=0\) off \(G\). Then \(\mathbb P(J>0)=\mathbb E[1_G h_T(v)]\). Symmetry and (3) give \(\mathbb E J\ge c_Kd/m\). The second factorial moment is \(d(d-1)\mathbb E[1_G\|T(v,v,\cdot)\|^2]\) (zero for \(d=1\)), so (3) and (5) give \(\mathbb E J^2\le C_K(d/m+d^2/m^2)\). Cauchy–Schwarz gives the first bound below. Pointwise \(1_G h_T(v)\le\min(\|T\|^2,2d\,a(X)/m)\) by the union bound in the same experiment, and the bound on \(\mathbb E a^2\) gives the second. Rescaling,
\[
 \mathbb E[1_G h_T(v)]\ge c_K\min(d/m,1)\|T\|^2,\qquad
 \|1_G h_T(v)\|_2\le C_K\min(d/m,1)\|T\|^2.                               \tag{6}
\]

## 2. One-step measure gain

Let \(B\subset V\) be compact with \(p=\gamma_V(B)\in[1/2,9/10]\), and \(f=1_B\). Decompose \(f=\sum_{d\ge0}f_d\) into Gaussian Hermite chaoses, with each \(f_d\) isometrically represented by a symmetric tensor \(T_d\) (the standard factorial-normalized identification). The conditional expectation onto the coordinates \(P_{v^\perp}\) is represented by \(P_{v^\perp}^{\otimes d}\): after an orthogonal rotation put \(v\) last and use the product Hermite basis, whose positive last-coordinate degrees have zero mean. Hence
\[
 D_v=\|f-\mathbb E(f\mid P_{v^\perp})\|_2^2=\sum_{d\ge1}h_{T_d}(v).
\]
Summation and the triangle inequality in \(L^2\) applied to (6) yield
\[
 \mathbb E[1_GD_v]\ge c_K S,\qquad \|1_GD_v\|_2\le C_K S,\qquad
 S=\sum_{d\ge1}\min(d/m,1)\|f_d\|_2^2.
\]
With the Gaussian Ornstein–Uhlenbeck noise operator \(P_t\) having multipliers \(e^{-dt}\), \(S\ge p-\langle f,P_{1/m}f\rangle\). By Borell's Gaussian noise-stability inequality (the same use as Ouimet's Lemma 4.4), this loss is minimized by a halfspace of measure \(p\). To bound it there, write the two Gaussian first coordinates as \(Z,\rho Z+\sqrt{1-\rho^2}Z'\), with \(\rho=e^{-1/m}\) and independent standard normals. The halfspace threshold \(b=\Phi^{-1}(p)\) stays bounded. Restrict \(Z\) to \([b-\sqrt{1-\rho},b]\) and \(Z'\) above a fixed large absolute constant; this crosses the threshold and has probability at least \(c/\sqrt m\). Thus \(S\ge c/\sqrt m\), and the preceding first and second moments and Paley–Zygmund give constants \(a_K,q_K>0\) with
\[
 \mathbb P\{1_GD_v\ge a_K/\sqrt m\}\ge q_K.                               \tag{7}
\]
To see that this is a geometric gain, let \(q(y)\) be the Gaussian mass of the one-dimensional fiber of \(B\) at \(y\in v^\perp\). The projection indicator is 1 for any nonempty fiber and \(q(y)-q(y)^2\le 1_{P_{v^\perp}B}(y)-q(y)\), also when a nonempty fiber has mass zero. Integration shows
\(\gamma_{v^\perp}(P_{v^\perp}B)-p\ge D_v\).
In particular, (7) is a lower bound on the probability of a gain of \(a_K/\sqrt m\) by taking the new kernel.

## 3. Iteration and measurability

Choose compact \(C\subset A\) with \(\gamma_N(C)\ge2/3\) by Gaussian inner regularity, also for the completed measure. Put \(V_i=\bigcap_{j\le i}Y_j^\perp\), \(C_i=P_{V_i}C\) and \(p_i=\gamma_{V_i}(C_i)\). These masses are nondecreasing, since the Gaussian marginal of \(V_{i-1}\) on the nested subspace \(V_i\) is standard there and \(P_{V_i}C_{i-1}=C_i\).

Use only \(\ell=\min(k,\lfloor N/2\rfloor)\) rows; thus the current dimension is always at least \(N/2\). For \(L_K\) sufficiently large, \(N\ge L_K^2\) follows from \(L_K\sqrt N\le k\le N\), so all the above lower cutoffs on \(m\) hold. Conditional on the preceding rows, apply (7) to the next row, with \(B=C_{i-1}\) while \(p_{i-1}\le9/10\). Before exceeding \(9/10\), mark a success when the gain is at least \(a_K/\sqrt N\); mark an automatic success afterwards. Each success mark has conditional probability at least \(q_K\). The elementary conditional exponential-moment estimate
\(\mathbb E[e^{-(\log 2)I_i}\mid\mathcal F_{i-1}]\le1-q_K/2\)
therefore yields fewer than \(q_K\ell/2\) marks with probability at most \(\exp(-c q_K\ell)\) (the bound also holds with \(\le\)). Since \(\ell\ge k/3\) in the nonvacuous range, \(L_K\) may be chosen so that this many successes exceed \(9/10\). Subsequent rows cannot reduce the mass.

For a compact \(C\) with a countable dense sequence \(a_j\), \(\operatorname{dist}(P_V x,P_V C)=\inf_j\|P_V(x-a_j)\|\), and the projection onto a random matrix kernel is Borel, for instance from the pseudoinverse. Thus \(p_i\) is Borel by evaluating the zero-distance event at an independent ambient Gaussian and integrating. The exceptional event in (2) is contained in this Borel compact-projection exceptional event. This handles completely general Gaussian-measurable \(A\) without requiring its projection to be Borel.

## 4. Comparison

Ouimet established the full original Haar large-measure conclusion and already uses Hermite degrees, trace contraction and Gaussian noise stability. The new ingredient (6) upgrades the direction-average estimate to a matching first/second-moment comparison over *nonrotational* independent kernels, sufficient to run a conditionally uniform iteration. The interior-ball theorem for convex sets under isotropic subgaussian rows is separate: it allows a different dependent-coordinate class and a positive radius; the present theorem applies to arbitrary Gaussian-measurable sets and finite-fourth-moment independent entries, with no radius claim. A targeted search for non-Haar Bernoulli/finite-fourth-moment versions of this exact measurable-set mass-gain question found matrix-deviation and marginal Gaussian approximation results, not this conclusion; this is not a claim of exhaustive priority.
