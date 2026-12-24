# Annealed return probabilities on every transitive dynamical-percolation graph

Research manuscript, 19 December 2026. Independent review requested.

[Hermon–Sousi, *A comparison principle for random walk on dynamical percolation* (Ann. Probab. 2020), Question 1.10](https://api.repository.cam.ac.uk/server/api/core/bitstreams/572faf85-c15f-408c-93c4-7fd5c86d942c/content#page=9) ask whether the on-diagonal annealed return kernel is comparable, with constant changes of time, to that of ordinary simple walk on every infinite connected vertex-transitive graph. The answer is yes. Their finite-graph spectral-profile comparison is prior. Trace comparisons for static invariant random networks, particularly [Lyons 2017, §2](https://arxiv.org/pdf/1705.07451#page=5), are also prior; along with the elementary finite-energy form comparison, the new step here is to control the **compressed** spectral law of the genuinely dynamic joint generator using its environmental gap. The trace of its entire heat kernel cannot replace that compressed law.

## 1. Statement

Let \(G=(V,E)\) be infinite, connected, locally finite and vertex-transitive, with degree \(k\). Open every edge independently with probability \(p\in(0,1]\) at time zero. Each edge resamples from Bernoulli \(p\) at rate \(\mu>0\). The walk attempts a uniformly chosen neighbor at rate one and traverses the edge if open. Let \(Q_t(o,o)\) be its annealed probability of occupying \(o\) at time \(t\), starting from \(o\), and let \(P_t(o,o)\) be the rate-one simple walk return probability on the full graph. Then there is a constant \(C=C(G,p,\mu)\ge1\) such that
\[
        C^{-1}P_{Ct}(o,o)\le Q_t(o,o)\le C P_{t/C}(o,o)
            \qquad(t\ge0).
\tag{1}
\]
If \(G\) admits a closed unimodular transitive automorphism subgroup, the constants can be chosen independently of the graph and degree. More precisely in this case
\[
       P_{pt}(o,o)\le Q_t(o,o)\le 3P_{ct}(o,o)
\tag{2}
\]
for a constant \(c=c(p,\mu)>0\). If \(p=1\) the two walks are the same, so assume \(0<p<1\). This is an annealed diagonal comparison, not a comparison of quenched kernels or of kernels at the same time without rescaling.

## 2. Operators and a local comparison

Write \(\nu\) for the stationary edge law, \(\mathscr K=L^2(\nu)\), \(\mathscr H=\ell^2(V;\mathscr K)\), and let \(\Pi\) be the orthogonal projection to functions constant in the environmental coordinate. The lifted reference operator \(H_0\otimes I\) is the nonnegative rate-one simple walk operator on \(\ell^2(V)\) acting in the first coordinate. Use \(H\) for the nonnegative joint generator, reversible for counting measure times \(\nu\). This is the sum of the independent rate-\(\mu\) heat-bath generator and the bounded open-walk operator, with the respective signs reversed. Let \(\mathcal E_{\rm o}, \mathcal E_{\rm s}, \mathcal E_{\rm b}\) be the open-walk, unrestricted simple-walk, and rate-one-per-edge heat-bath quadratic forms, all on the joint space. Then \(\mathcal E_H=\mathcal E_{\rm o}+\mu\mathcal E_{\rm b}\). All comparisons can first be checked on finitely supported, environmental cylinder functions, a form core for the product heat-bath in counting measure (finite products of centered Bernoulli coordinates are an eigenbasis), and then extended because the walker energy is bounded.

Condition on all bonds except \(e=\{x,y\}\). A spatial gradient along a closed \(e\) is the sum of a flip at \(x\), the spatial gradient with \(e\) open and a reverse flip at \(y\). Denote its values with \(e=1,0\) by \(A,B\), and the two flip differences by \(D_x,D_y\). Then
\[
 p|A|^2+(1-p)|B|^2
  \le \frac3p\{p|A|^2+p(1-p)(|D_x|^2+|D_y|^2)\}.
\]
The walker weight on an undirected edge is \(1/k\) in counting measure, so summation yields \(\mathcal E_{\rm s}\le(3/p)(\mathcal E_{\rm o}+\mathcal E_{\rm b})\), just as for finite random-cluster dynamics. The independent-refresh form controls the environmental variance with gap 1. Splitting the actual form into two halves therefore gives, in form ordering,
\[
   H\ \ge\ a (H_0\otimes I)+b(I-\Pi),\qquad
   a=\frac p6(1\wedge\mu),\quad b=\frac\mu2.
\tag{3}
\]
The compression of the form to \(\operatorname{Ran}\Pi\) is \(pH_0\): bond updates cost zero there and each spatial jump has mean acceptance probability \(p\).

Put \(v_o=\mathbf1_{\{o\}}\otimes\mathbf1\). Then
\[
 Q_t(o,o)=\langle v_o,e^{-tH}v_o\rangle,\qquad
 P_t(o,o)=\langle \mathbf1_{\{o\}},e^{-tH_0}\mathbf1_{\{o\}}\rangle .
\tag{4}
\]
In particular the first equality integrates out the initial stationary environment and sums over every final environment, as in the original question.

## 3. Unimodular case: trace only the relevant spectral mass

Fix a closed unimodular transitive group of graph automorphisms. It acts diagonally and unitarily on \(\mathscr H\) by transporting vertices and bonds. All operators used below are equivariant. For a positive bounded equivariant operator \(A\), define
\[
      \mathcal T(A)=\operatorname{tr}_{\mathscr K}(A_{o,o})
         \in[0,\infty],
\]
where \(A_{o,o}\) is its diagonal block over \(o\). The only trace property we need is \(\mathcal T(B^*B)=\mathcal T(BB^*)\) for bounded equivariant \(B\). Indeed, the two expressions sum \(\|B_{x,o}\|_{\rm HS}^2\) and \(\|B_{o,x}\|_{\rm HS}^2\) over \(x\), by Tonelli in any orthonormal basis of the fiber. Block operators transform by unitary conjugation in the fibers, so the two sums agree by [Benjamini–Lyons–Peres–Schramm, Corollary 3.5 (mass transport)](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/benjamini_lyons_peres_schramm_1.pdf#page=16). This holds for extended nonnegative sums. In the probability traces here, \(\mathcal T(\Pi)=1\) because the fiber projection has rank one, and \(\mathcal T(\Pi e^{-tH}\Pi)=Q_t(o,o)\).

For \(0<\lambda\le b/4\), let \(Q=\mathbf1_{[0,\lambda]}(H)\), and let \(P\) be the base spectral projector \(\mathbf1_{[0,4\lambda/a]}(H_0)\) embedded on \(\operatorname{Ran}\Pi\), zero elsewhere. For \(F\in\operatorname{Ran}Q\), its energy is at most \(\lambda\|F\|^2\). Equation (3) then gives
\[
 \|(I-\Pi)F\|^2\le\tfrac14\|F\|^2,\qquad
 \|(\Pi-P)F\|^2\le\tfrac14\|F\|^2.
\]
The second bound uses the base energy of the constant-environment part, which is at most the lifted base energy, and its spectral cutoff. Hence \(QPQ\ge Q/2\) and
\[
 \mathcal T(\Pi Q\Pi)
       =\mathcal T(Q\Pi Q)
       \le\mathcal T(Q)
       \le2\mathcal T(QPQ)
       =2\mathcal T(PQP)\le2\mathcal T(P).
\tag{5}
\]
This step proves in particular that the full low-energy spectral trace is finite for sufficiently small energy despite the infinite-dimensional fiber; the full heat trace need not be finite.

Let \(N_H(\lambda)=\mathcal T(\Pi\mathbf1_{[0,\lambda]}(H)\Pi)\), a probability spectral distribution function by (4), and \(N_0\) the analogous base spectral distribution at \(o\). Equation (5) gives \(N_H(\lambda)\le2N_0(4\lambda/a)\) until \(b/4\). Using \(Q_t=t\int_0^\infty e^{-t\lambda}N_H(\lambda)\,d\lambda\) for \(t>0\) (Tonelli), and \(N_H\le1\) on the remainder, gives
\[
       Q_t(o,o)\le 2P_{(a/4)t}(o,o)+e^{-(b/4)t}.
\tag{6}
\]
The bound at \(t=0\) is immediate. Since the base walk may make no attempts, \(P_s(o,o)\ge e^{-s}\), and \(P_s(o,o)\) is nonincreasing by its spectral representation. This gives the upper in (2) with \(c=\min(a,b)/4\).

For the reverse inequality, split the compact spectrum of \(H_0\) into finitely many intervals \(I_i\) of upper endpoints \(u_i\), and write \(P_i\) for their projectors embedded in \(\Pi\). If \(\mathcal T(P_i)>0\), the positive normalized functional \(\mathcal T(P_i\cdot P_i)/\mathcal T(P_i)\) on bounded functions of \(H\) induces a probability spectral measure for \(H\) with mean at most \(p u_i\), by the compression statement in §2. To see the mean inequality for this potentially unbounded \(H\), first truncate \(H\) at height \(M\), use the same compression-form upper on \(\operatorname{Ran}P_i\), and pass by monotone convergence. Equivalently, scalar Jensen on each unit vector in \(\operatorname{Ran}P_i\) yields the operator inequality \(P_i e^{-tH}P_i\ge e^{-pt u_i}P_i\). Sum the resulting trace lower bounds; the trace equality is verified by moving each \(P_i\) across \(e^{-tH/2}\) with the stated trace property. Letting the interval mesh go to zero gives \(Q_t(o,o)\ge P_{pt}(o,o)\). This is the dynamic compression counterpart of the Jensen step in Lyons's static-network comparison, [§2, (2.8)](https://arxiv.org/pdf/1705.07451#page=6).

## 4. Nonunimodular case

If the full automorphism group is nonunimodular, the finite-degree transitive graph has positive edge Cheeger constant, hence \(H_0\ge\lambda_0 I\) for some \(\lambda_0>0\). For the nonamenability implication see [Pengfei Tang, *Return probabilities on nonunimodular transitive graphs*, Theorem 2.3 and Lemma 2.5](https://arxiv.org/pdf/2106.03174#page=4), crediting Soardi–Woess and Salvatori. Here is also a short finite-degree argument. Let \(m(x)\) be left Haar mass of the stabilizer of \(x\). The antisymmetric adjacent-edge weight \(W(x,y)=\log(m(x)/m(y))\) is invariant under the group. For an orbit of ordered adjacent pairs, let \(a_1\) be its neighbor count at each initial vertex and \(a_2\) the reverse-orbit count. The stabilizer-index identity gives \(m(x)/m(y)=a_1/a_2\) on that orbit. The two orientations contribute \((a_1-a_2)\log(a_1/a_2)\ge0\) to the divergence at each vertex. Some term is positive: if every adjacent stabilizer ratio were 1, connectedness would make all masses equal, implying unimodularity. All edge weights are bounded because the degree is finite (the ratios are ratios of integers in \([1,k]\)). Summing the strictly positive constant divergence over a finite vertex set cancels interior edges and gives a positive Cheeger constant. The spectral claim follows by the usual Cheeger inequality for the rate-one simple walk.

By (3), \(H\ge a\lambda_0 I\), so \(Q_t(o,o)\le e^{-a\lambda_0 t}\le P_{a\lambda_0 t}(o,o)\). In the other direction, no walker attempts implies \(Q_t(o,o)\ge e^{-t}\), whereas \(P_{Ct}(o,o)\le e^{-C\lambda_0 t}\). Choosing \(C\ge\max\{1,(a\lambda_0)^{-1},\lambda_0^{-1}\}\) gives (1). Together with §3 this proves the full literal question, without imposing unimodularity on the stated graph class.
