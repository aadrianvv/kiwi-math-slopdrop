# Finite collisions on transient unimodular graphs without Green-function integrability

Research checkpoint, 17 December 2026. Independent proof audit passed; the priority search remains provisional. The [first-moment counterexample](unimodular-transient-infinite-collisions-canopy.md) shows that the finite-mean hypothesis alone does not suffice.

**Theorem.** Let \((G,o)\) be a unimodular random connected locally finite simple rooted graph that is almost surely transient for simple random walk. If \(E[d(o)^2]<\infty\), then almost surely in \(G\), two independent simple random walks started anywhere have only finitely many exact simultaneous collisions, both in discrete time and in continuous time with unit total jump rate. Here a continuous collision means a visit to the diagonal of the two-particle process, or equivalently an entrance into equality; an interval of equality until the next jump counts once. No annealed moment of the Green function is required.

## 1. Weighted collision control on each transient graph

Fix a connected transient \(G\), write \(P\) for its simple random-walk transition matrix, and \(G_0(x,x)=\sum_{n\ge0}P^n(x,x)<\infty\). Starting both walks from \(x\), reversibility gives
\[
E_{x,x}\sum_{n\ge0}\frac{\mathbf 1\{X_n=Y_n\}}{d(X_n)}
 =\sum_{n\ge0}\sum_v\frac{P^n(x,v)^2}{d(v)}
 =\frac1{d(x)}\sum_{n\ge0}P^{2n}(x,x)<\infty.                  \tag{1}
\]
The term is defined as zero when the two walks are not equal. The underlying reason is \(P^n(x,v)/d(v)=P^n(v,x)/d(x)\).

In continuous time with unit total jump rate per walk, look at the combined jump epochs. Their rate is two, their holding times have mean \(1/2\) independently of the embedded pair trajectory, and the embedded chain has kernel \((P\otimes I+I\otimes P)/2\). The expected integrated weighted collision time is
\[
 \int_0^\infty\sum_v \frac{p_t(x,v)^2}{d(v)}dt
 =\frac1{d(x)}\int_0^\infty p_{2t}(x,x)dt
 =\frac{G_0(x,x)}{2d(x)}.
\]
Use continuous-time reversibility and uniformization \(p_t=e^{-t}\sum t^nP^n/n!\). Multiplying by two gives the expected discrete sum over diagonal visits of the embedded pair chain; thus (1)'s conclusion holds for that embedded chain too.

## 2. A stationary cemetery-completed trace

Let \(Z\) be either the synchronous product chain \(P\otimes P\) or the asynchronous embedded pair chain \((P\otimes I+I\otimes P)/2\). Both are reversible under the product vertex measure \(d(x)d(y)\). Let \(\mathcal D=\{(v,v):v\in V(G)\}\) and write
\[
K_G(v,w)=P_{(v,v)}\{Z_{\tau_{\mathcal D}^+}=(w,w),\
                                 \tau_{\mathcal D}^+<\infty\},
\qquad \tau_{\mathcal D}^+=\inf\{n\ge1:Z_n\in\mathcal D\}.
\]
This is a substochastic kernel on the diagonal, identified with vertices. It satisfies
\[
 d(v)^2 K_G(v,w)=d(w)^2 K_G(w,v).
\]
Indeed reverse each finite first-return path between the two diagonal endpoints, with all intermediate states off the diagonal, using product detailed balance; then sum over paths and lengths. The kernel is measurable and root-equivariant, since its finite-horizon truncations are determined by finite pointed graph balls.

Make it stochastic by adding missing mass as a hold:
\[
\widehat K_G(v,w)=K_G(v,w)+\Big(1-\sum_z K_G(v,z)\Big)\mathbf1_{\{v=w\}}.
\]
The same detailed balance holds. Its environment viewed from the moving vertex is stationary for the \(d^2\)-biased rooted law \(d\mathbb P_2=d(o)^2d\mathbb P/E d(o)^2\). Indeed for every bounded nonnegative rooted test function \(F\), apply the mass-transport principle to \(d(v)^2\widehat K_G(v,w)F(G,w)\), and reverse the kernel using detailed balance:
\[
 E_2\sum_w\widehat K_G(o,w)F(G,w)
 =\frac{E\sum_v d(v)^2\widehat K_G(v,o)F(G,o)}{E d(o)^2}
 =E_2 F(G,o).
\]
The finiteness of \(E d(o)^2\) is precisely what normalizes this stationary law.

Run this completed chain, distinguishing a genuine \(K\)-transition from an added hold, and kill the accompanying actual trace at its first added hold. Before then both traces agree, and the killed trace has exactly the law of successive actual diagonal visits from \((o,o)\). Under \(\mathbb P_2\) the completed environment is stationary. Along its vertices \(V_j\),
\[
\sum_{j\ge0}\frac1{d(V_j)}=\infty\quad\text{almost surely};
\]
this follows from Birkhoff, since \(1/d(V_j)\) is a bounded strictly positive observation and its conditional expectation on the invariant sigma-field is strictly positive almost surely. No ergodicity assumption is needed. Thus if the actual trace survived indefinitely, its weighted collision sum would be infinite. Equation (1) (or its embedded continuous version) makes that probability zero for almost every fixed transient graph, hence also for the biased law. Unbiasing preserves null events because the bias is finite and strictly positive.

The conclusion extends from the sampled common starting root to every common starting vertex almost surely: if a common start \(v\) has positive infinite-collision probability, one can send both walks together along a finite prescribed path from \(o\) to \(v\) with positive probability, using synchronized steps in the discrete case or successive prescribed moves in the embedded asynchronous chain. The Markov property gives positive probability from \(o\), a contradiction. For arbitrary starts apply the Markov property at the first collision. This proves the theorem.

## 3. Exact comparison with the earlier Green-moment hypothesis

The criterion is not a consequence of the Green-moment condition. For an explicit unbounded-degree example, start from \(\mathbb Z^3\). At each lattice vertex independently attach \(S\) new leaves and a simple pendant path of length \(L\), where \(S\) is unbounded with \(E S^2<\infty\), and \(E L<\infty\), \(E L^2=\infty\). Give the resulting graph the unbiased decorated-graph Palm root law
\[
 E[F(G,o)] = \frac{E\sum_{u\in C_0}F(G,u)}{E|C_0|},
\]
where \(C_x\) includes the base vertex and its finite decorations. Unimodularity follows by summing the transport over cells \(C_y\) and shifting the translation-invariant lattice environment by \(-y\). Rayleigh monotonicity using the \(\mathbb Z^3\) subgraph, followed by irreducibility, gives transience. The degree-square sum over \(C_0\) is \(O((7+S)^2+S+L)\), so the theorem applies. At position \(j\) in the pendant path the effective resistance to infinity is at least \(j\), since the first \(j\) edges are in series before reaching the base. The electrical identity \(G_0(u,u)=d(u)R_{\rm eff}(u\leftrightarrow\infty)\) yields a contribution at least \(\sum_{j=1}^L j\) to the cell sum of \(d(u)G_0(u,u)\), whose expectation is infinite. Thus both the bounded-degree shortcut and the annealed Green-moment theorem miss this example.

## 4. Priority and open scope

T. Hutchcroft and Y. Peres, [*Collisions of Random Walks in Reversible Random Graphs*](https://arxiv.org/abs/1505.02484), prove the recurrent opposite direction. J. Astoquillca and C. Martinez-Arevalo, [arXiv:2607.04002](https://arxiv.org/abs/2607.04002), Theorem 2, prove finite collisions under \(E[d(o) G_0(o,o)]<\infty\) and explicitly leave the combination \(E[d(o)]<\infty\) with almost-sure transience open. The new comparison is via the cemetery-completed collision trace, whose reversible mass is \(d^2\); that construction does not control the genuinely infinite-\(E d^2\) regime. Barlow–Peres–Sousi [*Collisions of random walks*](https://www.numdam.org/item/AIHPB_2012__48_4_922_0/) give non-unimodular unbounded-degree transient examples with infinite collisions, so arbitrary rooted graph arguments are insufficient. Initial searches did not locate the second-degree-moment criterion above, but this is a bounded priority screen. The note concerns the constant-speed clocks specified above, not arbitrary graph-dependent jump rates.
