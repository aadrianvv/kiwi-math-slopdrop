# Exact spectral reduction of the Aldous–Fill linear-polymer chain

Let \(M_n\) be the following continuous-time reversible chain on integer partitions of \(n\ge2\). Every size-\(j\) cluster is a linear chain of \(j\) units and has \(j-1\) breakable bonds. Each bond breaks at rate \(\beta>0\), producing the two sizes specified by the cut. Each unordered pair of clusters merges at rate \(2/n\). Let \(S_n\) be the cluster-count chain on \(1,\ldots,n\); its up rate at \(s\) is \(\beta(n-s)\), and its down rate is \(s(s-1)/n\).

**Theorem.** For every finite \(n\ge2\) and every \(\beta>0\), the two continuous-time spectral gaps are exactly equal:
\[
 \boxed{\lambda(M_n)=\lambda(S_n).}
\]
If \(0<\mu<1\) is defined by \(\mu^2=\beta(1-\mu)\), then, uniformly over the same range,
\[
 \left|\lambda(M_n)-(\beta+2\mu)\right|\le\frac{26}{n},
 \qquad \beta+2\mu=\sqrt{\beta^2+4\beta}.
\]
Thus \(\lambda(M_n)\sim\sqrt{\beta_n^2+4\beta_n}\) whenever \(n^2\beta_n\to\infty\), with no upper bound on \(\beta_n\). In the explicitly raised regime \(\beta_n\sim b/n\), the relaxation time is \(\sqrt n/(2\sqrt b)\) asymptotically.

This is the precise linear-polymer chain of [Aldous–Fill's notes, Proposition 1 and its final remarks](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf), attached to [Aldous's open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html) (posted August 2012). Their fixed-\(\beta\) lower bound on relaxation time is asymptotically \(1/\sqrt{\beta^2+4\beta}\), but their upper bound is \(1/\beta\). Their final remarks note that in the regime \(\beta\sim b/n\) these bounds have different orders and ask for the lower-bound order as an upper bound. The theorem is about relaxation in this model, not total-variation mixing or other coagulation–fragmentation models. It strengthens the asymptotic taper argument by an exact finite spectral comparison.

## 1. Equilibrium Dirichlet comparison, not path lumping

Let \(A\ne\varnothing\) be a subset of the edges of a labelled \(n\)-cycle. On this state space run the auxiliary chain that adds each missing edge to \(A\) at rate \(\beta\) and deletes each member of \(A\) at rate \((s-1)/n\), where \(s=|A|\). Its reversible distribution is
\[
 \widehat\pi(A)\ \propto\ \frac{(\beta n)^s}{(s-1)!}.
\]
Cutting the edges in \(A\) gives a partition \(\phi(A)\) of the vertex count \(n\) into component lengths. Conditional on \(\phi(A)=m\), choose a uniformly distinguished cut. The ordered list of component lengths after that cut is uniform over the orderings of the multiset \(m\): for each ordering and each distinguished edge there is exactly one marked cycle with that ordered list. Consequently, for \(s\ge2\), removal of a uniformly selected cut merges a particular pair of sizes \(i\ne j\) with probability \(2m_i m_j/[s(s-1)]\), and a pair of equal sizes \(i\) with probability \(m_i(m_i-1)/[s(s-1)]\). Multiplying by the total deletion rate \(s(s-1)/n\) gives exactly the aggregation rates of \(M_n\) after averaging over the equilibrium fiber. The fragmentation rates agree before averaging, by counting the possible cut positions inside each path. For \(s=1\) there is no merge in either chain.

The number of cut configurations with given multiset \(m\) is \(n(s-1)!/\prod_i m_i!\), by the same distinguished-cut count, so the pushforward of \(\widehat\pi\) is \(\pi(m)\propto(\beta n)^s/\prod_i m_i!\). The averaged jump rates prove detailed balance for \(M_n\) and give
\[
 \operatorname{Var}_{\pi} f=\operatorname{Var}_{\widehat\pi}(f\circ\phi),
 \qquad
 \mathcal E_{M_n}(f,f)=\widehat{\mathcal E}(f\circ\phi,f\circ\phi).
 \tag{1}
\]
Only equilibrium one-step rates are used here. The cut-set process projected along an entire path need not be Markov; a recent split can constrain the cyclic order. Equation (1) does not require a path-lumping assertion.

## 2. Splitting the cut-set spectrum into one-dimensional operators

For level \(s\) let \(V_s\) be real functions on the \(s\)-subsets of \([n]\), with the counting inner product. The up and down operators are
\[
 (U_s f)(B)=\sum_{i\in B}f(B-i),\qquad
 (D_s f)(C)=\sum_{i\notin C}f(C+i);
\]
\(U_s:V_s\to V_{s+1}\) and \(D_s:V_s\to V_{s-1}\). They are adjoint in the appropriate adjacent levels. Directly counting the two ways of adding and deleting shows
\(D_{s+1}U_s-U_{s-1}D_s=(n-2s)I\).
Thus \(U_s\) is injective for \(s<n/2\) by taking inner products. For \(1\le j\le\lfloor n/2\rfloor\) put \(H_j=\ker D_j\); its dimension is \(\binom{n}{j}-\binom{n}{j-1}\). Set \(H_0=V_0\).

For \(h\in H_j\), extend it to level \(s\ge j\) by
\[
 h_s(A)=\sum_{J\subseteq A,\ |J|=j}h(J).
\]
Counting gives \(U_{s-1}h_{s-1}=(s-j)h_s\) and \(D_{s+1}h_{s+1}=(n-s-j)h_s\). Indeed, in the latter identity the terms introducing the new element are sums of \(h(C+i)\) for \((j-1)\)-subsets \(C\subseteq A\) and \(i\notin A\); harmonicity changes these to minus the analogous within-\(A\) sums, counting every \(J\) exactly \(j\) times. The \(j=0\) identity is direct. Adjointness gives
\[
 \|h_{s+1}\|^2=\frac{n-s-j}{s+1-j}\|h_s\|^2.
\]
Hence a nonzero \(h\) extends nontrivially exactly on \(j\le s\le n-j\). The extensions of different \(H_j\) are orthogonal on every level: lower the higher \(j\) extension by the adjoints of the up operators making the lower \(j\) extension, and \(D_jh=0\) intervenes. Their dimensions telescope to \(\binom ns\), so the level decomposition is complete. The conditional equilibrium laws at each level are uniform, so the same orthogonality applies in \(L^2(\widehat\pi)\).

For a fixed \(h\in H_j\), functions \(F(A)=g(s)h_s(A)\) are invariant as a subspace under the generator. Its action on \(g\) is
\[
 (L_jg)(s)=a_j(s)(g(s+1)-g(s))+b_j(s)(g(s-1)-g(s))-V_j(s)g(s),
 \tag{2}
\]
where
\[
 a_j(s)=\beta(n-s-j),\qquad
 b_j(s)=\frac{(s-1)(s-j)}n,\qquad
 V_j(s)=j\left(\beta+\frac{s-1}{n}\right).
 \tag{3}
\]
For \(j\ge1\) the levels are \(j,\ldots,n-j\), with the corresponding endpoint off-diagonal rates zero. For \(j=0\) the nonempty levels are \(1,\ldots,n\); its operator is the birth–death generator \(L_0\) with \(a_0(s)=\beta(n-s)\), \(b_0(s)=s(s-1)/n\) and no killing. These are also the actual cluster-count rates of \(M_n\), by summing its transitions.

A pullback \(f\circ\phi\) is invariant under rotation of the labelled cycle. On each level its projection onto \(H_1\) vanishes: an extended \(H_1\) function is \(\sum_{i\in A}h_i\) with \(\sum_i h_i=0\), whose average over the rotations of any \(A\) is zero. Thus only the radial space \(j=0\) and modes \(j\ge2\) enter the Rayleigh quotient in (1).

For the radial gap, the discrete gradient \(d_s=g(s+1)-g(s)\), \(1\le s\le n-1\), intertwines \(L_0\) on functions modulo constants with the operator in (2) having
\[
 a_\nabla(s)=\beta(n-s-1),\qquad
 b_\nabla(s)=\frac{s(s-1)}n,\qquad
 V_\nabla(s)=\beta+\frac{2s}{n}.
 \tag{4}
\]
This follows by subtracting consecutive generator values, and the gradient is an isomorphism from the quotient by constants. In particular the lowest eigenvalue of \(-L_\nabla\) is the radial gap.

## 3. Exact ordering of the angular and radial spectra

Let \(\lambda=\lambda(S_n)\), the lowest eigenvalue of \(-L_\nabla\), and let \(h(t)>0\) be the corresponding right eigenfunction on \(t=1,\ldots,n-1\). Its existence and positivity follow from irreducibility of the off-diagonals and Perron–Frobenius, or from the symmetric form of an irreducible birth–death operator plus diagonal killing. If \(n=2\) this is a one-point statement.

We need the following one-step ratio:
\[
 h(t+1)\ge \frac{t+1}{t+3}h(t)\ge \frac12 h(t)
 \quad(1\le t<n-1).
 \tag{5}
\]
For this, set \(g(t)=1/[(t+1)(t+2)]\). In the radial-gradient operator (4), direct substitution gives
\[
 W(t):=\frac{-L_\nabla g(t)}{g(t)}
 =\frac2n+\beta\left(1+\frac{2(n-t-1)}{t+3}\right).
 \tag{6}
\]
Indeed the downward adjacent ratio is \((t+2)/t\), and the upward ratio is \((t+1)/(t+3)\); only present steps count at the two endpoints. Thus conjugating \(L_\nabla\) by the diagonal multiplier \(g\) gives a birth–death generator with nonnegative jump rates, minus killing \(W(t)\). The transformed positive ground state is \(h/g\).

Here \(W\) is decreasing. For any finite continuous-time birth–death chain on a line, two ordered starting states can be coupled to remain ordered: run independently until the first meeting (nearest-neighbor jumps cannot cross before meeting, almost surely), then use the same trajectory. For decreasing killing \(W\), this coupling shows that
\[
 k\ \longmapsto\ \mathbb E_k\exp\!\left(-\int_0^T W(Z_r)\,dr\right)
\]
is increasing for every \(T\). Finite-state Feynman–Kac and the simple positive principal eigenfunction give, after multiplication by \(e^{\lambda T}\), convergence to a positive multiple of \(h(k)/g(k)\): one may diagonalize in the reversible measure of the transformed birth–death generator, and the projection of \(1\) onto the positive ground state is strictly positive. Therefore \(h/g\) is increasing, and (5) follows.

Now fix \(j\ge2\) and use the positive test function \(H(s)=h(s-1)\) on its levels \(j,\ldots,n-j\). For \(t=s-1\), its two off-diagonal rates are the radial-gradient rates at \(t\) minus \(j\beta\) upward and \((j-2)(s-1)/n\) downward. The killing equals the radial-gradient killing plus \((j-1)\beta+(j-2)(s-1)/n\). Consequently the exact operator difference is
\[
 (-L_jH)(s)-(-L_\nabla h)(t)
 =\beta\,[j h(t+1)-h(t)]
   +\frac{(j-2)(s-1)}n\,h(t-1)\ \ge0.
 \tag{7}
\]
Indeed the first term is nonnegative by (5), and the second by positivity. At \(s=j=2\), the second coefficient is zero and \(h(0)\) is not used (both downward rates are zero). At \(s=j>2\) the angular downward rate is zero but \(h(t-1)\) exists; (7) just cancels the radial downward rate. The analogous upward cancellation at \(s=n-j\) uses \(t+1=s\le n-2\). These formulas also cover an angular space of only one level.

It follows that \(-L_jH\ge\lambda H\) pointwise. For any real matrix \(L\) with nonnegative off-diagonals and vector \(H>0\), \(-LH\ge cH\) bounds the real parts of the eigenvalues of \(-L\) below by \(c\). To see this, conjugate by the diagonal \(H\), after which the row sums of \(L\) are at most \(-c\), and use a maximum-modulus coordinate in the eigenvector equation. Therefore no \(j\ge2\) angular mode has a smaller eigenvalue than \(\lambda\). As the degree-one space is absent, (1) gives \(\lambda(M_n)\ge\lambda\). The reverse inequality holds because the cluster-count dynamics are exactly \(S_n\): the real radial eigenfunction of \(L_0\) at \(-\lambda\) pulls back to a nonconstant eigenfunction on actual polymer partitions. This proves the exact equality.

## 4. A positive test function gives the uniform additive rate

Write \(D_s=n(\beta+\mu)+s\), \(s=1,\ldots,n-1\), and \(K(s)=D_s^{-2}\). For the radial-gradient operator,
\[
 \frac{-L_\nabla K(s)}{K(s)}
 =\beta+\frac{2s}{n}+\frac{2(a_\nabla(s)-b_\nabla(s))}{D_s}+E_s,\quad
 |E_s|\le 12\frac{a_\nabla(s)+b_\nabla(s)}{D_s^2}.
 \tag{8}
\]
Indeed, for an allowed up step the adjacent ratio is \((1+1/D_s)^{-2}\), differing from \(1-2/D_s\) by at most \(5/D_s^2\) since \(D_s\ge1\). For an allowed down step \(s\ge2\), so \(D_s\ge2\); the ratio \((1-1/D_s)^{-2}\) differs from \(1+2/D_s\) by at most \(12/D_s^2\). These bounds follow by subtracting the linear term over the squared denominator. Terms with zero rate are simply absent.

The quadratic drift factors exactly as
\[
 a_\nabla(s)-b_\nabla(s)
 =(\mu-s/n)D_s+s/n-\beta.
\]
The leading terms in (8) therefore sum to \(\beta+2\mu\). The drift correction has absolute value at most \(2/n\). Also
\[
 \frac{a_\nabla(s)+b_\nabla(s)}{D_s^2}
 \le\frac{\beta n+s^2/n}{D_s^2}
 \le\frac1n\left(\frac{\beta}{(\beta+\mu)^2}+1\right)
 =\frac{2-\mu}{n}\le\frac2n .
\]
This proves the pointwise error bound \(26/n\). The ground eigenvalue lies between the minimum and maximum of \((-L_\nabla K)/K\). For instance, average the two pointwise bounds against the positive left principal eigenvector of \(-L_\nabla\), and divide by its inner product with \(K\). Applying the exact gap equality completes the proof.

All the state-space arguments can regard the marked cycle as \(n\) cyclically ordered gaps; for \(n=2\) these are two distinct gaps between the two vertices. No claim about projection of whole trajectories is needed.
