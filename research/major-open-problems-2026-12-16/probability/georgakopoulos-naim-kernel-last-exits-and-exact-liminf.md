# The two-walk Naïm kernel: exact lower limit and a last-exit limit

Let \(P\) be the random walk on an irreducible transient locally finite weighted network, with reversible vertex measure \(w\). Put \(G(x,y)=\sum_{j\ge0}P^j(x,y)\) and \(g(x,y)=G(x,y)/w(y)\). For a basepoint \(o\), write
\[
  \Theta(x,y)=\frac{g(x,y)}{g(o,x)g(o,y)} .
\]
Let \(X,Y\) be independent walks from \(o\), with Martin endpoints \(\xi,\eta\) and harmonic measure \(\mu_o\). Let \(C\) be the law of the **ordered** endpoints under the interlacement intensity (so \(C\) is a measure, generally not a probability), and let \(D=dC/d(\mu_o\otimes\mu_o)\), interpreted as an extended density using increasing restrictions to trajectories hitting finite sets. Then
\[
 \boxed{\quad\liminf_{n,m\to\infty}\Theta(X_n,Y_m)=D(\xi,\eta)
                  \quad\text{almost surely}.\quad}                          \tag{1}
\]
Here the lower limit is over all sufficiently large pairs, not just equal-time pairs. For every fixed pair of increasing finite exhaustions \(A_j,B_j\) containing \(o\), if \(\ell_{A_j}^X,\ell_{B_j}^Y\) are the respective last-visit times, then
\[
   \Theta(X_{\ell_{A_j}^X},Y_{\ell_{B_j}^Y})\longrightarrow D(\xi,\eta)
                       \quad\text{almost surely}.                           \tag{2}
\]
In particular the unmodified double-time limit is \(+\infty\) on the event \(D(\xi,\eta)=+\infty\), which includes equal Martin endpoints and all transient Liouville networks. The unrestricted upper limit at distinct endpoints with finite density is **not** settled here, nor is equality in the equal-clock lower limit in that finite-density case.

**Original scope and exact prior.** [Warwick 2015, Georgakopoulos Question 8](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=5) uses equal times; [*Group-Walk Random Graphs*, Problem 4.1](https://arxiv.org/pdf/1506.02697#page=7) asks the stronger double-time convergence, and Problem 4.2 asks recovery of the conductance measure from the full limit. Their ratio \(F(x,y)/(F(x,o)F(o,y))\) is \(g(o,o)\Theta(x,y)\), where \(F\) is the eventual hitting probability. Its reciprocal tends to zero in the infinite-density case. [Silverstein, *Classification of Stable Symmetric Markov Chains*, Theorems 1.8(iii) and 1.9, printed p. 39](https://doi.org/10.1512/iumj.1975.24.24003) already gives the monotone finite-set formula for the boundary kernel and a **conditional average** over last exits with the other endpoint fixed. [Georgakopoulos, §5 Corollary 5.1](https://arxiv.org/pdf/1506.02697#page=8) credits the endpair measure representation to joint work with Kaimanovich. We use these established objects, not a new Doob–Naïm formula. The conclusion here is the **sampled two-path** almost-sure limit (2) and the exactly identified raw lower limit (1). The finite-set formula is included to expose the comparison rather than claimed as new.

## 1. A finite-set truncation valid at every time

For finite \(K\), let \(Q_K(v,u)=P_v(T_K^+<\infty,X_{T_K^+}=u)\) be the first-return matrix on \(K\). It is \(w\)-reversible by path reversal. Its resolvent is the finite matrix \(G|_{K\times K}\), obtained by counting successive visits to \(K\). Let \(G_K(x,y)\) count expected visits to \(y\) at times at or after the first visit to \(K\); it is the Green sum of bridges which meet \(K\). With the Martin kernel \(M(v,x)=G(v,x)/G(o,x)\), first-entry decomposition and \(G|_K=(I-Q_K)^{-1}\) give
\[
 \Theta_K(x,y):=\frac{w(x)G_K(x,y)}{G(o,x)G(o,y)}
   = \sum_{v\in K} w(v)\left[M(v,x)-\sum_{u\in K}Q_K(v,u)M(u,x)\right]M(v,y).
                                                                            \tag{3}
\]
Indeed the row of first-entry probabilities at \(K\) equals \(G(x,\cdot)|_K (I-Q_K)\); use \(w(x)G(x,u)=w(u)G(u,x)\) and reversibility of \(Q_K\). In particular \(\Theta_K\le\Theta\) and increases with \(K\).

At the Martin endpoints the right-hand side of (3) gives a nonnegative function \(D_K(\xi,\eta)\). It is the density of the pushforward of \(\nu|_{\{\text{hit }K\}}\), where \(\nu\) is interlacement intensity. In the first-entrance description [Teixeira, Theorem 2.1](https://arxiv.org/pdf/0907.0316), the left tail of a trajectory entering at \(v\) has mass \(w(v)P_v(d\omega,T_K^+=\infty)\), and its independent right tail is \(P_v\). By subtracting paths which return to \(K\) and using the Markov property there, the left endpoint density relative to \(\mu_o\), divided by \(w(v)\), is \(M(v,\xi)-\sum_u Q_K(v,u)M(u,\xi)\). The right endpoint density is \(M(v,\eta)\). This proves the claimed formula for \(D_K\). For any finite exhaustion \(K_i\), the nonnegative \(D_{K_i}\) may be taken increasing almost everywhere, and \(D=\sup_i D_{K_i}\) is the extended density by monotone convergence even if \(C\) is not σ-finite.

Martin convergence in each coordinate of the finite sum (3) shows \(\Theta_K(X_n,Y_m)\to D_K(\xi,\eta)\) as \(n,m\to\infty\). Taking the countable supremum of the resulting lower bounds yields \(\liminf_{n,m\to\infty}\Theta(X_n,Y_m)\ge D(\xi,\eta)\).

## 2. The sampled two-path limit from reversal

For finite \(A,B\) containing \(o\), use the σ-field \(\mathcal F_{A,B}\) generated by the two escaping path tails, cut at their respective last visits to \(A\) and \(B\), **without** retaining the absolute times of those cuts. Each tail includes its last-visit vertex. Let \(E_{A,B}\) be the interlacement trajectories with a visit to \(A\) no later in the orientation than some visit to \(B\). Under \(\nu|_{E_{A,B}}\), cut at the first visit to \(A\) and the last visit to \(B\), and direct the two outer tails outwards.

The density of that tail pair relative to the pair of independent \(o\)-walk tails is \(\Theta(x,y)\) at their cut vertices \(x,y\). Indeed the first-entrance formula at \(A\), followed by summing all lengths of the central bridge from \(x\) to \(y\), gives mass
\[
 w(x)G(x,y)\,P_x(d\omega^-,T_A^+=\infty)\,
                     P_y(d\omega^+,T_B^+=\infty).
\]
The two independent \(o\)-walk last-visit decompositions give the same outer factors times \(G(o,x)G(o,y)\). No conditioning is used on a zero-escape vertex; its tail contribution is zero. Restricting the interlacement to visiting \(K\subseteq A\cap B\) simply replaces \(G\) by \(G_K\): the visit to \(K\) must then lie in the central bridge.

When \(A,B\) are enlarged, both tail maps become deterministic further cuts of the smaller tails. For a trajectory in \(E_{A,B}\), the new first visit to the larger left set is no later than its previous first visit, and the new last visit to the larger right set is no earlier than its previous last visit, so the same further-cut maps apply to the interlacement tails already present. Also \(E_{A,B}\) increases. Write \(Z_j=\Theta(X_{\ell_{A_j}^X},Y_{\ell_{B_j}^Y})\) and \(\mathcal F_j=\mathcal F_{A_j,B_j}\). The preceding density formula yields
\[
                        E[Z_j\mid\mathcal F_{j+1}]\le Z_{j+1}.
\]
Each \(Z_j\) is integrable (its integral is \(\nu(E_{A_j,B_j})\le\mathrm{cap}(A_j)\)). Its means need not be uniformly bounded. Nonetheless a nonnegative reverse supermartingale of this orientation converges in \([0,\infty]\): read \(Z_N,\ldots,Z_1\) as a supermartingale and use the buy-below-\(a\), sell-above-\(b\) strategy. Its gain is at least \((b-a)\) times completed upcrossings minus \(a\); expected gain is nonpositive. This bounds reversed upcrossings uniformly in \(N\) for every \(0<a<b\), excluding oscillation on letting \(N\to\infty\).

The limit \(Z\) is at least \(D\) by the lower bound in §1, since both last-visit times diverge. For a measurable endpoint event \(I\) its indicator is in every \(\mathcal F_j\), and
\[
 E[\mathbf1_I Z_j]
   =\nu[E_{A_j,B_j};\text{endpoint pair in } I]
   \ \uparrow\ C(I).
\]
Use Fatou with \(I=\{D\le a\}\), where \(C(I)=\int_I D\,d(\mu_o\otimes\mu_o)\le a\); it gives \(E[\mathbf1_I Z]\le E[\mathbf1_I D]\). Thus \(Z=D\) almost surely on \(\{D<\infty\}\) and also on \(\{D=\infty\}\) by the lower bound. This proves (2). The diverging pair of last-visit times is a legitimate pathwise subsequence of the unrestricted double index, so (2) gives the other inequality in (1).

## 3. Infinite density on the diagonal

At a harmonic Martin endpoint \(\xi\), put \(h(v)=M(v,\xi)>0\). Formula (3) for the boundary density gives
\[
                D_K(\xi,\xi)=\sum_{v\in K}w(v)h(v)^2P_v^h(T_K^+=\infty).
\]
Indeed the trace matrix of the Doob transform is \(Q_K^h(v,u)=h(u)Q_K(v,u)/h(v)\). This is the capacity of \(K\) for the transformed transient network with vertex weights \(w(v)h(v)^2\); transience follows also from \(P^{h,j}(v,v)=P^j(v,v)\). Capacities of finite exhaustions of any transient network tend to infinity. For example, if they were bounded, the Dirichlet principle would give finite-support functions equal to one on the successive finite sets with bounded energy. In the transient zero-boundary energy Hilbert space, point evaluations are continuous by the singleton Dirichlet principle. A weakly convergent subsequence would therefore have limit equal to one at every vertex, impossible: all its edge gradients would vanish, giving zero energy norm and hence zero point evaluations. Thus \(D(\xi,\xi)=\infty\) on the harmonic diagonal. On a Liouville network \(\mu_o\) is supported on one minimal Martin point: bounded harmonic functions are the Poisson integrals of bounded endpoint functions, and the endpoint indicators are the corresponding shift-invariant events. Therefore (1) gives divergence along **all** raw double times in this scope. For a nontrivial harmonic measure it applies, in particular, on every common-atom event.
