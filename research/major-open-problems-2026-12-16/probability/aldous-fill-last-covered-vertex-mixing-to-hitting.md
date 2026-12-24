# A finite-time bound on the last covered vertex in transitive graphs

Consider an irreducible finite symmetric stochastic matrix \(P\) on \(V\), \(n=|V|\ge2\), invariant under a transitive group of permutations of \(V\). Run the chain with semigroup \(P_t=e^{t(P-I)}\), and write \(W\) for the last newly visited vertex. Use the convention \(T_y=\inf\{t\ge0:X_t=y\}\), \(\pi=\operatorname{Unif}(V)\), and the parameters
\[
 t_{\rm mix}=\inf\{t:\max_x d_{\rm TV}(P_t(x,\cdot),\pi)\le 1/4\},\quad
 t_{\rm rel}=1/\lambda_2(I-P),\quad
 \tau_0=\mathbb E_\pi T_y.
\]
The last parameter is independent of the choice of \(y\). Then, for every starting state \(x\) and \(y\in V\),
\[
 \mathbb P_x(W=y)\le\frac2n,\qquad
 d_{\rm TV}(\mathcal L_x(W),\pi)
 \le \min\left\{\frac12,\,4\mathbb P_\pi(T_y\le 2t_{\rm mix}),\,
       \frac{4e(2t_{\rm mix}+t_{\rm rel})}{\tau_0}\right\}.             \tag{1}
\]
In particular the total variation distance is \(O(t_{\rm mix}/\tau_0)\), with an absolute constant and no degree restriction. The result proves [Aldous–Fill, Open Problem 7.10](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch7.S1.html#Ch7.Thm10) in the regime \(t_{\rm mix}=o(\tau_0)\). For example it gives \(O(1/\log L)\) on the two-dimensional square torus of side \(L\). It does not resolve the unrestricted simple-graph question. The \(1/2\) bound cannot be improved as a universal upper constant for transitive weighted chains, even asymptotically.

**Source and scope.** The January 1994 chapter of *Reversible Markov Chains and Random Walks on Graphs*, §7.1.5, asks for total variation convergence of the last vertex on sequences of vertex-transitive graphs, with a deterministic initial vertex understood (a uniform initial vertex would give an exactly uniform last vertex). [Lovász–Winkler (1993)](https://doi.org/10.1002/jgt.3190170505) characterize the finite unweighted graphs with the exactly uniform distribution off the starting vertex; they are the complete graphs and cycles. [Berestycki–Hermon–Teyssier, §4.2, Theorem 4.8](https://arxiv.org/pdf/2202.02255#page=39) prove a much fuller uniform late-set law under their diameter condition \(D^2=o(n/\log n)\) and fixed degree (stated there under a stationary start, giving the one-point case trivially). The result here concerns only the single last vertex but starts at a fixed point, gives a quantitative bound, and applies also beyond that diameter regime. The two-dimensional example has \(D^2\asymp n\). A targeted search did not locate the excursion/initial-range estimate (1) or this broader fixed-start implication in the prior literature.

## 1. Reversal of successful excursions and the sharp pointwise upper envelope

Use the discrete chain with transition \(P\) in this part; continuization leaves the visiting order and all mean hitting times unchanged. Put \(H_{uv}=\mathbb E_u T_v\), with \(H_{vv}=0\). Define
\[
 a_{yz}=\mathbb P_y(C<R_y,\ X_C=z),\qquad q_y=\sum_z a_{yz},
\]
where \(R_y\) is the first strictly positive return step to \(y\) and \(C\) is the first discrete cover step. Each successful path starts at \(y\), ends at \(z\), visits all vertices, and visits neither endpoint at an interior step. Reversing such a path preserves its probability by symmetry of \(P\), so \(a_{yz}=a_{zy}\).

Write \(G^y(u,x)=\mathbb E_u\sum_{j<T_y}\mathbf1_{\{X_j=x\}}\) for the killed discrete Green kernel (here the hitting index is integer). For \(x\ne y\), reverse every path from \(x\) to its last vertex \(y\). The reversed paths are exactly those prefixes from \(y\) ending at \(x\) at some step \(j\in[C,R_y)\). Summing over lengths and using the strong Markov property at \(C\) yields
\[
 p_{xy}:=\mathbb P_x(W=y)=\sum_z a_{yz}G^y(z,x).                         \tag{2}
\]
This is also true for \(x=y\), with both sides zero. The reversed occupation may count more than one visit to \(x\) on a successful excursion, as is required when summing the original paths of different lengths.

By transitivity the zero-mean fundamental matrix \(Z=(I-P)^+\) has constant diagonal and has zero row sums. Solving \((I-P)H_{\cdot v}=1-n\mathbf1_{\{\cdot=v\}}\), with \(H_{vv}=0\), gives \(H_{uv}=n(Z_{vv}-Z_{uv})\); thus \(H\) is symmetric. The same Poisson equation killed at \(y\) gives
\[
 G^y(z,x)=\frac{H_{zy}+H_{yx}-H_{zx}}n\qquad (x\ne y),
\]
as the right side vanishes at \(z=y\) and has \((I-P)\)-image \(\mathbf1_{\{z=x\}}\) off \(y\). The hitting-time triangle inequality and symmetry give \(G^y(z,x)\le2H_{zy}/n\). Under a uniform start, the law of \(W\) is uniform by transitivity, so \(\sum_x p_{xy}=1\). Summing (2), and using \(\sum_x G^y(z,x)=H_{zy}\), shows \(\sum_z a_{yz}H_{zy}=1\). This proves the \(2/n\) bound. It also gives distance at most \(1/2\), since \(\min(p_{xy},1/n)\ge p_{xy}/2\) for every \(y\).

## 2. Remove the initial range at a stationary regeneration time

Set \(t=t_{\rm mix}\) and \(s=2t\). Let \(f_x(z)=P_t(x,z)/\pi(z)\). Reversibility implies
\[
 \frac{P_s(x,y)}{\pi(y)}
   =\sum_z\pi(z) f_x(z)f_y(z)
   \ge 1-\sum_z\pi(z)(1-f_x(z))_+
          -\sum_z\pi(z)(1-f_y(z))_+
   \ge \tfrac12.
\]
The first inequality follows by clipping both nonnegative densities at 1 and applying \(ab\ge a+b-1\) on \([0,1]^2\). At step \(j\) of the \(s\)-spaced skeleton, use an independent uniform random variable to accept its endpoint \(v\), conditional on block start \(u\), with probability \(\pi(v)/(2P_s(u,v))\). The conditional success probability is \(1/2\), and the success endpoint has law \(\pi\) conditional on the history at the block start and success. Hence \(T=sN\), the first accepted endpoint, has \(N\) geometric of mean 2 and \(X_T\sim\pi\). It is a stopping time for the chain and independent auxiliary uniforms.

Let \(R_u=\{X_v:0\le v\le u\}\). The event \(N\ge j\) is known at the start of block \(j\), and by transitivity the expected size of the entire range during a block is the same for every starting vertex. Thus
\[
 \mathbb E_x|R_T|\le\sum_{j\ge1}\mathbb P(N\ge j)\ \mathbb E_x|R_s|
 =2\mathbb E_x|R_s|.
\]
The suffix beginning at \(T\) has uniform last vertex \(W'\), since its initial point has law \(\pi\). The first and suffix last vertices \(W,W'\) agree unless \(W'\in R_T\): if \(W'\) was not visited by \(T\), its suffix discovery comes after that of every other still unvisited vertex. Conditional on the past and \(X_T\), the chance that \(W'\) lies in \(R_T\) is at most \(2|R_T|/n\) by §1 and the strong Markov property. Finally,
\[
 n^{-1}\mathbb E_x|R_s|
 =n^{-1}\mathbb E_\pi|R_s|=\mathbb P_\pi(T_y\le s).
\]
The first equality is transitivity in the initial state, and the second averages the hitting indicators and uses transitivity in \(y\). This proves the middle bound in (1).

## 3. Hitting-scale simplification and examples

For \(\theta>0\), the occupation identity obtained by conditioning at \(T_y\) is
\[
 \mathbb E_\pi e^{-\theta T_y}
  =\frac{1}{n\theta\int_0^\infty e^{-\theta u}P_u(y,y)\,du}
  =\frac{1}{1+\theta\sum_{j=2}^n(\theta+\lambda_j)^{-1}},
\]
where \(\lambda_j\) are the positive eigenvalues of \(I-P\), counted with multiplicities. The second equality uses transitivity to replace the diagonal by the mean trace. The hitting formula in §1 gives \(\tau_0=\operatorname{tr}Z=\sum_{j=2}^n\lambda_j^{-1}\), so
\[
 \mathbb P_\pi(T_y\le s)
 \le e\,\mathbb E_\pi e^{-T_y/s}
 \le e\,\frac{s+t_{\rm rel}}{\tau_0}.
\]
A real mean-zero eigenfunction with eigenvalue \(\lambda_2\), normalized to sup norm 1, tested at a point of maximal absolute value, gives \(e^{-t_{\rm mix}/t_{\rm rel}}\le1/2\). Consequently \(t_{\rm rel}\le t_{\rm mix}/\log2\). For the square \(L\times L\) torus, the Fourier eigenvalues of \(I-P\) are comparable to \((\widetilde k^2+\widetilde l^2)/L^2\), with \(\widetilde k,\widetilde l\) the circular distances to zero. Their reciprocal sum is of order \(L^2\log L\); the diagonal heat-kernel square-sum bound gives \(t_{\rm mix}=O(L^2)\).

For the weighted sharpness example take \(V=\{1,\dots,m\}\times\{0,1\}\). Refresh the first coordinate to a uniform value at rate 1 and independently flip the second at rate \(m^{-3}\). This reversible transitive chain has a symmetric stochastic-matrix continuization after a common rate scaling. The mean time to cover a layer in the absence of flips is \(O(m\log m)\), uniformly in the entrance coordinate, by the ordinary coupon collector. The probability that a flip interrupts such a cover is at most \(m^{-3}O(m\log m)\). Thus with probability \(1-o(1)\) the initial layer is covered before the first flip, and the other layer before the second flip, placing the last vertex in the other layer. Since the uniform measure of that layer is \(1/2\), the distance from uniform tends to \(1/2\) by (1). The slow edges have deliberately different weights; this example is not a simple unweighted graph construction.
