# A direct heat-density array limit theorem, and loss of trace normalization

17 December 2026. Research draft, independently proof-checked against the published theorem.

Let \(P_{n,t}\) be finite continuous-time reversible Markov semigroups with invariant probability \(\pi_n\) of full support. Write \(p_{n,t}(x,y)=P_{n,t}(x,y)/\pi_n(y)\) and \(G_n(t)=\operatorname{Tr}(P_{n,t})\). With iid samples \(X_{n,i}\sim\pi_n\), consider the density arrays \(p_{n,t}(X_{n,i},X_{n,j})\), with diagonal entries included. Convergence below means joint convergence for any finitely many positive times and index pairs.

**Theorem.** Assume \(\sup_n G_n(t)<\infty\) for each \(t>0\). There is a subsequence with a density-array limit, and every such limit is represented by a stationary reversible positive-time Markov kernel \(p_t\) on a Polish probability space, jointly continuous in the two points and \(t>0\). Its row masses and semigroup equations hold at every point, including on the diagonal, its row functions lie in \(L^2\), and its trace is finite at every positive time. If \(G_n(1)=2\), its trace at time one is at most \(2\), and equals \(2\) exactly when the sampled diagonal variables \(p_{n,1}(X_{n,1},X_{n,1})\) are uniformly integrable along the convergent subsequence. Trace \(2\) need not survive. More precisely, after taking a further subsequence for the finite-chain spectra, the positive eigenvalues of each limiting time-\(t\) operator form a submultiset of the coordinatewise limits of the time-\(t\) eigenvalues; the trace loss consists of entire eigendirections.

This is a direct probability/spectral proof of the useful bounded-trace limit phenomenon from [Towsner (2015), *Limits of sequences of Markov chains*, Theorem 3.4](https://doi.org/10.1214/EJP.v20-4188), with the necessary correction to that theorem's normalization as printed. The separate zero-time Feller refinement is not asserted by this theorem. Aldous explicitly asked for a standard proof in [the 2018 slides, p. 4](https://www.stat.berkeley.edu/~aldous/Research/OP/talk_towsner_2018.pdf#page=4). Targeted searches found no published erratum or matching correction; that is not an exhaustive priority claim.

## 1. The trace-normalization counterexample

For \(n\ge3\), take \(n\) states, uniform invariant measure, one special state \(0\), and symmetric off-diagonal jump rates
\[
 q_n(0,j)=q_n(j,0)=\beta_n/n \quad(1\le j<n),\qquad
 q_n(i,j)=\frac{n-\beta_n/n}{n-1}\quad(1\le i\ne j<n),
\]
where \(\beta_n=-\log(1-(n-2)e^{-n})>0\). The diagonal rate makes each row sum zero. The decay rates are \(0,\beta_n,n\), with multiplicities \(1,1,n-2\), respectively: the special-versus-bulk contrast has rate \(\beta_n\), and the bulk mean-zero subspace has rate \(n\). Hence
\[
 G_n(t)=1+e^{-\beta_nt}+(n-2)e^{-nt},\qquad G_n(1)=2.
\]
In particular these are irreducible, normalized chains in Definition 2.5 of the published paper, with \(G_n(t)\) bounded for each \(t>0\).

For bulk \(i,j\), the normalized density is
\[
 p_{n,t}(i,j)=1+\frac{e^{-\beta_nt}}{n-1}
      +n e^{-nt}\Big({\boldsymbol1}_{i=j}-\frac1{n-1}\Big).
\]
For any fixed finite number of samples all are bulk with probability tending to one. Uniformly over bulk pairs (including identical pairs), the displayed density tends to \(1\) at every fixed \(t>0\). Thus the entire limiting sampled array is the constant array \(1\). Any representative of its law must have \(p_1(X,X)=1\) almost surely for a stationary sample \(X\), so its diagonal expectation is \(1\), not \(2\). It cannot meet Normality in Towsner's Definition 2.6. The limit does have the legitimate unnormalized representative on the one-point space.

The relevant proof issue is visible also in the published version, p. 13 (after Lemma 5.3), and in [arXiv:1404.3815v3, p. 13](https://arxiv.org/pdf/1404.3815v3#page=13): normalized finite eigenvectors need not retain their \(L^2\) norms under the indicated sampling/pointwise limit. In this example the contrast eigenvector is \(\sqrt{n-1}\) at \(0\) and \(-1/\sqrt{n-1}\) in the bulk. It has norm \(1\) but converges in distribution to \(0\) under a uniform sample. Passing its second moment requires uniform integrability that the bounded trace hypothesis does not entail. The following proof does not pass unbounded eigenvector moments without justification.

## 2. Feature-law convergence and semigroup preservation

Write the eigenvalues of \(P_{n,1}\) in decreasing order as \(\theta_{n,i}\in(0,1]\) with \(\theta_{n,0}=1\), and choose real orthonormal eigenfunctions \(f_{n,i}\), \(f_{n,0}=1\). Pad finite lists by zero eigenvalues and zero functions. The law \(\nu_n\) of \(x=(f_{n,i}(X))_i\), \(X\sim\pi_n\), is tight on the countable product of real lines: each second moment is at most \(1\), so one can apply the union bound for a product of large compact intervals. Pass to a subsequence on which \(\nu_n\) converges weakly to \(\nu\) and each \(\theta_{n,i}\) tends to \(\theta_i\in[0,1]\). We have \(x_0=1\) and \(\int x_i\,d\nu(x)=0\) for \(i>0\), using uniform integrability of the first moments. For all finitely supported \((b_i)\), Fatou under weak convergence gives
\[
 \int\Big|\sum_i b_i x_i\Big|^2d\nu(x)\le\sum_i|b_i|^2.
\]
Thus the coordinate synthesis \(A:\ell^2\to L^2(\nu)\), \(Ab(x)=\sum b_ix_i\), is a contraction. We do not assume it is an isometry.

For \(u>0\), write \(B_u=\sup_n G_n(u)<\infty\). Ordering of the eigenvalues gives the uniform tail
\[
 \sum_{i>K}\theta_{n,i}^{\,t}
 \le B_{t/2}\,\theta_{n,K+1}^{\,t/2}
 \le \frac{B_{t/2}^{\,2}}{K+2}.                         \tag{1}
\]
The same bound holds for the limiting eigenvalues. Finite sums in the kernel expansion converge in distribution jointly for iid samples (including a repeated sample on the diagonal) and the sampled feature coordinates, since they are continuous functions of finitely many coordinates and eigenvalues. For every entry, the expected absolute discarded tail is bounded by (1), by Cauchy–Schwarz on coordinate second moments, both before and after the limit. It follows that all finite sets of array entries converge to the law of
\[
 p_t(x,y)=\sum_i\theta_i^t x_i y_i
\]
on independent \(\nu\) samples; the convergence also holds jointly with the sampled feature vectors in the product topology. Discard coordinates with \(\theta_i=0\) and use the resulting marginal feature laws (keeping the same notation). Conditional on a given convergent array subsequence, any further subsequence chosen in this construction still represents its given limit.

Let \(\mathcal H\) be the space on these retained coordinates with all norms \((\sum_i\theta_i^{2s}x_i^2)^{1/2}\) finite for \(s=1/m\), \(m\ge1\), equipped with the countable norm topology. It is Polish as the projective limit of weighted Hilbert spaces; \(\nu\) gives it full mass by the trace bound and the coordinate second-moment bounds. Take \(S\) to be its closed support for \(\nu\). For \(t>0\), the series for \(p_t\) is finite and jointly continuous on \(S^2\) and in \(t>0\) by Cauchy–Schwarz in a stronger weighted norm locally away from \(t=0\). If \(v_t(x)=(\theta_i^t x_i)_i\), its row is \(Av_t(x)\) in \(L^2(\nu)\). Symmetry is immediate; nonnegativity holds for \(\nu^2\)-almost every pair by the array limit, hence everywhere by continuity and full support. The first moments give row mass \(1\) everywhere. These are thus probability kernels, with \(\nu\) invariant.

For the semigroup identity, take independent \(\pi_n\) samples \(X,Y,Z\), and fix \(s,t>0\). The nonnegative products \(F_n=p_{n,s}(X,Z)p_{n,t}(Z,Y)\) are uniformly integrable. Indeed their conditional mean given \(Z\) is \(1\) by stochasticity and symmetry. The two squared row norms of \(Z\) for times \(s,t\) have mean \(G_n(2s),G_n(2t)\), each uniformly bounded. On the event either squared norm exceeds \(M\), the expectation of \(F_n\) is therefore at most \((B_{2s}+B_{2t})/M\). On the other event its conditional second moment is at most \(M^2\), by independence of \(X,Y\) given \(Z\). It follows that
\[
 \mathbb E[F_n\boldsymbol1_{F_n>R}]
 \le (B_{2s}+B_{2t})/M+M^2/R ,
\]
which tends uniformly to zero by choosing \(M\) and then \(R\). The single kernel \(p_{n,s+t}(X,Y)\) is uniformly integrable by its joint \(L^2\) bound. The finite-chain semigroup identity tested against products of bounded continuous endpoint feature tests can now pass to the limit by the joint convergence already established. Those tests determine the two endpoint measure, proving
\[
 p_{s+t}(x,y)=\int p_s(x,z)p_t(z,y)\,\nu(dz)
\]
for \(\nu^2\)-almost every \(x,y\) at the fixed \(s,t\). Both sides are continuous on \(S^2\), the right side by \(L^2\) continuity of the rows, so equality holds for every \(x,y\). Since this reasoning applies to every positive \(s,t\), the all-point identities, including the diagonal identities, are established. The positive-time kernels are also continuous as a function of time in \(L^2(\nu^2)\): the Hilbert–Schmidt difference is bounded by the \(\ell^2\) norm of \((\theta_i^t-\theta_i^s)_i\), using \(P_t=A\operatorname{diag}(\theta_i^t)A^*\) and the contraction \(A\).

## 3. Surviving eigenspaces and the exact normalization test

On the retained coordinate space let \(C=A^*A\), so \(0\le C\le I\). The all-point diagonal semigroup identity at \(2t\) gives
\[
 \|v_t(x)\|^2=\|Av_t(x)\|^2,\qquad v_t(x)\in\ker(I-C)
 \quad(x\in S,\ t>0).
\]
Consequently \(\operatorname{diag}(\theta_i^t) A^* f\in\ker(I-C)\) for every \(f\in L^2(\nu)\): pair with any vector orthogonal to that kernel and use that \(\langle v_t(x),b\rangle=0\) for every \(x\). Letting \(t\downarrow0\), diagonal multiplication converges strongly to the identity on the retained coordinates, showing \(\operatorname{ran}A^*\subseteq\ker(I-C)\). In particular \(C\) is the orthogonal projection onto \(\ker(I-C)\). Its range equals \(\operatorname{ran}A^*\), and is invariant under all diagonal multipliers \(\operatorname{diag}(\theta_i^t)\) by the same argument. These multipliers are self-adjoint, so it is a reducing subspace.

It follows that \(A\) maps this subspace isometrically onto its image and kills the perpendicular subspace, and the limiting operator on the image is diagonal multiplication restricted to the surviving subspace. Within each distinct positive eigenvalue block \(\{\theta_i=\theta\}\) the surviving multiplicity is therefore its dimension minus an integer lost multiplicity \(m_\theta\). Discarded eigenvalues tending to zero at the start have no positive-time contribution, by the uniform tail bound. In particular
\[
 \lim_n G_n(t)-\int p_t(x,x)d\nu(x)
    =\sum_{\theta>0}m_\theta\theta^t
\]
along the fully extracted subsequence. Both series converge by (1); the trace on \(S\) is nonnegative and finite. The normalization test follows even without taking spectra: if the finite trace at time one is \(2\), the sampled nonnegative diagonal has expectation \(2\) before convergence; its limiting expectation is at most \(2\) and is equal if and only if the diagonals are uniformly integrable, by applying weak convergence to bounded truncations and subtracting their expectations from \(2\).
