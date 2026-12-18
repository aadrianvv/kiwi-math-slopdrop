# Mixing of nonabelian Fibonacci and word walks on finite nilpotent groups

Research draft, 18 December 2026.

Let \(G\) be a finite nilpotent group of class at most \(r\), \(M=\exp(G)\) its exponent, and \(\mu\) a probability on \(G\) whose support generates \(G\), contains the identity, and has each positive mass at least a fixed \(a>0\). Fix \(d\) group words \(w_1,\ldots,w_d\) which give an automorphism of the free group on \(d\) generators. Evaluating them gives a bijection \(F_G:G^d\to G^d\). Let \(A\in\mathrm{GL}_d(\mathbb Z)\) be the matrix of exponent sums (one row per word), and let \(e_d\) be the last standard basis vector. Assume:
- \(A\) is hyperbolic, meaning no eigenvalue has absolute value \(1\);
- \(I=|\det[e_d,Ae_d,\ldots,A^{d-1}e_d]|>0\) and \(\gcd(I,M)=1\).

At each step, apply \(F_G\) to the tuple, then right-multiply its last coordinate by an independent sample from \(\mu\). Let \(P\) be the resulting transition, and let \(\pi\) be the uniform distribution on \(G^d\). For a probability \(\nu\), the \(L^2\) error below is \(\|\nu/\pi-1\|_{L^2(\pi)}\).

**Theorem.** Uniformly over \(G,\mu\) as above, the worst-start \(L^2\) error tends to zero as \(M\to\infty\) at times
\[
 t\ \ge\ C\,\log(2M)\log\log(3M),
 \tag{1}
\]
where \(C\) depends only on \(A,d,r,a\). There is also a set \(\mathcal E\) of integers of natural density one, depending only on these same parameters, along which \(t\ge C'\log(2M)\) suffices for the error to tend to zero. In the coprime formulation this has relative density one among the admissible moduli. For every \(M\) the fixed-accuracy mixing bound is \(O_{A,d,r,a}(\log(2M)\log\log(3M))\). These statements imply the corresponding total variation bounds.

For the nonabelian Fibonacci recursion \(X_{j+1}=X_j X_{j-1}B_{j+1}\) the tuple words are \((y,yx)\). These are invertible, \(A=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)\) is hyperbolic, and \(I=1\), so there is no restriction on \(M\). This includes finite Heisenberg groups with noise supported only on the identity and a fixed generating set of horizontal moves; independent central noise is not needed.

The support size is at most \(1/a\). Since a walk from a point has support size at most \(|\mathrm{supp}\,\mu|^t\), fixed-accuracy mixing needs \(\Omega_{a,d}(\log|G|)\) steps for nontrivial \(G\) with growing size. Also \(|G|\le M^{\sum_{j=1}^r \lceil1/a\rceil^j}\) by the lower central factors used below, so the logarithmic rate on \(\mathcal E\) has the optimal order. We do not give a cutoff or assert that the extra \(\log\log M\) is necessary for any nonabelian family.

**Original question and priority.** [Chatterjee–Diaconis (2020), §8 after Proposition 8.1, arXiv v2 p. 19](https://arxiv.org/pdf/2004.11491#page=19) introduced the above nonabelian Fibonacci example, proved ergodicity, and asked for convergence rates. [Dubail–Massoulié, arXiv:2106.10079 v2, §1.2 p. 6](https://arxiv.org/pdf/2106.10079#page=6) repeat the rate problem for general nonlinear or nonabelian recurrences. Their Theorems 1 and 3 already give the two rates for affine torus walks, including abelian Fibonacci. Our new assertion is their extension to genuinely nonlinear word maps on all finite groups of uniformly bounded nilpotency class, with a central-sector comparison and an elementary torus counting proof in the present observable setting. We make no claim for arbitrary nonlinear maps or nonnilpotent groups.

## 1. An elementary torus orbit estimate

Fix a hyperbolic \(B\in\mathrm{GL}_d(\mathbb Z)\) acting on \(\mathbb T^d\) and a continuous \(g:\mathbb T^d\to[0,1]\) with \(g(0)=1\) and \(g<1\) away from zero. For \(n\ge1\) and an integer \(s\ge0\) write
\[
 S(n,s)=\sum_{\substack{\xi\in (\frac1n\mathbb Z/\mathbb Z)^d\\\xi\ne0}}
               \prod_{u=0}^{s-1} g(B^u\xi).
 \tag{2}
\]
Then \(S(n,s)\to0\) uniformly for \(s\ge C\log n\log\log n\) as \(n\to\infty\), and for \(s\ge C'\log n\) along a density-one set.

**Encoding.** Let \(\tilde \xi_u\in[-1/2,1/2)^d\) be the canonical representative of \(B^u\xi\), and encode \(b\) steps by the integer carry vectors \(z_u=B\tilde\xi_u-\tilde\xi_{u+1}\), \(0\le u<b\). There are at most \(L_0<\infty\) possible nonzero carry vectors (depending only on \(B\)). If \(z_u\ne0\), then \(\|B\tilde \xi_u\|_\infty\ge1/2\), thus \(\|\tilde \xi_u\|_\infty\ge1/(2\|B\|_\infty)\), and \(g(B^u\xi)\le\gamma<1\) by compactness.

For two points with the same word, the lift differences have \(v_{u+1}=Bv_u\), with \(\|v_0\|_\infty,\|v_b\|_\infty\le1\). Decompose into the stable and unstable generalized eigenspaces. At \(m=\lfloor b/2\rfloor\), the stable projection comes from \(B^m v_0\) and the unstable projection from \(B^{m-b}v_b\); both are bounded by \(C_0\theta^m\) for fixed \(\theta<1\), absorbing Jordan polynomial factors. If both points have order at most \(Q\) in the torus, any nonzero coordinate of \(v_m\) has absolute value at least \(Q^{-2}\). Taking \(b=\lceil C_1\log(2Q)\rceil\) therefore forces \(v_m=0\), hence equality of the points by invertibility. In particular all-zero carry is reserved for the zero point.

Let \(\mathcal X\) be any finite \(B\)-invariant set of nonzero torus points of order at most \(Q\); write \(J_b(\xi)\) for its number of nonzero carries in \(b\) steps. For \(R=\lfloor s/b\rfloor\ge1\), removing unused end steps and applying Hölder to the \(R\) consecutive blocks yields
\[
 \sum_{\xi\in\mathcal X}\prod_{u=0}^{s-1}g(B^u\xi)
 \le\sum_{\xi\in\mathcal X}\prod_{i=0}^{R-1}\gamma^{J_b(B^{ib}\xi)}
 \le\sum_{\xi\in\mathcal X}\gamma^{RJ_b(\xi)}
 \le (1+L_0\gamma^R)^b-1.
 \tag{3}
\]
The middle step uses that \(B^{ib}\) permutes \(\mathcal X\). In the last step exactly \(j\) nonzero carries have at most \(\binom bj L_0^j\) words, and by injectivity only one point per word. Choosing \(Q=n\), \(b=O(\log(2n))\), \(R\ge C_2\log(b+1)\) with sufficiently large \(C_2\) proves the all-moduli convergence. By enlarging the time constant one can give any fixed positive upper bound on \(S(n,s)\), uniformly in \(n\ge1\) (for \(n=1\) it is zero).

For the density-one claim, let \(n\) range over a dyadic interval \([2^k,2^{k+1})\), and \(s_k=\lceil C_3(k+1)\rceil\). A point of exact order \(q\) occurs on the \(n\)-grid precisely when \(q\mid n\), and hence in at most \(2^{k+1}/q\) of these moduli. Group the rational points by orders \(2^\ell\le q<2^{\ell+1}\) (\(1\le\ell\le k\)), a \(B\)-invariant set, and use (3) with \(Q=2^{\ell+1}\), block size \(b_\ell\le C_4(\ell+1)\). It gives
\[
 2^{-k}\sum_{2^k\le n<2^{k+1}} S(n,s_k)
 \le \sum_{\ell=1}^k 2^{1-\ell}
     \big[(1+L_0\gamma^{\lfloor s_k/b_\ell\rfloor})^{b_\ell}-1\big].
\]
Choose \(C_3\) large so that \(\lfloor s_k/b_\ell\rfloor\ge R_0\) with
\((1+L_0\gamma^{R_0})^{C_4}<\sqrt2\). The summands are dominated by a summable \(C\,2^{-\ell/2}\); each fixed summand tends to zero. The displayed average tends to zero. Discarding the moduli with \(S(n,s_k)\) greater than the square root of the average gives a set of discarded moduli of density zero (take no discards if the average is zero). By monotonicity in \(s\) and changing constants from \(k+1\) to \(\log(2n)\), this proves the second claim.

## 2. Central characters and contraction by bounded commutators

On \(H^d\) with uniform measure let \(U f(x)=f(F_H(x))\) and \(D_\mu=\mathbb E_{b\sim\mu}R_b\), where \(R_b f(x)=f(x_1,\ldots,x_d b)\). The Markov operator on functions is \(T=UD_\mu\), with \(U\) unitary. Densities evolve by \(T^*\). This holds for \(G\) and every quotient \(H\) with projected noise, still with minimal positive mass at least \(a\) and identity mass at least \(a\).

Suppose \(H\) has class \(j\ge1\) and write \(Z=\gamma_j(H)\), its last nontrivial lower central subgroup, central in \(H\). It has a generating list \(c_1,\ldots,c_J\) of commutator words of length at most \(L\) in the noise generators and their inverses, with \(J,L\) bounded in terms of \(a,r\). To see this, in \(\gamma_u(H)/\gamma_{u+1}(H)\) the simple length-\(u\) commutators of generators generate: induct on \(u\), using that \([v,w]\) for \(v\in\gamma_{u-1}(H)\) is central modulo \(\gamma_{u+1}(H)\), hence multiplicative in each input there by the commutator identities, and that changing the first input by \(\gamma_u(H)\) does not affect this quotient. For \(u=1\) use the generators themselves. Word lengths are bounded recursively, starting at \(1\) and replacing a length \(L'\) by \(2L'+2\). The number of words of resulting simple commutator type is at most \(\lceil1/a\rceil^u\).

The subspace \(\mathcal H_\chi\) associated to \(\chi=(\chi_1,\ldots,\chi_d)\in\widehat Z^d\) consists of functions \(f(x_1z_1,\ldots,x_dz_d)=\prod_i\chi_i(z_i) f(x)\). These spaces give an orthogonal decomposition by Fourier analysis on central fibers. Each \(R_b\) preserves the spaces. Centrality gives \(F_H(xz)_i=F_H(x)_i\prod_j z_j^{A_{ij}}\), so \(U\) transports the labels by \(A^\top\) and \(U^*\) by its inverse. The trivial sector is the quotient walk on \((H/Z)^d\).

For the Jensen loss of \(D_\mu\) one has
\[
 \|f\|_2^2-\|D_\mu f\|_2^2
 =\tfrac12\sum_{b,b'}\mu(b)\mu(b')\|(R_b-R_{b'})f\|_2^2
 \ \ge\ a^2\sum_{b\ne 1,\ b\in\operatorname{supp}\mu}\|(R_b-I)f\|_2^2.
 \tag{4}
\]
The same bound holds for \(D_\mu^*\) because inverse translations have the same displacement norms. For each \(c_v\), a word telescope using unitarity and the triangle inequality shows \(\|(R_{c_v}-I)f\|_2^2\le L^2\sum_{b\ne1}\|(R_b-I)f\|_2^2\). On \(\mathcal H_\chi\) the left hand side is \(|\chi_d(c_v)-1|^2\|f\|_2^2\). If \(\xi_v\in(\frac1M\mathbb Z/\mathbb Z)^d\) is the additive phase vector defined by \(\chi_i(c_v)=e^{2\pi i(\xi_v)_i}\), then \(|\chi_d(c_v)-1|\ge4\|e_d^\top\xi_v\|_{\mathbb R/\mathbb Z}\). Summing the telescope bounds over \(v\) in (4) and using \(1-u\le e^{-u}\) gives, for a fixed \(\beta>0\) depending only on \(a,r\),
\[
 \|D_\mu^* f\|_2^2\le
 \exp\!\left(-\beta\sum_{v=1}^J\|e_d^\top \xi_v\|_{\mathbb R/\mathbb Z}^2\right)\|f\|_2^2.
 \tag{5}
\]

For a scalar phase vector \(\xi\) set \(C=[e_d,Ae_d,\ldots,A^{d-1}e_d]\). By Cayley–Hamilton \(A_0=C^{-1}AC\) is an integer companion matrix with determinant \(\pm1\). The map \(\xi\mapsto C^\top\xi\) on the \(M\)-grid is bijective since \(I\) is coprime to \(M\). In these phase coordinates the evolution by \(A^\top\) becomes \(B=A_0^\top\), still hyperbolic, and observation \(e_d^\top\xi\) becomes \(e_1^\top(C^\top\xi)\). Set
\[
 g(\eta)=\exp\!\left(-\frac{\beta}{d}\sum_{j=0}^{d-1}\|e_1^\top B^j\eta\|_{\mathbb R/\mathbb Z}^2\right).
\]
Because \([e_1,A_0e_1,\ldots,A_0^{d-1}e_1]\) is the identity, \(g=1\) exactly at zero. For \(t=s+d-1\), the product of the first \(t\) scalar weights in (5), along a forward orbit starting at \(\eta\), is at most \(\prod_{u=0}^{s-1}g(B^u\eta)\): each observed square in the exponents is used at most \(d\) times on the right. This connects the central-sector estimates to (2).

## 3. Quotient burn-in removes the dimensions of the sectors

Let \(f\ge0\) be a normalized density on \(H^d\), and let \(\bar f\) denote its uniform average over central fibers, the density of its projection to \((H/Z)^d\). Each Fourier component \(\mathcal P_\chi f\) is the corresponding central-fiber Fourier average, and pointwise \(|\mathcal P_\chi f|\le\bar f\). Thus every component has squared norm at most \(\|\bar f\|_2^2\), regardless of the dimension of the fiber or of the sector.

Under \(t\) iterates of \(T^*=D_\mu^*U^*\) the labels evolve backwards. For the estimates for all labels, reindex each initial \(\chi\) by its terminal label \((A^\top)^{-t}\chi\); the \(t\) factors in (5) are then exactly the first \(t\) factors on a forward orbit from that terminal label, in reverse order. This is a permutation, and distinct terminal sectors stay orthogonal. The map from a tuple of characters to the list \((\xi_1,\ldots,\xi_J)\) is injective since \(c_1,\ldots,c_J\) generate \(Z\), and the trivial tuple maps to the all-zero list. Summing the products in (5) over all nontrivial labels is bounded by summing over all lists of \(M\)-grid points except all zero. By (2) and the product comparison just proved, this yields
\[
 \|(T^*)^{s+d-1}f-1\|_2^2
 \le \|\bar f-1\|_2^2
   +\|\bar f\|_2^2\big[(1+S(M,s))^J-1\big].
 \tag{6}
\]
For the quotient term we only used its \(L^2\) contraction and invariance of constants. We used positivity only for the initial fiber bound; in applications the starting density after any prior time is nonnegative.

Induct over the class, using \(M\) throughout even if the exponent of a quotient is smaller (all phase vectors still lie on this grid). Let \(J_*\) be a uniform upper bound for \(J\). Start at any point mass; after \((j-1)(s+d-1)\) steps the induction hypothesis bounds the quotient squared error by \((1+S(M,s))^{(j-1)J_*}-1\). The trivial group is the base; if the quotient has smaller class than \(j-1\), use subsequent contraction. Apply (6) for the next \(s+d-1\) steps and use \(\|\bar f\|_2^2=1+\|\bar f-1\|_2^2\). The final bound is
\[
 \sup_x \big\|P^{\,r(s+d-1)}(x,\cdot)/\pi-1\big\|_2^2
 \ \le\ (1+S(M,s))^{rJ_*}-1.
\]
Section 1 gives (1), the density-one logarithmic rate and arbitrary fixed accuracy after increasing constants. All constants are independent of the group and the noise law in the specified class. Uniform is stationary at each step as both the word bijection and every right translation preserve it.
