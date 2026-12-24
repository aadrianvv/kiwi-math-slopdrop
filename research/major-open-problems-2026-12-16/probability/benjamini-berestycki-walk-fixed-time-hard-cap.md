# Fixed-time local-time caps for the simple random walk: exact speed and continuum limit

Let \(S\) be simple symmetric nearest-neighbor walk on \(\mathbb Z\), started at zero, and condition on \(A_n^{(L)}=\{\sum_{k=1}^n\mathbf1_{\{S_k=x\}}\le L\text{ for every }x\}\), with integer \(L\ge2\). This is the **discrete deterministic-time** question in [Benjamini–Berestycki's 2008 preprint, §2.2 item 2, PDF p.6](https://arxiv.org/pdf/0805.3326v2#page=6), not their already studied first-hit conditioning. Write
\[
 K(q)(i,j)=\mathbf1_{\{i+j\le L-1\}}\binom{i+j}{j}(q/2)^{i+j+1},
 \quad 0\le i,j\le L-1.
\]
Let \(\lambda(q)>0\) and \(h_q>0\), \(\sum h_q(i)^2=1\), be its Perron eigenvalue and vector. There is a unique \(q_L>1\) with \(\lambda(q_L)=1\). Then the conditional path laws converge locally (in total variation on finite prefixes) to an equal mixture of right- and left-going laws, with deterministic magnitude of almost-sure velocity
\[
 \boxed{\quad
 \Gamma_{\mathrm{time}}(L)
 =\frac{1}{q_L\lambda'(q_L)}
 =\frac{1}{1+2\sum_i i\,h_{q_L}(i)^2}.
 \quad}
\tag{1}
\]
It is strictly smaller than the first-passage-conditioned discrete speed at every \(L\ge2\). As \(L\to\infty\), \(L\Gamma_{\mathrm{time}}(L)\to\gamma^\bullet\), the deterministic-time-conditioned Brownian velocity of [Mottram, Theorem 1.1 and Lemma 3.3](https://arxiv.org/pdf/1411.6943#page=2), strictly below the first-passage constant \(\gamma_0\). For \(L=1\) the finite-speed formula has \(q_1=2\), gives 1, and the two velocities coincide.

We use the classical nearest-neighbor discrete Ray–Knight transfer kernel; see [van der Hofstad–Klenke, (2.1), §3.1](https://www.staff.uni-mainz.de/klenke/papers/hk.pdf#page=19) and the companion giving the first-passage speeds. Their polymer models have other weights. [Foss–Sakhanenko](https://arxiv.org/abs/2007.05165) concern hitting a high level, not conditioning on elapsed time. Mottram settles the continuous deterministic-time question; the exact discrete cap law and its limit below use the time-generating-function pole and the hard-cap tail comparison.

## 1. The terminal site and the two actual tail series

Take a finite path ending at \(y>0\), and write \(d_x\) for its number of downward steps from \(x\) to \(x-1\), and \(u_x\) for upward steps from \(x\) to \(x+1\). Net edge flux gives \(u_x=d_{x+1}+\mathbf1_{\{0\le x<y\}}\). At every visited site other than \(y\), the last departure must point toward \(y\). Conversely, given the counts, choose ordered departure lists with just this last-direction constraint at each nonterminal site and with no ordering restriction at \(y\). There is exactly one path per such collection. Indeed start at 0 and consume the lists in order; the net flow equations prevent it from stopping anywhere but \(y\). If some departures remained after stopping there, the residual counts would be balanced at every vertex. From any site with an unused list, its still-unused last departure carries a flow toward \(y\); residual balance then propagates the existence of an unused list all the way to \(y\), a contradiction. Terminating zero tails prevent disconnected counts outside the visited range. This is the one-dimensional last-exit enumeration.

Let \(q\) mark the time, so each departure has weight \(q/2\). For \(1\le x<y\), with \(i=d_{x+1}\), \(j=d_x\), there are \(i+1\) right departures and \(j\) left departures and the last is rightward. Visits equal departures, so the factor is exactly \(K(q)(i,j)\). At 0, the number of visits does *not* count the initial time; the analogous cap is \(i+j\le L\). At the terminal \(y\), in contrast, one extra visit counts after the last departure: with \(i=d_y\) and \(j=d_{y+1}\), the cap is \(i+j+1\le L\), and all \(\binom{i+j}{i}\) departure lists are allowed. These are essential differences from first-hit conditioning.

In either outer tail (reflect the right tail relative to the left), the transfer from \(i\ge1\) to \(j\ge0\) is
\[
 R(q)(i,j)=\mathbf1_{\{i+j\le L\}}\binom{i+j-1}{j}(q/2)^{i+j}.
\tag{2}
\]
The tail terminates at \(i=0\). Put \(T_0(q)=1\) and let \(T_i(q)\) for \(1\le i\le L\) be the sum of the weights of all paths of this recursion until termination. In the nonterminating matrix it suffices to keep \(1,\ldots,L-1\), since state \(L\) has only a transition to 0.

For real \(q>0\), this nonterminating matrix has spectral radius **strictly below** \(\lambda(q)\). Its conjugate by the diagonal square roots of the indices has symmetric entries
\[
 \widetilde R(q)(i,j)=\sqrt{j/i}\,R(q)(i,j)
 =\sqrt{K(q)(i-1,j)K(q)(i,j-1)} .
\]
For a nonnegative unit Perron vector \(u=(u_1,\ldots,u_{L-1})\), Cauchy–Schwarz bounds its quadratic form by the geometric mean of \(\sum_{ij}u_i u_j K(q)(i-1,j)\) and \(\sum_{ij}u_i u_j K(q)(i,j-1)\). These are equal by symmetry. If \(v\) is \(u\) padded by a zero at index 0 and \(v'\) by a zero at index \(L-1\), the first is \(\langle v',K(q)v\rangle<\lambda(q)\), since \(v\) cannot be the positive principal vector and the primitive symmetric matrix has no other eigenvalue of that absolute size. This proves the strict comparison. The \(L=1\) tails terminate in one step and need no comparison.

Now \(\lambda(1)<1\) (all row sums are strictly smaller than 1), \(\lambda(q)\to\infty\), and \(\lambda'(q)>0\) by differentiating the positive 00 entry and using the positive eigenvector and nonnegative remaining derivatives. Thus \(q_L>1\) exists uniquely and at that point the outer-tail radius in (2) is \(<1\). By continuity it remains \(<1\) at some \(q_L+\eta\). Absolute majorization of each complex entry inside that disk by its value at \(q_L+\eta\) proves by geometric summation that all tail series are analytic beyond the pole. This continues to hold if we mark each visited tail site by a weight \(s>1\) sufficiently close to 1: multiply the nonterminating matrix and last-to-zero weights by \(s\). Such an extra weight marks the entire attained left range, not the time spent there. Modifying finitely many site caps to smaller numbers also preserves analyticity: use the finitely many modified transfer matrices through those sites, followed by a homogeneous analytic tail series.

## 2. Generating function and the actual infinite conditioning

For \(0\le i\le L-1\) the left and right boundary weights for positive endpoint are explicitly
\[
 U_i(q)=\sum_{j\le L-i}\binom{i+j}{j}(q/2)^{i+j+1}T_j(q),
 \qquad
 V_i(q)=\sum_{j\le L-1-i}\binom{i+j}{j}(q/2)^{i+j}T_j(q).
\tag{3}
\]
These formulae use exactly the time-0 and terminal caps noted above. Both are analytic and strictly positive for real \(q>0\) in their domain. For a fixed endpoint \(y\ge1\), the unnormalized path generating function is \(U(q)^\mathsf{T}K(q)^{y-1}V(q)\), also when \(y=1\) (there is then no interior transfer). Endpoint 0 has only an origin factor \(\binom{i+j}{i}(q/2)^{i+j}\mathbf1_{\{i+j\le L\}}\) and the two tails, summed over \(i,j\ge0\), and is analytic. Reversing signs handles negative endpoints. Summing positive endpoints gives \(U^\mathsf{T}(I-K(q))^{-1}V\), first where the generating series converge absolutely and then as an analytic expression.

There is no competing pole on the circle \(|q|=q_L\). Inside, \(|K(q)|\le K(|q|)\) and the latter has radius \(<1\). On that circle, if \(K(q)v=v\), then \(K(q_L)|v|\ge|v|\), and pairing with its positive Perron eigenvector forces equality, so \(|v|\) is itself the strictly positive Perron vector. All terms in each row in the complex equation must align in phase with the row output. In row 0 the nonzero self-loop term \(K(q)(0,0)v_0=(q/2)v_0\) forces \(q/q_L=1\). The pole at \(q_L\) is simple by simplicity of the eigenvalue and \(\lambda'(q_L)>0\). Since the tail series are analytic on a larger disk, after subtracting this pole the expression is analytic on some disk of radius \(>q_L\). Its \(n\)th coefficient is
\[
 P(A_n^{(L)},S_n>0)\sim
 \frac{\langle U(q_L),h_{q_L}\rangle\langle h_{q_L},V(q_L)\rangle}
 {q_L\lambda'(q_L)}q_L^{-n},
\tag{4}
\]
with positive numerator. The same extraction has an exponentially smaller error by Cauchy's estimate. Endpoints in any fixed finite set have analytic series and are exponentially negligible.

We verify that the drifted direction and law are properties of the *infinite path*, not just a finite-endpoint counting statement. A fixed admissible path prefix of length \(m\) uses up known counts at finitely many sites. Conditional on it, the suffix is a walk started at its endpoint, with cap reduced by those counts, counting suffix times \(1,\ldots,n-m\). If the final endpoint is to the right beyond all modified sites, summing over it gives a finite modified boundary vector followed by the same \((I-K(q))^{-1}\) factor and the unmodified right vector. This follows by the same last-exit counting with the starting site translated to zero: there are only finitely many modified interior matrices, and the tail modifications are the finite substitutions described after (2). Endpoints between absolute 1 and that finite cutoff have no long intervening homogeneous segment; their series are analytic. Multiply by the prefix weight \((q/2)^m\). Extracting the simple pole (possibly with zero numerator for an impossible prefix) and taking its ratio with (4) proves convergence of every fixed prefix under \(A_n^{(L)}, S_n>0\), hence gives a probability law \(Q^+\) by finite-prefix consistency. The analogous limit is its reflection \(Q^-\); conditioning only on \(A_n^{(L)}\) gives their half mixture, since endpoint 0 is negligible.

For the right-going claim, apply (4)'s extraction with the extra \(s>1\) weight on the number of visited negative sites. Only the left vector in (3) changes, its tail now analytic as proved above, so the conditional moment of \(s^{-\min_{k\le n}S_k}\) is uniformly bounded under \(A_n^{(L)},S_n>0\), with 0 included in the minimum. This gives tight negative range uniformly in \(n\). Passing first on any fixed prefix and then over all time shows the infinite negative range of \(Q^+\) is bounded almost surely. Every site is visited at most \(L\) times under \(Q^+\), by the corresponding finite-prefix assertions. Consequently the path tends to \(+\infty\) almost surely; \(Q^-\) tends to \(-\infty\). For \(L=1\) a valid long path is monotone except for a possible initial out-and-back step pair; the two signed limits and unit speed follow directly.

## 3. Actual count marks and the strictly different velocity

With final endpoint at least \(m\), fix the downward counts \(d_1=i_1,\ldots,d_m=i_m\) in the stack enumeration. Its generation gives the left weight \(U_{i_1}(q)\), the string of fixed transfer entries, and the \(i_m\)-component of \((I-K(q))^{-1}V(q)\) from summing the terminal endpoint. Endpoints at bounded distance are again analytic. Dividing residues by (4) proves that the joint limiting mark field is a Markov chain with first law proportional to \(U_i(q_L)h_{q_L}(i)\), Perron transition \(K(q_L)(i,j)h_{q_L}(j)/h_{q_L}(i)\), and invariant probability \(h_{q_L}(i)^2\).

For clarity these marks are the true total downcrossings in the limiting path. Take a joint subsequential path/mark limit (marks are uniformly bounded by the cap). If \(d_m=0\), after the first visit to \(m\) no later downcrossing from \(m\) is possible within the finite path. For any \(x<m\) all the marked downcrossings from \(x\) then occur by \(\tau_m\). Impose \(\tau_m\le T\) and test through arbitrary finite times \(T'\ge T\), so these statements pass to the joint limit. Under \(Q^+\) every \(\tau_m\) is finite by escape, the mark chain visits 0 infinitely often, and letting \(T,T'\to\infty\) identifies all the marks. For zero-mark levels \(r\), the first hitting time is exactly \(r+2\sum_{x<r}d_x\), with only finitely many nonpositive downcrossings. The ergodic theorem yields the velocity in (1) along those levels. The gaps of successive zero marks have a uniform geometric tail, as the finite chain has a uniformly positive chance to go to 0 from every state. Almost surely those gaps are \(o(r)\). Between the two passages the walk remains between the two levels, and elapsed time is at most \(L\) times the level gap by the cap; this interpolates the velocity to all time.

To see the derivative and strict inequality in (1), put \(\varphi(\theta)=\log\lambda(e^\theta)\) and \(h=h_{e^\theta}\). Differentiating the symmetric matrix gives
\(\varphi'(\theta)=1+2\sum i h(i)^2\).
For strictness define \(u_i=\partial_\theta\log h(i)\), let \(P_{ij}=K(e^\theta)(i,j)h(j)/(\lambda(e^\theta)h(i))\), and \(b_{ij}=i+j+1-\varphi'(\theta)+u_j-u_i\) on its positive entries. Differentiate each row sum twice, using \(P'_{ij}=P_{ij}b_{ij}\), and then average against the stationary law \(h^2\). The \(u'_j-u'_i\) terms cancel, giving \(\varphi''=\sum_{ij}h(i)^2P_{ij}b_{ij}^2\). Vanishing would force \(\varphi'=1\) from the 0 self-loop and mean reward 2 from the \(0\to1\to0\) cycle, a contradiction for \(L\ge2\). Since \(\log q_L>0\), (1) is strictly smaller than \(1/\varphi'(0)\), the first-passage speed in the earlier companion.

## 4. Limiting deterministic-time Brownian speed

For \(\kappa\ge0\), take \(q=e^{\kappa/L^2}\). Over \(\lfloor Lt\rfloor\) spatial steps the matrix powers compared to the first-passage kernel gain the factor
\[
 \exp\left\{\frac{\kappa}{L^2}\sum_{j<\lfloor Lt\rfloor}
                (D_j+D_{j+1}+1)\right\}.
\]
On survival this is bounded by \(e^{\kappa t}\), and under the same hard-killed diffusion convergence as in §§2–3 of the first-passage companion, it converges to the Feynman–Kac weight \(\exp(2\kappa\int_0^t Z_s ds)\), where \(Z\) has generator \(\partial_y+y\partial_{yy}\) and is killed at \(y=1/2\). This also holds for bounded \(\kappa_L\to\kappa\), by the same bounded convergence: the adjacent cap converges to the maximum cutoff at every diffusion path whose maximum is not exactly \(1/2\), which is an almost-sure event for interior starts.

For precision, the eigenvector compactness proof from the first-passage companion extends without a boundary assumption. The \(L\)-step weighted kernel is entrywise at most \(e^{\sup\kappa_L}\) times the unrestricted \(L\)-step kernel, whose entries are at most \(1/(L+1)\) because of the geometric immigration component. Its row sums are bounded, and its Perron eigenvalue to the \(L\)th power is bounded below by the compact-interval survival/return test. The rescaled eigenvectors therefore retain a uniform supremum bound. Over the \(\lfloor\epsilon L\rfloor\) steps used for interior equicontinuity, removing the new weight on surviving paths costs only \(O(\epsilon)\) in addition to the old cap-violation and coupling errors. The one-step bound above \(1/2+\delta\) changes only by \(e^{O(1/L)}\). The same compactness, symmetry and test-function argument thus gives strong \(L^2\)-convergence to the positive ground function of the killed Feynman–Kac semigroup, and
\[
 L\log\lambda(e^{\kappa_L/L^2})\ \longrightarrow\ \rho(\kappa),
\]
the top eigenvalue of the killed generator with added potential \(2\kappa y\).

The function \(\rho\) is continuous and strictly increasing (use the positive ground-state variational formula), \(\rho(0)<0\), and \(\rho(\kappa)\to\infty\) by testing on a compact interval away from 0. Let \(\kappa_*\) be its unique zero. Bracketing with fixed \(\kappa\)'s below and above that zero gives \(L^2\log q_L\to\kappa_*\); apply the same eigenvector convergence along these parameters. In the coordinate \(x=2y\), the limiting positive unit eigenfunction \(g_*\) on \(0<x<1\) solves the BESQ(2) killed generator with potential \(\kappa_*x\) at eigenvalue 0. Formula (1) therefore gives
\[
 L\Gamma_{\mathrm{time}}(L)\ \longrightarrow\
       \left(\int_0^1 xg_*(x)^2\,dx\right)^{-1}.
\]

This last number is exactly Mottram's \(\gamma^\bullet\). The zero-eigenvalue Rayleigh principle says that the probability with density \(g_*^2\) uniquely minimizes the ratio of the BESQ(2) Dirichlet energy \(\int_0^1 2x|g'(x)|^2dx\) to the mean \(\int_0^1 xg(x)^2dx\), over normalized radial Dirichlet functions (equivalently over finite-energy BESQ(2) occupation densities on \([0,1]\)). The value of that ratio is \(\kappa_*\). This is exactly Mottram's \(I_2(\nu)/E(\nu)\) variational problem, [equation (3.5), Lemma 3.3 and §4.1](https://arxiv.org/pdf/1411.6943#page=14), whose minimizing reciprocal mean is the deterministic-time conditioned Brownian velocity. Hence both the finite-\(L\) distinction of stopping conventions and the two distinct continuum limits hold.