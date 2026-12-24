# The entire lower moderate-deviation range for Stanley's tree-inversion coefficients

For the rooted-forest inversion polynomials \(I_n(z)\) of [Stanley, Foatafest 2000, slide 16](https://math.mit.edu/~rstan/transparencies/foata.pdf#page=16) write \(c_{n,k}=[z^k]I_n(z)\). This note extends the exact linear-scale coefficient equivalent through **all \(n\ll k\ll n^{3/2}\)**, without logarithmic gaps, to the lower edge of the known central Airy local limit. It does not claim a new central theorem or replace the separate upper- and lower-density proofs.

Let \(\lambda(q)=[(1-q)r(q)]^{-1}\), \(A(q)=1/r(q)=(1-q)\lambda(q)\), where \(r(q)>0\) is the smallest positive root of \(E_q(-r)=0\), \(E_q(z)=\sum_{j\ge0}q^{\binom j2}z^j/j!\). Put \(f_j(q)=(q\,d/dq)^j\log\lambda(q)\), and let \(q\in(0,1)\) be the unique saddle \(f_1(q)=k/n\), as proved in the linear-scale companion. Then, throughout the stated regime,
\[
 \boxed{\quad c_{n,k}\ \sim\
      \frac{n!\,A(q)\lambda(q)^n q^{-k}}{\sqrt{2\pi n f_2(q)}} .
       \quad}                                                               \tag{1}
\]
The entire finite saddle and eigenvalue in the exponential are literal. In particular with \(\beta=-\log q\) and \(\nu=2^{-1/3}|\alpha_1|\), where \(\alpha_1<0\) is the first Airy zero,
\[
  f_1(e^{-\beta})\sim(2\nu/3)\beta^{-1/3},\qquad
  f_2(e^{-\beta})\sim(2\nu/9)\beta^{-4/3}.                                    \tag{2}
\]
The real Ferrari–Spohn/Airy operator scaling for such tilted walks is classical ([Ioffe–Shlosman–Velenik 2015](https://arxiv.org/abs/1403.5073)); the additional assertion here is a **relative lattice coefficient equivalent** with vanishing tilt, which requires control of all complex twist frequencies. The central result of [Denisov–Kolb–Wachtel, Thm. 1.1(1.3)](https://opus.bibliothek.uni-augsburg.de/opus4/files/54861/54861.pdf#page=3) gives an additive uniform local estimate on the \(n^{3/2}\) scale (direct parking specialization described in the upper-moderate companion); at a vanishing scaled area it does not yield (1). [Alsmeyer–Bostan–Raschel–Simon](https://arxiv.org/pdf/2112.03016#page=22) already have fixed real \(q\) evaluation, not moving-coefficient extraction.

## 1. Analytic operator convergence at the Airy scale

Write \(h=\beta^{-1/3}\), and let \(P_{\beta,w}\) on nonnegative integers have entries
\[
 P_{\beta,w}(x,y)=p(y-x)e^{-\beta w y},\qquad p(j)=\Pr(\operatorname{Pois}(1)-1=j).
\]
Thus \(P_{\beta,w}=e^{-1}K(e^{-\beta w})\) for the parking transfer of the linear companion, and all its powers have norm at most one for \(\Re w\ge0\), by the Schur test applied to the unweighted walk kernel (row and column sums each at most one). Fix a sufficiently small constant \(\epsilon>0\), chosen in §2, and \(m=\lfloor\epsilon h^2\rfloor\). For all compact subsets of \(\Re w>0\), the lifted \(m\)-step operators
\[
 B_{\beta,w}=P_{\beta,w}^{\,m}
\]
converge in Hilbert–Schmidt norm to killed Brownian Feynman–Kac over time \(\epsilon\) with potential \(w x\). To compare the spaces, embed \(\ell^2\) by mapping \(v\) to \(\sqrt h\,v_{\lfloor h x\rfloor}\) on \([0,\infty)\) and compose with its adjoint on the input. Thus the lifted kernel has entries \(h B_{\beta,w}(\lfloor h x\rfloor,\lfloor h y\rfloor)\).

For endpoints with scaled limits \(x,y>0\), the free endpoint mass times \(h\) converges to the Gaussian heat kernel (the sum of \(m\) increments is \(\operatorname{Pois}(m)-m\), so use Stirling), and is everywhere \(O(1)\). Given the endpoint, the \(m\) Poisson counts are exactly the occupancy numbers of \(L=m+y_{\rm int}-x_{\rm int}\) independent uniform slots among \(m\) slots. Their cumulative fluctuations, scaled by \(1/h\), converge to a Brownian bridge of duration \(\epsilon\) by the [uniform empirical-process theorem of Donsker](https://www.jstor.org/stable/2236454): at grid time \(j/m\), use the number of \(L\) independent uniforms at most \(j/m\), subtract \(Lj/m\), and note \(L/h^2\to\epsilon\). Adding the linear interpolation of the prescribed endpoints gives the free bridge itself. Its minimum has no atom at zero by reflection for \(x,y>0\), and \(\beta\sum_{j=1}^m H_j\) converges to the time integral of the scaled bridge. The weight restricted to nonnegative paths has modulus at most one for these \(w\). This proves the kernel convergence at such endpoints, uniformly on compact sets of \(x,y>0,w\) by applying this argument to convergent subsequences.

For tails of the Hilbert–Schmidt integral, the maximum discrete entry is \(C/h\). From starting height \(x_{\rm int}\), the row sum is at most
\[
 e^{-c\beta m x_{\rm int}}+\Pr\!\left(\min_{j\le m}S_j<-x_{\rm int}/2\right)
 \le C e^{-c' x_{\rm int}/h}.
\]
Indeed either all heights stay at least \(x_{\rm int}/2\) so the potential gives the first term, or the centered free walk crosses down; tilt this walk by \(-1/h\) and apply the exponential maximal inequality, using \(m\log E e^{-X/h}=O(1)\). Reversing the path gives the same column bound (reverse increments \(-X\), same test of the minimum, potential on the same vertices as before). Thus the squared Hilbert–Schmidt tail outside either \(x,y\le R\) is \(O(e^{-c'R})\) by the maximum-entry and row/column sum bounds. Together with dominated convergence on bounded squares this proves the stated norm convergence, locally uniform in \(w\).

For real \(w>0\) the limiting operator has simple top eigenvalue \(\exp(-\epsilon\nu w^{2/3})\): the Dirichlet generator is \( \frac12 d^2/dx^2-wx\); scale \(x\) by \(w^{-1/3}\) and solve the ground-state Airy equation at \(w=1\). Take a fixed small complex disk about \(w=1\). The limiting family and the discrete families are holomorphic there, by the Feynman–Kac weights (on a strictly positive real-part strip the area powers are bounded by a constant times a weaker exponential), and the convergence above. The isolated top eigenvalue \(\rho_\beta(w)\) of the block continues holomorphically on a fixed disk and converges, with all fixed derivatives on a smaller disk, to \(\exp(-\epsilon\nu w^{2/3})\). This follows by the Riesz projection and norm convergence, with a fixed circle separating the simple top eigenvalue from the complement after shrinking the disk. Since the one-step operator commutes with the projection and is scalar on its range, its analytic branch \(\lambda_\beta(w)/e\) satisfies \(m\log(\lambda_\beta(w)/e)=\log\rho_\beta(w)\), taking the branches that are real at 1. It is the usual Perron \(\lambda(e^{-\beta w})/e\) for positive real \(w\) near 1. Differentiating proves (2). In the same disk the scalar coefficient of the projection at \(00\) is \(A(e^{-\beta w})=(1-e^{-\beta w})\lambda_\beta(w)\), first on the real interval by the Mallows–Riordan first pole and then analytically. Also the block powers on the complementary projection decay at a rate uniformly below \(\rho_\beta(1)\), by the resolvent bound on a circle around zero below the top eigenvalue.

## 2. A strict block deficit at every noncentral frequency

Let \(J=[1,1+\sqrt\epsilon]\), \(J_h=\{x_{\rm int}:x_{\rm int}/h\in J\}\). For every fixed \(\eta>0\) there is a constant \(d>0\) such that, for all small \(\beta\) and \(\eta\beta\le|\theta|\le\pi\), entrywise
\[
 \left|P_{\beta,1-i\theta/\beta}^{\,m}\right|
 \le D_\beta:=B_{\beta,1}-\frac d h\,\mathbf1_{J_h}\mathbf1_{J_h}^{\,T}.      \tag{3}
\]
For \(x,y\in J_h\) the limiting killed Brownian bridge kernel has strict characteristic modulus drop for any normalized frequency \(u=\theta/\beta\ne0\): the free bridge area is a nonconstant Gaussian, and restricting to positive bridges and weighting with the positive real tilt still gives an area distribution absolutely continuous with respect to that Gaussian. Consequently the phase cannot be constant. The kernel comparison is uniform for \(u\) in any compact angular range bounded away from zero and scaled endpoints in \(J\), by §1 and compactness. This proves (3) for bounded \(|u|\).

For all the higher frequencies use the **exact** free conditional characteristic function. Given the endpoint and total \(L=m+y-x\), the free area is an integer shift plus a sum of \(L\) iid uniform integers on \(\{1,\ldots,m\}\) (each Poisson count in slot \(j\) contributes \(m-j+1\)). Its characteristic modulus is at most
\[
 \exp[-c L\min(m^2\theta^2,1)],\qquad |\theta|\le\pi.                       \tag{4}
\]
This follows directly from \(|\sin(m\theta/2)|/(m|\sin(\theta/2)|)\) and the uniform-pair variance argument at \(|m\theta|\le\pi\) (middle band \(\pi\le |m\theta|\le2\pi\) by \(m\sin(\pi/(2m))\ge\sqrt2\); beyond that use \(|\sin(\theta/2)|\ge|\theta|/\pi\)). In particular there are no other lattice resonances.

Here discarding the killing and replacing the real area weight by the constant \(e^{-\beta m x}\) costs \(O(\epsilon)\) in conditional absolute expectation, including for the twisted factor. To check this, for the multinomial bridge the mean heights are their linear interpolation, at least \(h\). Its centered cumulative counts have squared maximal fluctuation \(O(L)\): on \([0,1/2]\) the centered uniform empirical count at time \(t\), divided by \(1-t\), is a martingale (the as-yet uncounted uniforms are conditionally uniform on \((t,1)\)); apply the \(L^2\) maximal inequality and reverse for the other half. Thus the crossing probability is \(O(L/h^2)=O(\epsilon)\). Also the expected absolute difference between the free area and \(m x\) is \(O(m^{3/2})\), since each count has standard deviation \(O(\sqrt m)\) and the endpoint difference is \(O(\sqrt m)\). On nonnegative paths the real weights differ by at most \(\beta|\mathrm{area}-m x|\), giving \(O(\epsilon^{3/2})\). These estimates also control the untwisted comparison, and \(e^{-\beta m x}\ge1-O(\epsilon)\). Fix \(\epsilon\) sufficiently small. Since \(L\sim m\sim\epsilon h^2\), (4) makes the free conditional characteristic modulus at most \(1/2\) for \(|\theta|\ge M\beta\) with a large fixed \(M\), for all large \(h\). The free endpoint mass is bounded below by \(c_\epsilon/h\) for endpoints in this band, by Stirling. This gives a fixed positive deficit times \(1/h\) at every remaining frequency. Sign reversal causes no change to these bounds. Together with the compact-\(u\) argument this proves (3) after taking a smaller \(d\) if necessary.

Choose \(d\) small enough that the limiting positive kernel \(D=B_1-d\mathbf 1_J\mathbf 1_J^T\) stays strictly positive (the real Brownian kernel has a positive minimum on \(J\times J\)). It has spectral radius strictly less than that of \(B_1\): pair its positive eigenfunction with the positive left ground state of \(B_1\) and use the strictly positive subtracted rank-one pairing. Norm convergence of the lifted \(D_\beta\) and the resolvent on a separating radius show their powers are \(O((\rho_\beta(1)-c_0)^j)\) for uniform \(c_0>0\), after reducing \(c_0\) if needed. By entrywise domination (3), the powers of the twisted blocks obey this norm bound. Leftover steps have norm at most one. For \(n/h^2\to\infty\), this proves
\[
 \left\|P_{\beta,1-i\theta/\beta}^{\,n-2m}\right\|
 \le C\bigl(\lambda(e^{-\beta})/e\bigr)^n e^{-c n/h^2}
 \quad(\eta\beta\le|\theta|\le\pi).                                     \tag{5}
\]
Replacing the exponent \(n-2m\) on the real eigenvalue by \(n\) costs only a bounded factor because the real block eigenvalue converges to a positive constant.

## 3. Boundary smoothing, which saves the full lattice width

For \(X=\operatorname{Pois}(1)-1\) and \(-X\), nonnegative survival from zero through \(j\) steps is \(O((j+1)^{-1/2})\). For \(X\) this is the critical total-progeny/Dwass bound, and for \(-X\) it follows from the weak Sparre Andersen identity and Berry–Esseen as in §2 of the upper-moderate companion, at \(\beta=0\). Thus the real killed \(m\)-step row at zero and the reversed column each have sum \(O(1/h)\). Their maximum entry is \(O(h^{-2})\) by surviving the first half, then bounding the free endpoint atom on the second half by \(O(m^{-1/2})\). This gives \(O(h^{-3/2})\) pointwise \(\ell^2\) norms for the zero row and column of every twisted block.

More importantly, in a free block of length \(j\) the joint area and endpoint maximum atom is \(O(j^{-2})\), for both step signs. Up to integer shifts and a unimodular change of the two targets these are the total and the linearly weighted total of independent Poisson counters on consecutive bins; the Fourier bound of §1 of the upper-moderate companion applies with all means 1. Conditioning on the first half of a killed block started at zero and bounding the free joint probability for the second half now gives maximum atom \(O(m^{-5/2})\) in the joint endpoint and area. For the zero column use time reversal as above; reversing the time sum changes it only by the difference of the fixed endpoints. Inclusion of \(e^{-\beta\mathrm{area}}\le1\) on retained nonnegative paths preserves these bounds. Write \(V_{\theta}=P_{\beta,1-i\theta/\beta}^{\,m}\). Parseval in the integer area and row/column sums then give
\[
 \int_{-\pi}^{\pi}\!\|e_0^TV_\theta\|_2^2\,d\theta,\quad
 \int_{-\pi}^{\pi}\!\|V_\theta e_0\|_2^2\,d\theta
 \ \le C m^{-5/2}\,m^{-1/2}=O(h^{-6}).                                 \tag{6}
\]
This is the saving needed when \(n/h^2\) diverges arbitrarily slowly.

## 4. Saddle extraction

Use the saddle \(q=e^{-\beta}\) of (1). From the linear companion \(k/n\to\infty\) implies \(\beta\to0\), and (2) gives \(h\asymp k/n\). Hence \(R=n/h^2\to\infty\), with no lower rate restriction. Let \(G_\theta=P_{\beta,1-i\theta/\beta}\). The original Cauchy integral for \(c_{n,k}/n!\) is \(q^{-k}e^n(2\pi)^{-1}\int e^{-ik\theta}(G_\theta^n)_{00}\,d\theta\).

On \(|\theta|\ge\eta\beta\), split off the first and last blocks \(V_\theta\); (5), Cauchy–Schwarz and (6) bound the integral in absolute value by \(C(\lambda(q)/e)^n h^{-6}e^{-cR}\). For \(|\theta|<\eta\beta\), choose \(\eta\) smaller than the analytic disk in §1. The complementary block spectrum has a uniform gap there. The same boundary split now uses the pointwise \(O(h^{-3/2})\) row and column norms, and the length \(O(\beta)=O(h^{-3})\) of this central angular interval; it gives an integrated complementary error at most \(C(\lambda(q)/e)^n h^{-6}e^{-cR}\). The leading part is exactly \(A(qe^{i\theta})[\lambda(qe^{i\theta})/e]^n\), with analytic branches.

By the analytic convergence in §1,
\[
 \Re\log \lambda(qe^{i\theta})-\log\lambda(q)
       \le -c h^{-2}(\theta/\beta)^2
 \quad (|\theta|\le\eta\beta),
\]
since the limiting log block eigenvalue is \(-\epsilon\nu w^{2/3}\), whose second derivative at \(w=1\) is \(2\epsilon\nu/9>0\); the first-order term has purely imaginary value along the circle, and the uniform third-order remainder allows a fixed small \(\eta\). With \(u=\theta\sqrt{n f_2(q)}\), the centered exponent \(n[\log\lambda(qe^{i\theta})-\log\lambda(q)]-ik\theta\) tends to \(-u^2/2\) for bounded \(u\): the linear part cancels, and the third-order error is \(O(|u|^3/\sqrt R)\). The amplitude \(A(qe^{i\theta})/A(q)\) is uniformly bounded on the interval and tends to 1 at fixed \(u\), using \(A(z)=(1-z)\lambda(z)\) and \(\theta/\beta=O(u/\sqrt R)\). Gaussian domination completes the integral and gives (1). Its leading integral after division by \((\lambda(q)/e)^n\) is of order \(h^{-6}/\sqrt R\) since \(A(q)\sim e h^{-3}\) and \(f_2(q)\asymp h^4\). Both error bounds above are therefore negligible for every \(R\to\infty\).
