# The Hardy endpoint in composition of analytic paraproducts: Question 1.3

Proof draft, 18 December 2026; independently checked by a second internal reader. [Aleman–Cascante–Fàbrega–Pascuas–Peláez, Question 1.3 on arXiv PDF p. 3](https://arxiv.org/pdf/2111.08540#page=3), [J. Math. Pures Appl. 158 (2022), 293–319](https://doi.org/10.1016/j.matpur.2021.11.007), ask whether their Theorem 1.2(c) extends from the weighted Bergman spaces to all \(H^p\), \(0<p<\infty\). The answer is yes, including \(p<1\).

Use the notation of that paper: \(T_g f(z)=\int_0^z f\,g'\), \(S_g f(z)=\int_0^z f'g\), and let \(L_g\) have their representation (1.3) with \(P_{n+1}=0\) and \(P_n(0)\ne0\). Then
\[
 L_g:H^p\longrightarrow H^p\text{ is bounded}
 \quad\Longleftrightarrow\quad g^{n+1}\in BMOA.
\]
The given source proves sufficiency already. It also proves the case \(P_n=1\) even on \(H^p\), and separately proves the ordinary-operator-norm inequality for \(T_g^n\) in Proposition 4.1, which itself implies power compactness if and only if compactness. None of these is claimed as new. The argument below addresses precisely the outstanding cancellation among terms of \(P_n(T_g)\). A targeted search under the title, Question 1.3, and \(P_n(0)\)/Hardy paraproducts did not find a later resolution; related radicality and mixed-symbol boundedness results do not by themselves handle this inference.

## 1. Known inputs and normalization

Assume \(L_g\) bounded. Since \(P_n(0)\ne0\), the operator is nontrivial in the sense of the source (constant \(g\) is immediate). Theorem 1.1(a) gives \(g\in BMOA\). In particular all finite powers of \(g\) belong to every finite \(H^q\), so the term in (1.3) containing \(\delta_0 f=f(0)\) is bounded and can be removed. We reduce to
\[
 L_g=\sum_{k=0}^n S_g^k T_g P_k(T_g),\qquad P_k(w)=\sum_{j=0}^{J}c_{kj}w^j,\quad c_{n0}\ne0.
 \tag{2}
\]
The case \(n=0\) is already covered by \(g\in BMOA\), so assume \(n\ge1\). Let \(D_r f(z)=f(rz)\) and \(g_r(z)=g(rz)\). The source's Proposition 4.3 gives \(\|L_{g_r}\|_{H^p}\le\|L_g\|_{H^p}\) for all \(r<1\), including \(p<1\). For every analytic \(f\),
\[
 D_r L_g f=L_{g_r}D_rf .
\]
Consequently polar integration of the \(p\)-th powers of Hardy means proves boundedness of the same \(L_g\) on each \(A_\gamma^p\), \(\gamma>-1\). Theorem 1.2(c) now gives \(g^{n+1}\in\mathcal B\), the Bloch space. Thus both \(g_r\) and \(g_r^{n+1}\) have uniformly bounded Bloch seminorms; the latter fact is used only to bound the radial prefix integrals. The \(BMOA\) seminorms of \(g_r\) are also uniformly bounded; this follows either by averaging rotations or by composing disk automorphisms with dilations and using Littlewood subordination. Let \(M>0\) be one common upper bound for the \(BMOA\) seminorms of \(g_r\).

For an analytic \(b\) write \(b_a=b\circ\varphi_a-b(a)\), where \(\varphi_a(z)=(a-z)/(1-\bar a z)\). We use the \(BMOA\) seminorm \(\sup_a\|b_a\|_{H^2}\), which is invariant under disk automorphisms. For every fixed \(q>0\) and positive integer \(l\),
\[
 \|(b_a)^l\|_{H^q}\le C_{q,l}\|b\|_{BMOA}^{\,l-1}\|b_a\|_{H^q}
 \tag{3}
\]
(the right side uses the seminorm). Indeed \((b_a)^l=l!\,T_{b_a}^{l-1}b_a\), since \(b_a(0)=0\), and \(T_{b_a}\) is bounded on \(H^q\) with norm bounded by its \(BMOA\) seminorm times a \(q\)-constant, by the standard Hardy-symbol theorem used in the source. By the same theorem applied to \(T_{b_a}^{l}1\), \(\|b_a\|_{H^q}\lesssim_q\|b\|_{BMOA}\) for all finite \(q\) (first use \(2l\ge q\)). In particular a center with \(\|b_a\|_{H^2}\ge \|b\|_{BMOA}/2\) also has \(\|b_a\|_{H^q}\gtrsim_q\|b\|_{BMOA}\): for \(q<2\), interpolate the \(L^2\) boundary integral between \(L^q\) and \(L^4\) by Hölder.

Let \(G_r=g_r^{n+1}\). If \(g^{n+1}\notin BMOA\), local convergence gives a sequence \(r_i\uparrow1\) with \(R_i=\|G_{r_i}\|_{BMOA}\to\infty\); a uniform bound would pass to all fixed centers and fixed Hardy radii. Choose centers \(a_i\) with \(\|(G_{r_i})_{a_i}\|_{H^2}\ge R_i/2\). Write
\[
 b_i=g_{r_i},\quad c_i=b_i(a_i),\quad H_i=b_i-c_i,\quad h_i=H_i\circ\varphi_{a_i}.
\]
Necessarily \(|c_i|\to\infty\), since \((G_{r_i})_{a_i}=(c_i+h_i)^{n+1}-c_i^{n+1}\) has bounded \(H^2\) norm whenever \(c_i\) stays bounded, by (3). In particular \(|a_i|\to1\). For each fixed \(q>0\), (3) and the binomial expansion now give, for large \(i\),
\[
 \|(G_{r_i})_{a_i}\|_{H^q}\asymp_{q,n,M}|c_i|^n\|h_i\|_{H^q}.
 \tag{4}
\]
More precisely the error after the \((n+1)c_i^n h_i\) term is at most \(C |c_i|^{n-1}\|h_i\|_{H^q}\). For sums of finitely many terms throughout the proof we use the triangle inequality in the power \(\min(1,q)\) of the norm, so (4) does not use Minkowski for \(q<1\). It follows that \(|c_i|^n\|h_i\|_{H^p}\gtrsim R_i\) and \(|c_i|^n\|h_i\|_{H^q}\lesssim_q R_i\) for every fixed \(q>0\).

## 2. Local mass and analytic kernel estimates

Set \(Q(t)=\sum_{j=0}^J c_{nj}t^{j+1}/(j+1)!\). For any analytic \(h\) with \(h(0)=0\),
\[
 \|Q(h)\|_{H^p}\gtrsim_{p,Q}\|h\|_{H^p}.
 \tag{5}
\]
Indeed \(Q'(0)\ne0\), so pick \(\eta>0\) with \(|Q(t)|\ge c|t|\) on \(|t|\le\eta\), and \(B>\eta\) so that the same inequality, with possibly smaller \(c>0\), holds for \(|t|\ge B\) by the leading monomial. Along any radius a path from zero to \(\eta<|h|\le B\) has crossed \(|h|=\eta\). Thus the radial supremum of \(|Q(h)|\) dominates each radial \(|h|\) by a uniform positive factor, even if \(h\) reaches another root of \(Q\). The Hardy radial maximal inequality gives (5). All functions to which this is applied extend past the closed disk for each fixed \(i,a_i\). For any \(q>0\), both the radial and non-tangential maximal estimates used here follow by applying the Poisson bound to the subharmonic function \(|F|^{q/2}\), comparing the Poisson maximal function on a fixed aperture to the Hardy–Littlewood maximal function on its boundary trace, and using its \(L^2\) boundedness. No \(L^q\) maximal inequality with \(q<1\) is required.

By (3)–(5), \(|c_i|^n\|Q(h_i)\|_{H^p}\gtrsim R_i\) and \(|c_i|^n\|Q(h_i)\|_{H^{2p}}\lesssim R_i\). Put \(d_i=1-|a_i|\), \(\xi_i=a_i/|a_i|\), and let \(I_i=\{\xi_i e^{it}:|t|\le A d_i\}\), for a large fixed \(A\), and \(i\) so large that \(A d_i<1/10\). Under \(\varphi_{a_i}\) the harmonic-measure mass of the complement of this arc is \(O(1/A)\). Cauchy–Schwarz for the \(p\)-th power of the integrand therefore shows that at least a fixed fraction of the \(p\)-th power \(H^p\) norm of \(Q(h_i)\) is captured by \(\varphi_{a_i}(I_i)\). Since \(P_{a_i}(\xi)\le C/d_i\) for the Poisson kernel, in normalized angular measure we get
\[
 \|c_i^n Q(H_i)\|_{L^p(I_i)}\ge c_* d_i^{1/p} R_i
 \tag{6}
\]
with \(c_*>0\) fixed after \(A\) is chosen.

Put \(\mathcal N_i(\xi)=\sup_{z\in[a_i,\xi]}|H_i(z)|\) on that arc. For every fixed integer \(l\ge1\), non-tangential maximal control gives
\[
 \|\mathcal N_i^{\,l}\|_{L^p(I_i)}
 \le C_{A,p,l}d_i^{1/p}\|h_i^l\|_{H^p}
 \le C'_{A,p,l,M}d_i^{1/p} R_i/|c_i|^n .
 \tag{7}
\]
For the geometry, each segment lies in a Stolz cone at \(\xi\) of aperture at most \(1+A\), by \(1-|a_i+t(\xi-a_i)|\ge(1-t)d_i\). Under \(\varphi_{a_i}\) the aperture changes by at most a factor four: the formula for \(|\varphi_a(z)-\varphi_a(\xi)|/(1-|\varphi_a(z)|)\) is bounded by \(2|z-\xi|/(1-|z|^2)\) times \(|1-\bar a z|/|1-\bar a\xi|\), and the last factor is at most two on the segment by convexity. Changing angular measure back costs at most \(C_A d_i\), since \(P_{a_i}\gtrsim_A 1/d_i\) on \(I_i\). The last inequality in (7) is (3) and (4).

Choose a fixed \(K\ge1\), to be taken large after \(A\); put \(D_i=K d_i\), \(b_i^*=(1-D_i)\xi_i\), and
\[
 f_i(z)=\frac{(1-|b_i^*|^2)^{1/p}}{(1-\bar b_i^* z)^{2/p}}.
\]
The power is analytic and positive at zero, and \(\|f_i\|_{H^p}=1\) by the Poisson integral. For \(D_i<1/2\), \(f_i(a_i)\asymp_p D_i^{-1/p}\), and \(|f_i'(z)|\le C_p f_i(a_i)/D_i\) on the entire disk, since \(|1-\bar b_i^* z|\ge D_i\).

The radial prefix estimates are
\[
 \frac{|(T_{b_i}^{l}f_i)(a_i)|}{f_i(a_i)}\longrightarrow0
 \quad(1\le l\le J).
 \tag{8}
\]
Indeed integration by parts gives
\[
 l!\,(T_{b_i}^{l}f_i)(a_i)
 = f_i(0)(c_i-b_i(0))^l+\int_0^{a_i} f_i'(z)(c_i-b_i(z))^l\,dz .
\]
The first term divided by \(f_i(a_i)\) tends to zero, since \(f_i(0)/f_i(a_i)\lesssim (Kd_i)^{2/p}\) and the uniform Bloch bound gives at most logarithmic radial growth for \(c_i-b_i(0)\). On the radius \(z=t\xi_i\), \(u=(1-t)/d_i\ge1\), the integrand divided by \(f_i(a_i)\) and expressed in \(du\) has an integrable majorant \(C_{K,p,l} (K+u)^{-1-2/p}(1+\log u)^l\), from the kernel derivative and \(|c_i-b_i(t\xi_i)|\le C_M\log u\). For each fixed \(u\), the last difference tends to zero. The uniform Bloch bound on \(b_i\) first makes it \(O_u(1)\) along that short hyperbolic segment, so \(|b_i|\ge |c_i|/2\) there eventually. As \(\sup_i\|b_i^{n+1}\|_{\mathcal B}<\infty\), on that segment \((1-|z|^2)|b_i'(z)|=O(|c_i|^{-n})\); integrating over its bounded hyperbolic length establishes the claimed pointwise convergence. Dominated convergence proves (8) for each fixed \(K\).

## 3. Expand the operator and contradict boundedness

For \(b=b_i,c=c_i,a=a_i,H=b-c,f=f_i\) write
\[
 W_{kj,c}(t,u)=\frac1{j!}\int_u^t (c+s)^k(s-u)^j\,ds,\qquad B_{kj,c}(t)=W_{kj,c}(t,0).
\]
These are polynomials and the integrals are path independent. From the basepoint change formula for iterates and integration by parts,
\[
 T_b^j f(z)= f(a)\frac{H(z)^j}{j!}
 +\sum_{\ell=1}^j (T_b^\ell f)(a)\frac{H(z)^{j-\ell}}{(j-\ell)!}
 +\frac1{j!}\int_a^z f'(u)(H(z)-H(u))^j\,du .
\]
This holds also for \(j=0\) with the empty sum; for \(j>0\) the formula follows by differentiating the primitive iterates and matching at \(a\). The derivative of \(S_b^k T_b^{j+1}f\) is \(b^k b' T_b^j f\). Integrate along the segment from \(a\) to \(z\), and exchange the two integrals in the final term. The increment in \(S_b^k T_b^{j+1}f\) is thus
\[
 f(a) B_{kj,c}(H(z))
 +\sum_{\ell=1}^j (T_b^\ell f)(a)B_{k,j-\ell,c}(H(z))
 +\int_a^z f'(u)W_{kj,c}(H(z),H(u))\,du .
 \tag{9}
\]
In the exchanged integral the inner primitive in the variable \(H\) is exactly \(W_{kj,c}\); injectivity of \(H\) is not needed.

For complex \(t,u\), straight integration in the polynomial kernel gives
\[
 |W_{kj,c}(t,u)|\le C_{k,j}|t-u|^{j+1}(|c|+|t|+|u|)^k.
\]
Thus on a segment ending at \(\xi\in I_i\), for \(|c_i|\ge1\), each kernel is at most
\(C|c_i|^n\sum_{l=1}^{n+J+1}\mathcal N_i(\xi)^l\).
Also the binomial expansion gives
\[
 \left|\sum_{k,j}c_{kj} B_{kj,c_i}(t)-c_i^n Q(t)\right|
 \le C|c_i|^{n-1}\sum_{l=1}^{n+J+1}|t|^l .
\]
Use (7)–(9), the derivative bound for \(f_i\), and the segment length \(\le (1+A)d_i\). The leading increment satisfies, with \(q_0=\min(1,p)\),
\[
 \left\|\frac{L_{b_i}f_i-L_{b_i}f_i(a_i)}{f_i(a_i)}
           -c_i^n Q(H_i)\right\|_{L^p(I_i)}^{q_0}
 \le \big[o_{i\to\infty;K}(1)+C_{A,p,n,J,M,L}\,K^{-q_0}\big]\,
                 d_i^{q_0/p}R_i^{q_0}.
 \tag{10}
\]
The small term comes from \(|c_i|^{-1}\) in the leading polynomial error and from (8) for the finite sum of prefix integrals. The \(K^{-q_0}\) term uses \(|f_i'|/f_i(a_i)\lesssim1/(K d_i)\) and (7) for the kernel error. In particular its constant does **not** depend on \(K\) or \(i\). All boundary formulas can be used literally for these smooth radial symbols and the kernels analytic past the disk.

Choose \(K\) so large that its term in (10) is less than \(c_*^{q_0}/4\), then \(i\) large. The \(q_0\)-power triangle inequality and (6) show
\[
 \|L_{b_i}f_i-L_{b_i}f_i(a_i)\|_{L^p(I_i)}
 \gtrsim f_i(a_i)d_i^{1/p}R_i\asymp_p K^{-1/p}R_i\longrightarrow\infty.
\]
On the other hand \(\|L_{b_i}f_i\|_{H^p}\le\|L_g\|_{H^p}\) by the radial estimate, and \(|(L_{b_i}f_i)(a_i)|\lesssim_p d_i^{-1/p}\|L_{b_i}f_i\|_{H^p}\) by the subharmonic Poisson point bound. The latter constant term has \(L^p(I_i)\) norm at most a fixed \(A,p\)-multiple of \(\|L_g\|\), since \(|I_i|\asymp_A d_i\). This contradiction proves \(g^{n+1}\in BMOA\) in the full literal Hardy-space scope.
