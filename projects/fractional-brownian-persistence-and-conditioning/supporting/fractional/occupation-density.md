# The density of fractional Brownian positive occupation

With $A=\int_0^1\mathbf1_{\{B(t)>0\}}\,dt$ as in [the three arcsine laws](../../p4e-arcsine-laws.md), $A$ has a continuous density on $(0,1)$, and for some $d>0$
$$
           f_A(x)=(1-H)c_A x^{-H}(1+O(x^d))\qquad(x\downarrow0).
$$
Symmetry gives the other endpoint. This proves the density power in [Sadhu and Wiese, Eq. (56)](https://arxiv.org/pdf/2103.09032). We use the power-saving distribution estimate from the arcsine proof. The argument for passing to densities is included since differentiating an equivalent alone would not suffice.

## 1. A variation of the time coordinate

For smooth $v$ supported in $[-1,2]$ with $v(0)=v(1)=0$, put $\phi_u(t)=t+uv(t)$ for sufficiently small real $u$, and
$$
                 B_u(t)=\phi_u'(t)^{-H}B(\phi_u(t)).
$$
For any bounded measurable path functional $G$ on $[0,1]$,
$$
      \left.\frac d{du}\mathbf E G(B_u)\right|_{u=0}
                 =\mathbf E[G(B)S_v],                                \tag{1}
$$
where $\|S_v\|_p\le C_{p,H}\|v\|_{C^{20}}$ for every finite $p\ge1$.

Here are the covariance details. Let $\mathcal H$ be the Gaussian linear span of $B$ and $e_t=B(t)\in\mathcal H$. A function $F$ is represented by $h_F$ if $F(t)=\langle h_F,e_t\rangle$. For a compactly supported continuous extension to the line with $F(0)=0$ the squared representing norm is bounded by
$$
                  C_H\int |\widehat F(\xi)|^2|\xi|^{1+2H}\,d\xi .
$$
Indeed realize $e_t$ by $c_H(e^{it\xi}-1)|\xi|^{-1/2-H}$ in the real Hilbert space of Hermitian functions, using the increment variance to fix $c_H$, then use Fourier inversion and orthogonal projection. We only need functions with integrable Fourier transforms. In particular with $\omega$ a fixed frequency, the functions $e^{ik\omega t}-1$ and $t^{2H}e^{ik\omega t}$ on $[0,1]$ have representing norms $O_H((1+|k|)^{H+1/2})$, treating real and imaginary parts separately. Multiply by a fixed smooth cutoff equal to one on $[0,1]$ and use the extension $t_+^{2H}$ for the power. The latter cut-off power has transform $O_H((1+|\xi|)^{-1-2H})$ by splitting smoothly at $1/|\xi|$ and integrating three times by parts above that scale. Translation of frequency gives the stated norm bounds.

Write $\Delta_u(t,s)=\mathbf E[B_u(t)B_u(s)]-\mathbf E[B(t)B(s)]$. It is a sum of terms
$$
         t^{2H}a_u(t,s),\qquad s^{2H}b_u(t,s),\qquad
                   |t-s|^{2H+2}c_u(t,s),                             \tag{2}
$$
where the coefficient functions vanish at $u=0$ and are differentiable there in $C^{10}([-2,2]^2)$ with derivative bounded by $C_H\|v\|_{C^{20}}$. Indeed $\phi_u(t)/t$ extends smoothly by integration of $\phi_u'$ along the segment from zero. The coefficient change multiplying $|t-s|^{2H}$ is proportional to
$$
 \left(\frac{(\phi_u(t)-\phi_u(s))^2}
 {(t-s)^2\phi_u'(t)\phi_u'(s)}\right)^H-1 .
$$
This smooth symmetric expression vanishes to second order on the diagonal, by its zero diagonal value and symmetry. Divide by $(t-s)^2$ by Taylor's integral formula, giving the asserted bounds. Only the coefficients need extension outside the unit square.

Consequently $\Delta_u(t,s)=\langle e_t,D_u e_s\rangle$ for a self-adjoint trace-class operator differentiable at zero in trace norm, with $\|D'_0\|_1\le C_H\|v\|_{C^{20}}$ in that norm. To verify this, multiply each smooth coefficient in (2) by a smooth cutoff supported inside $(-2,2)^2$ equal to one on the unit square and use Fourier series of period four. The coefficients at indices $(k,l)$ are bounded by $C(1+|k|+|l|)^{-10}$ times the $C^{10}$ norm. Expand also $|t-s|^{2H+2}$ as a function of $t-s$ cut off inside $(-2,2)$, equal to the original power for $|t-s|\le1$. Its Fourier coefficients are $O_H((1+|j|)^{-3-2H})$ by the same argument with five integrations by parts. Since $\Delta_u$ vanishes on both axes, we may center every resulting product $F(t)G(s)$ to $(F(t)-F(0))(G(s)-G(0))$ by subtracting the axis values and adding the origin value. The resulting representing tensors are absolutely summable in trace norm by the preceding estimates. In particular the extra frequency $j$ costs at most $(1+|j|)^{1+2H}$ times the separate frequency bounds, leaving a summable inverse square. This proves continuity of the construction in the coefficient norms and hence the claimed derivative.

For a symmetric trace-class $D$ write $Q(D)=\sum_j \lambda_j Z_j^2$ using its eigenvalues and the associated standard Gaussian coordinates of $\mathcal H$. This is linear by finite-rank approximation, with $\|Q(D)\|_p\le C_p\|D\|_1$. The density implementing the covariance change $I+D_u$ on these coordinates is
$$
      \det(I+D_u)^{-1/2}\exp\big(Q(D_u(I+D_u)^{-1})/2\big).
$$
Indeed use the ordinary Gaussian formula on finite spectral truncations and pass to the limit, testing on cylinder functions. For small $u$ the trace norms are small, so the exponentials are uniformly integrable by Jensen applied with weights proportional to the absolute eigenvalues and the Gaussian square moment formula. The same bound with any fixed higher moment for sufficiently small $u$, together with Taylor expansion, gives the derivative in $L^1$ at zero equal to $S_v=(Q(D'_0)-\operatorname{tr}D'_0)/2$. The new path law is determined by the finite-dimensional distributions. This proves (1).

## 2. Selecting a direction

Almost surely $0<A<1$ by the endpoint probability estimates. Set $L=\log A$ and $\mu(w)=A^{-1}\int_0^1 w(t)\mathbf1_{\{B(t)>0\}}dt$. Enumerate the dyadic subintervals of $[0,1]$ level by level from coarse to fine. In each interval take a smooth nonnegative bump $w_i$ of integral one obtained by rescaling a fixed compactly supported bump inside $(0,1)$. Choose $v_i(t)=t-\int_0^t w_i(s)ds$ on $[0,1]$, with the same formula times a fixed smooth cutoff outside. All fixed derivative norms grow at most polynomially in $i$. Write $D_i$ for differentiation along $B_u$ with this $v_i$. The signs change by time reparametrization alone. Substituting the inverse map in the occupation integral gives
$$
 D_i L=\mu(w_i)-1,\qquad
 D_i\mu(w_j)=-\mu((w_jv_i)')-\mu(w_j)D_iL .
$$
The derivatives are polynomially bounded in $i,j$, uniformly in the sign set. Differentiation under expectations of smooth bounded tests with bounded derivatives follows directly, since the inverse Jacobian stays bounded away from zero and infinity for small $u$ at each fixed $i$.

Choose a smooth $0\le\chi\le1$ equal to zero on $|y-1|\le1/6$ and one on $|y-1|\ge1/3$. With $y_i=\mu(w_i)$ put
$$
 P_i=\prod_{j<i}(1-\chi(y_j)),\qquad
 G_i=P_i\frac{\chi(y_i)}{y_i-1},
$$
using zero at the removable singularity. Both $G_i$ and $D_i G_i$ are polynomially bounded and vanish if $P_i=0$. On $A\le2/3$, the event $P_i>0$ has probability decaying faster than every power of $i$. Indeed all bumps at the last completed dyadic level, having order $i$ cells, have $2/3<y_j<4/3$. Thus each such cell contains a zero, since its weighted positive fraction $A y_j$ lies strictly between zero and one. Consequently
$$
         \sup|B|\le C i^{-H/2}[B]_{H/2}
$$
where the Hölder seminorm has all finite moments by Gaussian continuity estimates. The event $[B]_{H/2}>i^{H/4}$ has superpolynomially small probability. Otherwise test $|B|\le C i^{-H/4}$ at arbitrarily many fixed distinct positive times, using the bounded joint Gaussian density (nondegeneracy follows from independence of the exponential functions in the Fourier representation).

Thus $\sum_i P_i\chi(y_i)=1$ almost surely on $A\le2/3$ by telescoping. For every smooth test $F$ compactly supported below $\log(2/3)$ apply (1) to $F(L)G_i$ and sum. This gives
$$
      \mathbf E F'(L)=\mathbf E[F(L)T],\qquad
      T=\mathbf1_{\{A\le2/3\}}\sum_i(G_i S_{v_i}-D_iG_i).
$$
The series with the indicator converges in every finite $L^p$ by Hölder, the polynomial bounds and the preceding probability estimate.

## 3. Recovering the density

On $(-\infty,\log(2/3))$ the law of $L$ therefore has density
$$
                   h(t)=-\mathbf E[T\mathbf1_{\{L\le t\}}].
$$
Indeed the right side integrated against $F'$ gives $\mathbf E[F(L)T]$ by Fubini, so the difference of the two measures is a constant multiple of Lebesgue measure. That constant vanishes by finiteness of the probability law and $h(t)\to0$ at $-\infty$. Absolute continuity now implies continuity of $h$ there. Reflecting $A$ to $1-A$ gives a continuous density throughout $(0,1)$.

Write $a=1-H$ and choose $\delta>0$ from the distribution estimate $\Pr(L\le t)=c_A e^{at}(1+O(e^{\delta t}))$. Average $h$ over $[t,t+r]$ with $r=e^{\delta t/2}$ as $t\to-\infty$. The average is $a c_A e^{at}+O(e^{(a+\delta/2)t})$. Its difference from $h(t)$ is at most
$$
       \|T\|_p\Pr(t<L\le t+r)^{1-1/p}
                    =O_p(e^{(a+\delta/2)(1-1/p)t}).
$$
Choose $p$ so large that the latter exponent exceeds $a$. Transforming back via $f_A(x)=h(\log x)/x$ proves the claim.

See the [higher derivative estimates](occupation-smooth.md) and [priority notes](bilateral-prior.md).
