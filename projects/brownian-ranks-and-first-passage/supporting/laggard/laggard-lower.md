# A lower bound by a divergence-free field

With the notation of the [laggard proof](../../p10a-laggard.md), $C\ge 6/5$. Use the unit positive eigenfunction $f$ of §2 extended by zero. By the spectral gap estimate there, $\mathbf E(f-1)^2=o(1)$ as $N\to\infty$. Moreover
$$
 \int |\nabla f|^2\,d\mu\le 2\gamma_N ,
$$
where $\mu$ is standard Gaussian measure. Indeed $h^{-1}\langle f,(I-P_h^{\rm free})f\rangle\le h^{-1}(1-e^{-\gamma_N h})$ and the Hermite expansion as $h\downarrow0$ yields the Gaussian Sobolev norm bound. In particular $f$ is locally Sobolev and its trace vanishes at a smooth boundary face, since it is zero on the exterior side.

Change each coordinate $x$ to $v=N\overline\Phi(x)$, uniform on $(0,N)$, and define
$$
 w(v)=N\varphi(\overline\Phi^{-1}(v/N))/b .
$$
Thus $w(v)\to v$ for fixed $v>0$ by Mills' ratio. Also $w(v)\ge c v$ for $0<v\le\sqrt N$, and $w(v)\ge c v/b$ up to $N/2$, for an absolute $c>0$ and all large $N$, by monotonicity of the Gaussian hazard function.

Write $t$ for the tagged coordinate and $y<z$ for the smallest two other coordinates in these variables. Fix $A>0$ and take $R$ independent uniform in $[N/4,N/2]$. Freeze the identities of the first two rivals, the value $z\le A$, and all remaining coordinates above $z$. Integrate in
$$
                       0<y<z,\qquad y<t<R.
$$
Write $\int_*$ for integration with $dt\,dy$, also averaging over $R$ and integrating over frozen variables with their original probability densities, summing over the ordered pair of identities and including the factor $1/N$ for the density of $y$. Thus on functions of $t,y,z,R$ alone the remaining weight is
$$
  \frac{(N-1)(N-2)}{N^2}(1-z/N)^{N-3}\,dz\,d\Pr_R ,
$$
tending in its $z$ factor to $e^{-z}dz$. This convention absorbs the factor $N$ for the tagged coordinate, so
$$
 \int_* \big(w(t)^2 f_t^2+w(y)^2 f_y^2\big)
       \le \frac{N}{b^2}\int |\nabla f|^2d\mu\le\frac{2N\gamma_N}{b^2}\to C .
$$

Set $r=y/z$, $u=y/t$, $a=6/5$, and use the divergence-free field
$$
 J_t=y[1+a(3-4r)(1/2-u)],\qquad J_y=-a y(1-r)u^2.
$$
Indeed $\partial_t J_t=a(3-4r)u^2=-\partial_y J_y$. Its normal component vanishes at $y=z$ and $y=0$. Integration by parts gives
$$
 \int_* (J_t f_t+J_y f_y)
   =\int_*^{\rm face} J_t(R,y) f(R,y)\ \longrightarrow (1+a/6)D_A,\qquad D_A:=\int_0^A e^{-z} z^2/2\,dz,
$$
where the face integral omits $dt$. Indeed $f=0$ at $t=y$ in trace sense. The formula can first be applied on $y>\epsilon$ and then along $\epsilon\downarrow0$ with vanishing boundary term, since $|J_y|\le a y$ and $f$ is square integrable for each fixed $N$. The integrability of the volume terms also follows from the cost estimate below. On the face, $|J_t|\ll A$, and $\int_*^{\rm face}(f-1)^2\le4\mathbf E(f-1)^2$ by the choice of $R$. For $f$ replaced by one the inner face integral tends to $(1+a/6)z^2/2$, since $y/R\to0$ and $\int_0^1 2r(3-4r)\,dr=1/3$.

For the cost,
$$
 \lim_{N\to\infty}\int_*\left(\frac{J_t^2}{w(t)^2}+\frac{J_y^2}{w(y)^2}\right)
 = D_A\int_0^1 2r\,dr\int_0^1\!du\,
  \left( [1+a(3-4r)(1/2-u)]^2+a^2 u^2(1-r)^2\right)
 = D_A (1+5a^2/36)=\tfrac65D_A .
$$
Indeed $|J_t|\ll y$ and $|J_y|\ll yu^2$. Below $t=\sqrt N$ the integrand is $O(u^2)$, integrable for $y<t<\infty$ and $y<z\le A$. Above this cutoff the integrated bound is $O_A(b^2/\sqrt N)$. We may therefore replace $w(v)$ by $v$ and $R$ by infinity in the limit, giving the displayed integral by the change of variables to $r,u$.

Cauchy–Schwarz gives $(6D_A/5)^2\le C(6D_A/5)$. Now $D_A\to1$ as $A\to\infty$, proving the claim.
