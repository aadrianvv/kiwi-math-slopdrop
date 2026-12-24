# A two-competitor trial function

For the [laggard coefficient](../../p10a-laggard.md) one has $C\le 17/10$.

Use the notation of the laggard proof. Write $m\ge m_2$ for the largest two of $x_2,\ldots,x_N$, and set
$$
 u=\exp(b(x_1-m)),\qquad r=\exp(b(m_2-m)).
$$
For $u<1$ take
$$
 f=1-u+a u(1-u)(r-5/6)
$$
and take $f=0$ elsewhere. This is Lipschitz for each $N$ and vanishes on the absorbing set. It is an admissible test for the killed OU Rayleigh quotient $\mathbf E|\nabla f|^2/(2\mathbf E f^2)$. Indeed one can first cut off at infinity and within distance $\epsilon$ of the boundary, then smooth. The inner cutoff contributes a vanishing energy error since $|f|$ is at most its Lipschitz constant times the distance, and the boundary has Gaussian measure zero. For smooth compactly supported tests the Rayleigh inequality follows by differentiating the semigroup quadratic form at zero. Also $u\to0$ in probability as $N\to\infty$, hence $\mathbf E f^2\to1$.

Conditionally on the competitors the density of $u$ multiplied by $N$ is
$$
 \frac N{bu}\varphi\left(m+\frac{\log u}b\right)
 =\frac{N\varphi(b)}{b}\frac{e^{-M_N}}{u^2}
       \exp\left(-\frac{(M_N+\log u)^2}{2b^2}\right),\quad
 M_N=b(m-b).
$$
On $0<u<1$ the squared gradient divided by $b^2u^2$ is
$$
 A(u,r)=f_u^2+(f_u+(r/u)f_r)^2+((r/u)f_r)^2,
$$
a bounded polynomial since $f_r=a u(1-u)$. The extreme-point convergence of §3 of the laggard proof gives joint convergence of $(e^{-M_N},r)$ to $(RZ,R)$, where $R$ is uniform and $Z$ is independently gamma with shape two and rate one. Indeed the change $x\mapsto e^{-x}$ takes the limiting Poisson heights to a rate-one Poisson process on the positive half-line. The largest two heights correspond to the first two arrivals, whose ratio is uniform independently of the second arrival. By the uniform negative exponential moments of $M_N$ there and bounded convergence inside the integral,
$$
 \lim_{N\to\infty}\frac{N}{b^2}\mathbf E|\nabla f|^2
   =\int_0^1 2r\,dr\int_0^1 A(u,r)\,du
   =2-\frac{2a}{3}+\frac{10a^2}{27}.
$$
Taking $a=9/10$ and using $b^2\sim 2\log N$ proves $C\le 17/10$.
