# A sector criterion for the pentagonal functional equation

Research draft, companion to [the three-ray result](PROOF.md).

Let $\alpha=2\pi/5$, $\omega=e^{i\alpha}$.

**Theorem.** Suppose $f$ is a nonconstant real entire function satisfying
$$
 f(\omega z) f(\omega^{-1}z)=1-f(z).
$$
Assume that it has no zeros in the **open** sector $|\arg(-z)|<\alpha$, and
$$
 \liminf_{R\to\infty} R^{-5/4}\log M(R,f)=0.                       \tag{1}
$$
Then it is the exceptional three-ray function of the main note up to a positive dilation of its argument. In particular all its zeros are positive and its order is $5/6$.

Condition (1) holds in particular for lower order $<5/4$. Neither a leading asymptotic, a sign at zero, nor a restriction on the remaining zeros is imposed. We do not claim sharpness of (1). This also gives an alternative to the ordered-zero uniqueness argument in §6 of the main note.

The transformation below is the scalar $Y$-system / thermodynamic Bethe ansatz approach. [Hilfiker–Runkel, Theorems 1.3–1.4](https://arxiv.org/pdf/1708.00001#page=4) already give strip uniqueness with positivity on the real axis, zero-freeness and **prescribed** asymptotics, including the relevant exponential choice in (1.2) there. Here positivity of the relevant branch and control of the growing term must be deduced. We use the classical positive-measure representation of Deny. The sector condition matters: there are many unrestricted entire solutions, as noted already in [Sibuya, §5](https://www.numdam.org/article/RCP25_1984__34__91_0.pdf#page=13).

## 1. A positive harmonic function

Set $Y(z)=-f(-z)$. Then $Y_+Y_-=1+Y$ where $Y_\pm(z)=Y(\omega^{\pm1}z)$, and
$$
 Y(0)\in\{\varphi,-1/\varphi\},\qquad \varphi=(1+\sqrt5)/2 .
$$
On the positive ray $Y$ has fixed sign $\sigma=\pm1$. On the two boundary rays we have
$$
 |Y(e^{\pm i\alpha}x)|^2=1+Y(x)\qquad (x>0).
$$
Consequently the harmonic function $U=\sigma\log |Y|$ on $|\arg z|<\alpha$ has nonnegative boundary values, allowing $+\infty$ at boundary zeros when $\sigma=-1$. Its value at zero is $\log\varphi$.

Write $d=\pi/(2\alpha)=5/4$. There are arbitrarily large radii $r$ on which
$$
 \max_{|z|=r}|\log|Y(z)||=o(r^d).                                   \tag{2}
$$
Indeed choose $R\to\infty$ in (1); by Jensen the number of zeros in $|z|\le 3R/4$ is $o(R^d)$. Take a radius $S\in(2R/3,3R/4)$ avoiding zeros, and divide $Y$ by its finite Blaschke product on the disk of radius $S$. The log modulus of the result lies below $\log M(R,Y)$ and is at least $\log |Y(0)|$ at zero. Harnack applied to the difference from the upper bound gives a lower bound $-o(R^d)$ for $|z|\le R/2$. The modulus of each Blaschke factor for a zero $a$ is at least $|r-|a||/(2R)$ on $|z|=r$ there. The average of $\log(2R/|r-|a||)$ over $R/4<r<R/2$ is bounded absolutely, uniformly in $a$. Summing and choosing $r$ proves (2).

Now $U\ge0$ on the sector by comparison in the truncated sectors: the harmonic measure of the outer arc at any fixed point is $O(r^{-d})$ by the map $(z/r)^d$ to a right half-disk (explicitly it is $\frac4\pi\Re\arctan((z/r)^d)$). Use (2) and let $r$ tend to infinity along those radii. In fact $U>0$, since its limit at zero is positive. In the negative branch this gives $-1<Y(x)<0$ on $x>0$, so the boundary values are finite also in that branch.

Under $z\mapsto z^d$ the positive harmonic representation on the right half-plane now has continuous boundary data on every finite boundary interval. Its possible extra term $c\Re z^d$ vanishes by (2), since the Poisson integral is nonnegative. Thus for $u(t)=U(e^t)$, the midpoint Poisson formula gives
$$
 u=K*\Phi_\sigma(u),\qquad
 K(t)=\frac1{4\alpha\cosh(dt)},\quad
 \Phi_+(s)=\log(1+e^s),\qquad \Phi_-(s)=-\log(1-e^{-s}).             \tag{3}
$$
Indeed the boundary values at $\pm i e^{dt}$ in the half-plane coordinates are both $\Phi_\sigma(u(t))/2$. The kernel has mass $1/2$, and its bilateral Laplace transform is
$$
 \int_{\mathbb R}e^{\lambda t}K(t)\,dt=\frac1{2\cos(\alpha\lambda)}
 \quad (|\Re\lambda|<d)                                           \tag{4}
$$
by the beta integral with variable $e^{2dt}$.

## 2. The positive branch

Put $g(s)=\Phi_+(s)-s=\log(1+e^{-s})$. Since $0<g(u)\le\log 2$, the function
$$
 v=\sum_{j\ge1} K^{*j}*g(u)
$$
is bounded, and $h=u-v$ satisfies $h=K*h$. It is nonnegative: it is bounded below, and iteration multiplies a constant lower bound by $2^{-j}$.

Apply [Deny, Théorème 3′, p. 5-10](https://numdam.org/item/SBCD_1959-1960__4__A5_0.pdf#page=11) to the positive measure $h(t)\,dt$ on $\mathbb R$ and the convolution measure $K(t)\,dt$, whose support is the whole group. The density is a nonnegative mixture of real exponentials with eigenvalue one. By (4) the only possibilities are $e^{\pm5t/6}$. As $h$ is bounded at $-\infty$, we conclude
$$
 u(t)=c e^{5t/6}+v(t),\qquad c\ge0 .
$$
Any two solutions of (3) in this branch whose difference is bounded agree: the supremum norm of the difference is at most half itself since $\Phi_+$ is $1$-Lipschitz. In particular $c=0$ gives only the constant $u=\log\varphi$. Otherwise normalize $c$ by translation of $t$, i.e. by positive dilation of $z$. Then all such solutions agree on the positive ray, and hence as entire functions.

## 3. The negative branch

Here $\Phi_-$ is positive and decreasing. Equation (3) gives
$$
 u(t+s)\le e^{d|s|}u(t),\qquad
 u(t)\ge\left(\int_{-1}^1 K(s)\,ds\right)\Phi_-(e^d u(t)).
$$
The first inequality follows by translation of the kernel and the second by restricting the convolution. Since $\Phi_-(s)\to\infty$ as $s\downarrow0$, $u$ is bounded away from zero. Equation (3) now bounds it above as well.

Let $u_0=\log\varphi$ be the constant solution, and $b=\Phi_-(u)-\Phi_-(u_0)$. On the compact range in question there exist $c,C>0$ such that
$$
 b(u-u_0)\le-c|u-u_0|^2,\qquad |b|\le C|u-u_0|.
$$
But $u-u_0=K*b$, and convolution with $K$ is positive semidefinite on $L^2$ by (4) on the imaginary axis. For $I=[-L,L]$,
$$
 \int_I b(K*b)\ge -\|b\|_\infty^2\int_I\int_{\mathbb R\setminus I}K(t-s)\,ds\,dt
 \ge -2\|b\|_\infty^2\int_{\mathbb R}|s|K(s)\,ds ,
$$
by first applying positivity to $b\mathbf 1_I$. This gives a uniform $L^2(I)$ bound on $u-u_0$ and hence $b$. Applying positivity on the whole line now forces $u=u_0$. Thus the negative branch gives no nonconstant solution.

Finally the known exceptional three-ray function satisfies the hypotheses by the main note, so uniqueness identifies the function asserted in the theorem.
