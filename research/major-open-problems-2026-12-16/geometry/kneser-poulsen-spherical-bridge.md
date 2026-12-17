# A spherical Kneser–Poulsen bridge and uniform intersections of small caps

Let $p_i,q_i\in S^d\subset\mathbb R^{d+1}$, $d\ge1$, and $s_i=\cos r_i$, $0\le r_i\le\pi$. Write $C(p_i,s_i)=\{x\in S^d:\langle p_i,x\rangle\ge s_i\}$.

**Theorem.** Suppose some real symmetric matrix $G$ of order $N$ satisfies
$$
 G_{ii}=1,\qquad
 \langle p_i,p_j\rangle\le G_{ij}\le\langle q_i,q_j\rangle,\qquad
 G-ss^T\succeq0.
 \tag{1}
$$
Under the indicated contraction from $P$ to $Q$, surface measure of the union of the caps does not increase and that of the intersection does not decrease. There is no cardinality or rank bound.

**Uniform consequences.** Suppose the caps have common geodesic radius $r$, and the configurations admit a common separating chord length $a$:
$$
 |q_i-q_j|\le a\le |p_i-p_j|\qquad(i\ne j).
$$
A geodesic separator $\alpha$ corresponds to $a=2\sin(\alpha/2)$. Then

* both conclusions hold whenever $\sin^2 r\ge a^2(N-1)/(2N)$;
* the intersection conclusion holds for every $0\le r\le\pi/2$;
* the union conclusion holds for every $\pi/2\le r\le\pi$.

Indeed set $G_{ij}=1-a^2/2$ off diagonal in the first case. On the orthogonal complement of $\mathbf1$, $G-ss^T$ acts by $a^2/2$; on constants it acts by $N\sin^2 r-(N-1)a^2/2$. For the second case, if the original intersection is nonempty then a point $x$ in it gives $\langle x,\bar p\rangle\ge\cos r\ge0$, where $\bar p$ is the mean of the source vectors, whence
$$
 \cos^2 r\le|\bar p|^2
   =1-\frac1{N^2}\sum_{i<j}|p_i-p_j|^2
   \le 1-\frac{N-1}{2N}a^2 .
$$
Otherwise the conclusion is trivial. The third follows by complementing all caps and ignoring their null boundaries.

**Context.** This is a spherical adaptation of [Arman, Bondarenko, Prymak and Radchenko, §3](https://arxiv.org/pdf/2611.41086#page=5), combined with the ambient-shell method of [Wu and Peng, Hexagon 2612.00270v1](https://hexagonmath.org/pdf/2612.00270v1), who handle arbitrary spherical contractions for $N\le d+4$. [Bezdek, Theorem 2(ii)](https://arxiv.org/pdf/1704.08290#page=2) gives a strict spherical uniform intersection inequality under lower cardinality and additional separator/radius assumptions. We prove weak comparison, with no such restrictions in the small-cap intersection case. The bridge does not settle arbitrary spherical contractions.

## 1. Radial lift and first variation

It suffices to prove the intersection inequality: take antipodes of all centers and replace $s$ by $-s$ to handle the complement of the union. Choose unit vectors $w_i$ and a common unit vector $e$ with $\langle w_i,w_j\rangle=G_{ij}$ and $\langle w_i,e\rangle=s_i$; these exist by (1), taking $w_i=s_i e+v_i$ with $v_i\perp e$ and Gram matrix $G-ss^T$.

Use a fixed space $\mathbb R^{2m}$ containing these vectors and $N$ extra orthogonal coordinates $e_i$, with $m\ge2$. For now perturb the intermediate vectors to make them independent:
$$
 w_i^\varepsilon=\sqrt{1-\varepsilon^2}\,w_i+\varepsilon e_i,\qquad
 s_i^\varepsilon=\sqrt{1-\varepsilon^2}\,s_i=\langle w_i^\varepsilon,e\rangle.
$$
Write $w_i,s_i$ for these perturbed data temporarily, retaining the original endpoints $P,Q$. We will control the possibly wrong signs of small Gram changes explicitly.

Put $n=d+1$, $D=2m+n$, and choose any smooth nonnegative function $\psi$ compactly supported in $(1,\infty)$. Write $\eta=(-1)^m\psi^{(m)}$ and $E(v)=\int_v^\infty\eta(w)\,dw=(-1)^{m-1}\psi^{(m-1)}(v)$. For $X=P$ or $Q$ interpolate the normals by
$$
 u_i(t)=(\sqrt{1-t}\,w_i,\sqrt t\,x_i),\quad 0\le t\le1,\qquad
 F_X(t)=\int_{\mathbb R^D}\eta(|z|^2)\prod_i\mathbf1_{\langle u_i(t),z\rangle\ge s_i}\,dz .
$$
Both motions start at the same value. At $t=1$, polar integration in the first $2m$ coordinates and $m$ integrations by parts give
$$
 F_X(1)=\pi^m\int_{\mathbb R^n}\psi(|z|^2)
                  \prod_i\mathbf1_{\langle x_i,z\rangle\ge s_i}\,dz .
 \tag{2}
$$

Write $g_{ij}(t)=\langle u_i(t),u_j(t)\rangle$, affine in $t$, and abbreviate $\delta_i=\delta(\langle u_i(t),z\rangle-s_i)$ and $H_i=\mathbf1_{\langle u_i(t),z\rangle\ge s_i}$. Then
$$
 F_X(1)-F_X(0)=\tfrac12\sum_{i<j}\dot g_{ij}\,J_{ij},
 \qquad
 J_{ij}=\int_0^1\int_{\mathbb R^D}\delta_i\delta_j\prod_{k\ne i,j}H_k\,E(|z|^2)\,dz\,dt .
 \tag{3}
$$
The delta notation means integration on the two affine equalities against induced measure divided by $\sqrt{1-g_{ij}(t)^2}$. To verify (3), first work on a compact interval within $(0,1)$, replacing the Heavisides by smooth nondecreasing approximations with derivative a standard mollifier. Differentiate and use
$$
 \langle\dot u_i,z\rangle\eta(|z|^2)
   =-\tfrac12\langle\dot u_i,\nabla E(|z|^2)\rangle .
$$
Integration by parts gives only the distinct-index terms since $\langle\dot u_i,u_i\rangle=0$; pairing the two orders gives $\dot g_{ij}$. The normals are independent on the interval, so linear coordinates extending the two affine forms give the claimed limit: remaining walls meet this plane in null sets, and compact support and uniform pair independence give domination. The integrals of the absolute pair terms without $\dot g_{ij}$ are bounded by
$$
 C_{D,\psi}\int_0^1(1-g_{ij}(t)^2)^{-1/2}\,dt<\infty,
$$
since $|g_{ij}(0)|<1$ and $g_{ij}$ is affine. Thus endpoint continuity of $F_X$ and passage to the whole time interval prove (3). In particular
$$
 |\dot g_{ij}J_{ij}|\le C_{D,\psi}
 \left|\arcsin g_{ij}(1)-\arcsin g_{ij}(0)\right|
 \tag{4}
$$
with a constant independent of the perturbation.

## 2. Positive time-integrated ridges

We prove $J_{ij}\ge0$. Change variables
$$
 (\sqrt{1-t}\,z_W,\sqrt t\,z_X)=(e,0)+t(\xi_W,\xi_X)
$$
in the inner integral. Each affine form becomes $t\langle(w_k,x_k),\xi\rangle$, independent of $t$ in sign. The two deltas contribute $t^{-2}$; after the full Jacobian the remaining weight is
$$
 t^\gamma(1-t)^{-m},\qquad \gamma=2m+n/2-2\ge 2m-1 .
$$
Here
$$
 |z|^2=1+\frac{At^2}{1-t}+bt,\qquad
 A=|e+\xi_W|^2,\quad b=1+2\langle e,\xi_W\rangle+|\xi_X|^2 .
$$
The integration region in $\xi$ is a fixed polyhedral subset of the codimension-two equality space with a positive constant measure factor. The exceptional set $A=0$ has zero induced measure since $2m>2$. Absolute integrability was checked in §1. It is now enough to evaluate the sign, for $A>0$, of
$$
 \int_0^1 t^\gamma(1-t)^{-m} E\left(1+\frac{At^2}{1-t}+bt\right)\,dt .
$$
By [ABPR, Lemma 3.1](https://arxiv.org/pdf/2611.41086#page=5),
$$
 I(v)=\int_0^1 t^\gamma(1-t)^{-m}
        \mathbf1_{\{At^2/(1-t)+bt<v\}}\,dt
 \quad\text{is smooth with } I^{(m)}(v)\ge0\ \text{for }v>0 .
$$
Because $E$ has compact support in $(1,\infty)$, the integral in question equals
$$
 \int_0^\infty (-1)^{m-1}\psi^{(m-1)}(1+v) I'(v)\,dv
    =\int_0^\infty\psi(1+v)I^{(m)}(v)\,dv\ge0 .
$$
This proves the assertion. The use of a shell *outside* the unit sphere keeps the kernel on the positive half-line.

## 3. Endpoints

In (3), a pair whose unperturbed Gram change is strictly negative for $X=P$, or strictly positive for $X=Q$, keeps that sign for all small perturbations. Every unperturbed zero change makes a contribution tending to zero by (4), even at a limiting antipodal or coincident pair. Subtract the two identities, cancel their initial values, and let $\varepsilon\downarrow0$ for fixed $\psi$. By (2) and dominated convergence,
$$
 \int_{\mathbb R^n}\psi(|z|^2)\prod_i\mathbf1_{\langle p_i,z\rangle\ge s_i}\,dz
 \le
 \int_{\mathbb R^n}\psi(|z|^2)\prod_i\mathbf1_{\langle q_i,z\rangle\ge s_i}\,dz
$$
with the original thresholds. Take $\psi$ of integral one supported in $(1,1+\delta)$ and let $\delta\downarrow0$. Polar integration gives one half the desired surface measures on both sides: the angular integrals are continuous at radius one since boundaries are null. This proves the theorem. $\square$
