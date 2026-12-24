# Polynomially large deficiencies of entire functions of any order above one half

Research draft. Put $M(r,g)=\max_{|z|=r}|g(z)|$ and use the usual Nevanlinna characteristic $T(r,g)$. For an entire target $a$ of smaller characteristic than $f$ in the sense $T(r,a)=o(T(r,f))$, write
$$
 \delta(a,f)=\liminf_{r\to\infty}
 \frac{1}{2\pi T(r,f)}
 \int_0^{2\pi}\log^+\frac{1}{|f(re^{i\theta})-a(re^{i\theta})|}\,d\theta .
$$
This equals $1-\limsup N(r,0;f-a)/T(r,f)$ by the first main theorem when $f\not\equiv a$.

**Theorem.** There is an absolute finite $A>0$ with the following property. For every $\rho>1/2$ and every sequence of distinct complex numbers $a_k$, $k\ge1$, there is an entire function $f$ with
$$
 T(r,f)\asymp r^\rho,\qquad \log M(r,f)=O(r^\rho),\qquad
 \delta(a_k,f)\ge c k^{-A}\quad(k\ge1)
 \tag{1}
$$
for some $c>0$. In fact one may take distinct entire functions $a_k$ with $\log^+ M(r,a_k)=o(r^\rho)$, separately for each $k$.

In particular the answer to [Eremenko (1992), question (1.5), §1](https://arxiv.org/pdf/math/9207214#page=2) is **negative**: for a single entire function of finite order the sum over finite deficient values of
$$
 \big(\log(1/\delta(a,f))\big)^{-1-\epsilon}
$$
can diverge for **every** $\epsilon>0$. Indeed, take constant targets in (1); the terms for them are bounded below by a positive multiple of $(\log(k+1))^{-1-\epsilon}$, and no deficiency at a finite value can be one because there are other positive finite deficiencies.

The same example gives $\sum_a\delta(a,f)^{1/A}=\infty$ by comparison with the harmonic series. This also answers the power-summability question recorded alongside the logarithmic one in [Drasin's 1994 ICM survey, p. 831](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1994.2/ICM1994.2.ocr.pdf#page=127).

Eremenko already disproved Arakelyan's original conjecture by a self-similar construction with an exponential lower bound. [Russakovskii (1996), Theorem 2 and remark on p. 440](https://doi.org/10.1215/ijm/1255986017), used $\bar\partial$ approximation for moving targets and noted how to obtain the exponential bound there. The change here is geometric: at each generation there are **two independent copies of the full projection**, so one exponential cost in depth buys exponentially many different labels. We prove the entire-function assertion directly. We also give the annular version in [Eremenko (2008), Problem 3](https://www.math.purdue.edu/~eremenko/dvi/potvd.pdf#page=2). This does not determine the optimal power or match the Lewis–Wu bound.

## 1. The repeated projection

Write $Q=(0,1)^2$ with coordinates $(X,Y)$ and mark $J=[0.2,0.8]$ on its horizontal axis. Use $b=64$ and the similarities
$$
 S_{i,l}(X,Y)=
 \left(0.2+\frac{0.6l-0.2+X}{b},\
       0.73+0.06(2i+(l\bmod 2))+\frac{Y}{b}\right),
 \qquad i=0,1,\quad 0\le l<b .
$$
Their closed child squares are strictly inside $Q$ and pairwise disjoint. In the same horizontal band the first coordinates are at least $1.2/b$ apart for the left endpoints of different squares; different bands are separated vertically. For **either** prescribed $i$, the horizontal images of $J$ partition $J$ into $b$ equal cells up to shared endpoints.

Let $B_t$ be the disk of radius $t$ centered at $(0.5,0.36)$. The disk $\overline B_{0.34}$ lies in $Q$, below all children. For a word
$$
 w=((i_1,l_1),\ldots,(i_n,l_n))
$$
write $S_w$ for the composition with the first symbol outermost, and $|w|=n$; include the empty word giving the identity. The disks $S_w\overline B_{0.34}$ are pairwise disjoint over **all** words. Label a word by its binary string $(i_1,\ldots,i_n)$, ignoring the $l$'s. Assign indices $2^n\le k<2^{n+1}$ bijectively to the strings of length $n$.

For each fixed label of length $n$ and every $X\in J$ there is a corresponding word $w$ such that the vertical section at $X$ of $S_w B_{0.305}$ contains an interval of length $0.02\,b^{-n}$. In fact choose successive cells so that the normalized horizontal coordinate remains in $J$. Then in the last square every point with $|Y-0.36|\le0.01$ is in $B_{0.305}$, since $0.3^2+0.01^2<0.305^2$.

## 2. Uniform harmonic access and negative disks

There are constants $c_0>0$ and $0<\gamma<1$, independent of the cutoff depth $N\ge0$, and continuous subharmonic functions $H_N$ on $Q$ satisfying:

* They are bounded in absolute value by a common constant, with boundary data a fixed nonzero continuous bump $0\le\varphi\le1$ supported on the middle third of the bottom edge and zero elsewhere.
* Their negative sets are exactly the disks $S_w B_{0.32}$ for $|w|\le N$.
* For each such $w$ of length $n$,
$$
 \begin{aligned}
 H_N(S_w z)&\le -c_0\gamma^n &&(z\in B_{0.31}),\\
 H_N(S_w z)&\ge c_0\gamma^n &&(z\in\overline B_{0.335}\setminus B_{0.33}).
 \end{aligned}
 \tag{2}
$$

To prove this, first solve the harmonic Dirichlet problem in $Q$ with the closed disks $S_w\overline B_{0.32}$ for $|w|\le N$ removed. Take data $\varphi$ on the outside and zero on all the disks. These are regular finite domains; denote the solution there by $H_N$. It lies strictly between zero and one. Fix $p=(0.06,0.5)$. Its value at $p$ is bounded below uniformly by comparison with the positive solution on $Q$ with the root disk and all closed first-generation squares removed, again taking zero data on the new boundaries.

The needed Harnack comparison uses only **one fixed domain**. From $Q$ remove the closed root disk of radius $0.32$, the corresponding first-generation closed disks, and all closed second-generation squares. These are finitely many disjoint compact disks or squares strictly inside $Q$, so the remaining open set is connected and contains the compact set consisting of $p$, the circle $\partial B_{0.34}$ and every $S_{i,l}p$. On this domain $H_N\circ S_w$ is positive harmonic for each $|w|\le N$: the removed obstacles cover every possible descendant disk, and all other disks miss the open word square. Harnack's inequality along finitely many chains gives
$$
 \min_{\partial B_{0.34}} H_N\circ S_w \ge c_1\gamma^n
$$
for absolute constants, by following the points $S_w p$ down the successive generations.

Compare in the normalized annulus between radii $0.32$ and $0.34$ with the harmonic function
$$
 c_1\gamma^n\frac{\log(t/0.32)}{\log(0.34/0.32)},\qquad
 t=|z-(0.5,0.36)|.
$$
This gives the required positive collar bound and a lower bound $c_2\gamma^n$ on the outward radial derivative at $0.32$ from the outside. Fill each disk with the function
$$
 H_N(S_w z)=c_3\gamma^n(t^2-0.32^2),
$$
where $c_3>0$ is fixed with $2(0.32)c_3<c_2$. The inner derivative is smaller than the outer derivative, so the boundary contribution to the distributional Laplacian is nonnegative; both derivatives scale by the same factor in the physical square. The function inside is subharmonic as well. This proves (2) after reducing $c_0$.

One may also take $N=\infty$ by a decreasing limit. On the old disks the fillings do not change, on new disks they replace nonnegative values, and in the remaining region comparison gives monotonicity. Uniform boundedness gives a subharmonic limit, negative precisely in the listed open disks and with the same estimates (2).

## 3. Gluing onto the plane

Fix $\rho>1/2$, put $\alpha=\pi/(2\rho)<\pi$, and take as a base function, in log coordinates $z=e^{x+iy}$, $-\pi<y\le\pi$,
$$
 V_0(z)=
 \begin{cases}
 e^{\rho x}\cos(\rho y)& |y|<\alpha,\\
 0& \text{otherwise}.
 \end{cases}
$$
It is subharmonic: harmonic in the sector, pasted to zero with a positive normal derivative jump, and extended by zero at the origin by removability. Choose $s>0$ smaller than $\min(1,\alpha,\pi-\alpha)/4$ and set $P=0.6s$. Insert copies of $Q$ by the maps
$$
 Z_j(X,Y)=
 \exp\!\big(jP+sX+\mathrm i(-1)^j(\alpha+s(Y-0.01))\big).
 \tag{3}
$$
Here $j$ runs through integers as specified below. These closed squares in log coordinates are disjoint: on each side $2P>s$, and the two sides are in disjoint angular bands. Their marked $x$-intervals $jP+sJ$ cover the horizontal axis without gaps for $j\in\mathbb Z$ and a tail for $j\ge1$.

For a choice of depths $N_j$ in the copies put
$$
 W_j(Z_j(X,Y))=\beta e^{\rho jP} H_{N_j}(X,Y)
$$
with fixed $0<\beta<\sin(0.01\rho s)$. The maps are conformal or anticonformal; $W_j$ is subharmonic and its boundary values do not exceed $V_0$, since the bottom edge is in the positive sector. All disks through normalized radius $0.34$ in (2) and their descendants lie strictly where $V_0=0$, as their $Y$ coordinate is at least $0.02$.

Keep $V_0$ outside the copies. In each copy take $\max(V_0,W_j)$ but use $W_j$ itself on all the images of $S_w B_{0.335}$, $|w|\le N_j$. This pasting is subharmonic: the prescriptions agree near each disk seam by the positive collar, and at the outer boundaries use the ordinary subharmonic pasting lemma. For infinite depth, equivalently take the decreasing limit of these prescriptions, since on the new disks $V_0=0$. Call the result $V$. In particular
$$
 |V(z)|\le C_\rho |z|^\rho.
 \tag{4}
$$

For the **annular assertion**, take all integer $j$ and infinite depth, restricting to $1<|z|<2$ (only finitely many copies meet a fixed compact range of log radii). For each label $k$ take the union $D_k$ of its negative disks in these copies, intersected with this annulus. Each is a union of components of $\{V<0\}$ there, and they are mutually disjoint. For every $1<r<2$ use a marked interval containing $\log r$. The projection property and (2) give
$$
 \int_{\theta:\,re^{i\theta}\in D_k} V(re^{i\theta})\,d\theta
 \le -c_\rho(\gamma/b)^n\le -c_\rho k^{-A},
 \qquad A=\log_2(b/\gamma),\quad 2^n\le k<2^{n+1}.
 \tag{5}
$$
Indeed the contributing angular length is at least $0.02s b^{-n}$ and $e^{\rho jP}\ge e^{-\rho s}r^\rho$ in that copy. This also works at shared endpoints of marked intervals. The restriction is bounded by (4).

## 4. Entire functions by weighted approximation

For this part use $j\ge1$ and finite depths $N_j$ tending to infinity sufficiently slowly. We may omit finitely many initial squares. Write $E_j=e^{\rho jP}$ and $c_*=\beta c_0$. In each disk copy use a smooth cutoff in normalized coordinates, identically one on $B_{0.33}$, supported in $B_{0.335}$ and taking values in $[0,1]$. On the disk with label $k$ at word $w$ set $g(z)$ equal to the cutoff evaluated at $(Z_j\circ S_w)^{-1}(z)$ times $a_k(z)$, with $g=0$ off these supports. This is a smooth function since the supports are disjoint and locally finite.

On the cutoff transition $V\ge c_*\gamma^n E_j$ by (2), and $\bar\partial$ differentiates only the cutoff. The Dirichlet energy of the cutoff is unchanged by the conformal or anticonformal coordinate changes. The contribution of one disk to $\int|\bar\partial g|^2 e^{-V}\,dA$ is thus bounded by
$$
 C M(e^{jP+s},a_k)^2\exp(-c_*\gamma^n E_j).
$$
For each fixed depth $N$ and all sufficiently large $j$ we may impose simultaneously
$$
 2\log^+ M(e^{jP+s},a_k)\le \tfrac12 c_*\gamma^N E_j
 \quad(k<2^{N+1}),\qquad
 C\sum_{n=0}^N (2b)^n e^{-c_*\gamma^N E_j/2}\le2^{-j}.
$$
This follows from the individual minimal-type assumptions. Choose strictly increasing starting indices for successive depths satisfying these requirements thereafter, and use depth $N$ up to the next starting index. This ensures
$$
 \int_{\mathbb C}|\bar\partial g|^2 e^{-V}\,dA<\infty,\qquad
 \log^+|g(z)|\le C_\rho(1+|z|^\rho).
$$

By [Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 4.4.2, (4.4.5)](https://www.math.ens.psl.eu/~benoist/refs/Hormander.pdf#page=103), or directly by the one-variable estimate with strictly subharmonic weight $V+2\log(1+|z|^2)$, solve $\bar\partial u=\bar\partial g$ with
$$
 \int_{\mathbb C} |u|^2 e^{-V}(1+|z|^2)^{-2}\,dA<\infty .
 \tag{6}
$$
For the latter formulation the smooth weight term has complex Hessian $2(1+|z|^2)^{-2}$, so its inverse cancels the polynomial weight on the right-hand side. Mollification and a local weak limit give the same estimate for subharmonic $V$. Then $f=g-u$ has an entire representative. By the unit-disk mean inequality for $|f|^2$, (4), (6) and the pointwise bound on $g$, $\log^+ M(r,f)=O(r^\rho)$.

Fix any label $k$ of length $n$. For **every** sufficiently large $r$ choose $j$ with $\log r\in jP+sJ$; then $N_j\ge n$. As before there is an angular interval of length at least $0.02s b^{-n}$ on which $z=re^{i\theta}$ lies in the image of $S_w B_{0.305}$ for a word with this label. For fixed $n$ and large $r$ the whole unit disk about each such $z$ is inside the corresponding image of $S_w B_{0.31}$: in normalized coordinates the change is at most $2b^n/(sr)$ by the local logarithm. There $g=a_k$ and $u=a_k-f$ is holomorphic, while $V\le -c_*\gamma^n e^{-\rho s}r^\rho$. Hence by (6) and the unit-disk mean inequality
$$
 |f(z)-a_k(z)|^2\le C(1+r)^4\exp(-c_*\gamma^n e^{-\rho s}r^\rho).
$$
Consequently, for each fixed $k$ and all sufficiently large radii,
$$
 \frac{1}{2\pi}\int_0^{2\pi}
 \log^+\frac{1}{|f(re^{i\theta})-a_k(re^{i\theta})|}\,d\theta
 \ge c_\rho (\gamma/b)^n r^\rho .
 \tag{7}
$$
Only the starting radius may depend on $k$.

Since the targets are distinct, $f-a_k\not\equiv0$ for at least one $k$. Applying the first main theorem to that difference gives $T(r,f)\ge c' r^\rho$ for all large $r$, since $T(r,a_k)=o(r^\rho)$. In particular $f$ is not identically equal to any of the targets. The upper growth estimate and (7) now yield (1), with the same absolute $A$ as in (5). No exclusion of other deficient values is asserted.
