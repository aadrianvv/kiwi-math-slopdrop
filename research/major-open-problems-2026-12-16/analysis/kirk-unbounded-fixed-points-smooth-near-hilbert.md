# Unbounded fixed-point sets in smooth, quadratically curved near-Hilbert norms

## Statement and priority

[Kirk, *Metric fixed point theory: a brief retrospective*, 2015, Question XV](https://doi.org/10.1186/s13663-015-0464-5) reiterates the question whether an unbounded closed convex set can have the fixed point property for nonexpansive maps. [Japón–Laguna-Ricart, *An unbounded convex set with the fixed point property for nonexpansive mappings*, arXiv:2610.14868v1, October 2026](https://arxiv.org/pdf/2610.14868), Theorem 1.1, answers it affirmatively in a renormed Hilbert space. Their norm is a nonsmooth maximum; their positive affine slice and distance-localization mechanism are the antecedents of the construction here. The new assertion is that the example survives arbitrarily small, globally uniformly curved smooth perturbations of the Hilbert norm. This is not a second solution of the unqualified original question. Targeted searches found no smooth or quadratically uniformly convex-and-smooth unbounded example.

**Theorem.** For every $\eta>0$, $X=\mathbb R\oplus\ell^2$ has an equivalent norm $N$ which is $C^\infty$ off the origin, with Banach–Mazur distortion from its Hilbert norm less than $1+\eta$, and whose squared norm has uniformly positive and uniformly bounded Hessian:
$$
 (1-\delta)\|h\|_2^2 \ \le\ 
       D^2\bigl(\tfrac12 N^2\bigr)(z)[h,h]
      \ \le\ (1+\delta)\|h\|_2^2 \qquad(z\ne0)
$$
for any prescribed $0<\delta<1$ (in addition to the distortion requirement). In particular this is simultaneously quadratically uniformly convex and quadratically uniformly smooth. The space contains an unbounded nonempty closed convex subset with the fixed point property for all nonexpansive self-maps. Under the exact Hilbert norm, no such set exists by [Ray 1980](https://doi.org/10.1090/S0002-9947-1980-0558189-3).

## 1. A smooth sign tilt with uniform first and second derivatives

Write $H=\ell^2(\mathbb N;\mathbb R)$. For $x\ne0$ let $r=\|x\|_2$, $u=x/r$, $a_i=u_i^2$ and $s_n=\sum_{i\le n}a_i$, with $s_0=0$. Fix a smooth nondecreasing cut-off $\chi$ which is zero up to $1/4$ and one from $3/4$ onward. Define
$$
 \begin{split}
 w_n(x)&=\chi(s_n)-\chi(s_{n-1}),\\
 H_0(x)&=\sum_{n\ge1} w_n(x)\,
              S_n(u),\qquad
 S_n(u)=\sum_{i\le n}u_i\sqrt{u_i^2+n^{-2}}.
 \end{split}
$$
The nonnegative weights sum to one. At each nonzero $x$, there is an $n_0$ with $s_{n_0}>3/4$, which remains true in a neighborhood. All weights above $n_0$ vanish on this neighborhood. This is thus a locally finite smooth, odd, degree-zero (for positive scales) function. It has $|H_0|\le2$ because $|S_n(u)|\le1+n^{-1}\sqrt n$ on the unit sphere. If $x\ge0$ coordinatewise then
$$
 H_0(x)\ge 1/4:
 \quad w_n(x)>0 \ \Longrightarrow\ s_n>1/4,\qquad S_n(u)\ge s_n.
$$

Here are uniform derivative details. Differentiating the normalization $x\mapsto u$ gives $\|Du[h]\|\le\|h\|/r$ and $\|D^2u[h,k]\|\le C\|h\|\|k\|/r^2$. From $a_i=u_i^2$ and Cauchy–Schwarz,
$$
 \sum_i|Da_i[h]|\le C\|h\|/r,\qquad
 \sum_i|D^2a_i[h,k]|\le C\|h\|\|k\|/r^2 . \tag{1}
$$
These are sums for common directions $h,k$, not sums of each coordinate's derivative norm. Use $Ds_n-Ds_{n-1}=Da_n$, and likewise at order two. Differentiating $w_n$ once gives the difference of $\chi'(s_n)Ds_n$ and $\chi'(s_{n-1})Ds_{n-1}$. In its telescoping split, the coefficient difference is bounded by $\|\chi''\|_\infty a_n$ and the derivative difference is $Da_n$. At order two split similarly the differences of $\chi''(s_n)Ds_n[h]Ds_n[k]$ and $\chi'(s_n)D^2s_n[h,k]$: the coefficient differences are bounded by $C a_n$, and the derivative differences involve $Da_n$ times a uniformly bounded $Ds_j$, or $D^2a_n$. Since $\sum a_n=1$, (1) proves the same two summed derivative bounds for the $w_n$.
For $\varphi_\kappa(t)=t\sqrt{t^2+\kappa^2}$, $|\varphi'_\kappa(t)|\le2\sqrt{t^2+\kappa^2}$ and $|\varphi''_\kappa(t)|\le3$. Thus the finite $S_n$ on the unit sphere have uniform value, gradient and Hessian bounds (here $n(n^{-1})^2\le1$). Apply the product rule to the locally finite sum and use the normalized-map derivatives to obtain
$$
 |DH_0(x)[h]|\le C\|h\|/r,\qquad
 |D^2H_0(x)[h,k]|\le C\|h\|\|k\|/r^2. \tag{2}
$$

## 2. The norm and the escaping comparison

For $z=(s,x)$ let $R=(s^2+\|x\|^2)^{1/2}$. Take a smooth scalar cut-off $\chi_0$ which is zero up to $1/4$ and one from $3/4$ onward. Define
$$
 P(s,x)=sR\,H_0(x)\,\chi_0(\|x\|^2/R^2),\qquad
 N(s,x)^2=R^2+\varepsilon P(s,x),
$$
with the tilt defined as zero when $x=0$ and at the origin. The tilt is even, two-homogeneous and smooth off the origin, including near $x=0,\ s\ne0$ where the cut-off makes it identically zero. Whenever its derivatives can be nonzero one has $\|x\|\ge R/2$. Hence (2) and the product rule give $|P|\le CR^2$, $\|DP\|\le CR$ and $\|D^2P\|\le C$ uniformly off the origin. In particular $N^2$ is $C^1$ at the origin with zero derivative. For $\varepsilon>0$ sufficiently small its Hessian differs from $2I$ by at most $C\varepsilon$, and $N^2$ is convex globally, including on lines crossing the origin by continuity of the first derivative. Its positive, even, two-homogeneous convex sublevel gauge is the norm $N$. These inequalities prove the claimed arbitrary distortion and Hessian bounds. The lower Hessian bound gives a squared midpoint deficit at least a constant times $\|z-z'\|_2^2$; the upper bound gives a squared symmetric midpoint increment at most a constant times $\|h\|_2^2$. Together with equivalence of the norms, these imply the usual quadratic moduli of convexity and smoothness.

Use the exact Japón–Laguna-Ricart slice
$$
 C=\{(s,x): s\ge0,\ x\ge0,\ s+\langle w,x\rangle=1\},
 \qquad w_i=2^{-i},\qquad p=(1,0).
$$
It is nonempty, closed and convex, and contains $(0,2^ie_i)$. Fix $y=(b,v)\in C\setminus\{p\}$. Then $1-b=\langle w,v\rangle>0$. For any escaping sequence $z_j=(s_j,x_j)\in C$, we have $0\le s_j\le1$, $r_j=\|x_j\|\to\infty$, and $x_j/r_j\rightharpoonup0$ because all coordinates are separately bounded by $x_{j,i}\le1/w_i$ and the normalized vectors are bounded in $\ell^2$.

At $Z_j=z_j-p=(s_j-1,x_j)$, the cut-off in $P$ is identically one in a neighborhood for large $j$. With $s=s_j-1$ there,
$$
 \partial_s (N^2)(s,x_j)=2s+\varepsilon(R+s^2/R)H_0(x_j).
$$
Since $R/N\to1$ and $H_0(x_j)\ge1/4$, we obtain $\liminf_j\partial_s N(Z_j)\ge \varepsilon/8$. Also for each fixed $v\in H$,
$$
 D_xN(Z_j)[v]=\frac{\langle x_j,v\rangle}{N(Z_j)}
                          +O\!\left(\frac{\varepsilon\|v\|}{r_j}\right)
                    \longrightarrow0,
$$
by (2) and bounded $s$. The Hessian of $N$ at a nonzero point is $O(1/R)$, by the bounds for $N^2$ and differentiating the square root. Consequently Taylor's formula along $Z_j+\theta(p-y)$, all at Hilbert scale $\asymp r_j$, gives
$$
 \liminf_{j\to\infty}\bigl(N(z_j-y)-N(z_j-p)\bigr)
 \ \ge\ \frac{\varepsilon(1-b)}8>0 . \tag{3}
$$
In particular the set $\{z\in C:N(z-y)\le N(z-p)\}$ is bounded, for each fixed $y\ne p$.

## 3. Fixed points

This is the localization criterion of [Kirk–Ray, Studia Math. 64 (1979), Theorem 2.1](https://doi.org/10.4064/sm-64-2-127-138), used also by Japón–Laguna-Ricart. Here a short direct proof suffices. Given a nonexpansive $T:C\to C$, assume $Tp\ne p$ and put $y=Tp$. For $t\in(0,1)$ the contraction $tT+(1-t)p$ on $C$ has a fixed point $x_t$ and
$$
 N(x_t-y)\le t N(x_t-p)+(1-t)N(p-y).
$$
Thus $x_t$ either lies in the bounded localization set from (3) or satisfies $N(x_t-p)<N(p-y)$. In particular $(x_t)$ is bounded and $N(Tx_t-x_t)=(1-t)N(x_t-p)/t\to0$ as $t\uparrow1$. Take a sequence $t_j\uparrow1$ and minimize $\limsup_j N(x_{t_j}-u)^2$ over $u\in C$. This convex continuous coercive function is weakly lower semicontinuous, so it attains its minimum by reflexivity and weak closedness. The uniform quadratic midpoint deficit inherited from $N^2$ makes the minimizer unique. Nonexpansiveness and $N(Tx_{t_j}-x_{t_j})\to0$ make its value no larger at $Tu$ than at $u$, so $Tu=u$. This proves the fixed point property on the unbounded set.
