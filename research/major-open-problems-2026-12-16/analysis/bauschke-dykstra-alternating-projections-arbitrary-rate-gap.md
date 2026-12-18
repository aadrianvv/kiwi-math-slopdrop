# Dykstra can be arbitrarily faster than alternating projections to the same metric projection

**Source and result.** The last question of §5, p. 12 of Bauschke–Burachik–Herman–Kaya, [*On Dykstra’s algorithm: finite convergence, stalling, and the method of alternating projections*](https://arxiv.org/pdf/2001.06747#page=12), 2020 ([journal version](https://doi.org/10.1007/s11590-020-01600-4)), asks whether the method of alternating projections (MAP) is never slower than Dykstra when both produce the same limit. It can be exponentially slower. In \(\mathbb R^3\) we realize every prescribed pair \(0<r_D<r_M<1\) as the two exact error ratios per cycle, eventually, for compact full-dimensional polyhedra whose interiors intersect. Both algorithms converge to the metric projection of the same starting point onto the same intersection. Neither is given an extra projection or a different ordering.

The line-square case and stalling in the posed paper and the same-target examples in Bauschke–Borwein’s [1994 §5](https://cmps-people.ok.ubc.ca/bauschke/Research/02.pdf#page=20) have the opposite comparison. The standard distinction weak versus strong, or merely linear convergence for both methods, does not settle an exact rate comparison. The Stanford slides occasionally surfaced by searches under this question display a reflection recurrence (Douglas–Rachford), [not](https://web.stanford.edu/class/ee364b/lectures/monotone_split_slides.pdf#page=12) the two-correction recurrence (4) in the posed paper. Targeted searches for a direct resolution of the comparison found no matching result inspected.

### 1. Numerical witness and common indexing

Write \(e=(0,0,1)\). Take the two compact polyhedra
\[
A=\{x_3\le0\}\cap[-4,4]^3,\qquad
B=\operatorname{cone}\{u=(1,0,1),\,v=(3,1,1),\,w=(-1,0,-1/4)\}\cap[-4,4]^3,
\qquad z=(1,-3,0).
\]
The \(B\)-iterates after \(n\) completed \(A\)-then-\(B\) cycles are
\[
 b^{D}_n=2^{-n}u,\qquad
 b^{M}_1=u/2,\quad
 b^{M}_n=\frac{3}{22}(10/11)^{n-2}v\quad(n\ge2).
\]
Thus the exact ratios are \(1/2\) and \(10/11\), respectively. In particular the ratio of the MAP error norm to the Dykstra error norm grows exponentially. The same rates hold on the \(A\)-shadows (with a one-index shift) and for the distances of the \(B\)-shadows to feasibility.

In the notation of the source’s (4), Dykstra starts \(b_0=z,\ p_0=q_0=0\) and performs
\[
 a_n=P_A(b_{n-1}+p_{n-1}),\quad p_n=b_{n-1}+p_{n-1}-a_n,\quad
 b_n=P_B(a_n+q_{n-1}),\quad q_n=a_n+q_{n-1}-b_n.
\]
MAP uses the same updates with both corrections set to zero, so its \(b^M_n\) is the source’s \(c_{2n}\).

### 2. Construction and exact projections

For general rates put \(U=r_D/(1-r_D)\) and \(V=r_M/(1-r_M)\), so \(0<U<V\). Choose independent horizontal vectors \(h_1,h_2\in\mathbb R^2\) of squared norms \(U,V\), with dot product \(D>0\) sufficiently close to \(\sqrt{UV}\) that
\[
 D(1+D)>U(1+V).
 \tag{1}
\]
This is possible because the excess at \(\sqrt{UV}\) equals \(\sqrt{UV}-U>0\). Also \(D<V\). Define
\[
 u=(h_1,1),\qquad v=(h_2,1),\qquad w=(-h_1,-\delta),\qquad
 0<\delta<\min(1,U/D,D/V),
\]
and take \(z=(a,0)\) with \(a\cdot h_1=1,\ a\cdot h_2=0\). In this section, first use the untruncated halfspace \(A=\{x_3\le0\}\) and cone \(B=\operatorname{cone}(u,v,w)\). The elementary projection test is: \(c g\), for \(c>0\) and \(g\) one of the three generators, is the projection of an input \(x\) onto \(B\) if the residual \(x-cg\) has zero dot product with \(g\) and nonpositive dot products with the other two generators. Indeed this is precisely the nearest-point variational condition on the whole cone.

**Dykstra.** Let \(t_n=\sum_{j=1}^n (b_j)_3\) and \(t_0=0\). If the previous \(B\)-iterates are on the positive \(u\)-ray, the \(A\)-correction is \(p_n=t_{n-1}e\); this follows directly by projection onto the halfspace, since every incoming height is nonnegative, including the initial height zero. Also \(b_{n-1}+p_{n-1}+q_{n-1}=z\) by telescoping the two correction updates. Therefore the input to \(P_B\) is
\[
a_n+q_{n-1}=z-t_{n-1}e.
\]
This includes the first cycle; the ray test closes the induction. For \(0\le t<1\) put \(c=(1-t)/(1+U)>0\) and \(R=z-te-cu\). Then
\[
 R\cdot u=0,\quad R\cdot v=-t-c(1+D)<0,\quad
 R\cdot w=-1+cU+\delta(t+c)<0.
\]
For the last inequality, \(cU+\delta(t+c)=(1-t)(U+\delta)/(1+U)+t\delta<1\). Thus \(b^D_n=c_nu\) with \(c_n=(1-t_{n-1})/(1+U)\), and
\[
1-t_n=r_D(1-t_{n-1}),\qquad b^D_n=\frac{r_D^{\,n-1}}{1+U}u.
\tag{2}
\]

**MAP.** The first \(B\)-projection is the same, \(b_1^M=u/(1+U)\). For input \(x=\lambda(h_1,0)\), \(\lambda>0\), put \(c=\lambda D/(1+V)\). The residual for \(cv\) is orthogonal to \(v\), and its other dot products, divided by \(\lambda\), are
\[
 U-\frac{D(1+D)}{1+V}<0,\qquad
 -U+\frac{D^2+\delta D}{1+V}<0.
\]
The first is (1); the second follows from \(D^2\le UV\) and \(\delta D<U\). Hence MAP switches to the \(v\)-ray on its second cycle. For subsequent input \(x=\lambda(h_2,0)\), the projection coefficient onto \(v\) is \(c=r_M\lambda\), and the residual dot products with \(u,w\), divided by \(\lambda\), are
\[
 \frac{D-V}{1+V}<0,\qquad \frac{-D+\delta V}{1+V}<0.
\]
It stays on that ray and
\[
 b_n^M=\frac{D}{(1+U)(1+V)}r_M^{\,n-2}v,\qquad n\ge2.
 \tag{3}
\]
Every \(A\)-shadow used in these calculations is just the horizontal projection of the preceding \(B\)-shadow, except that the first is \(z\). Equations (2)–(3) show both sequences have limit \(0\).

### 3. Feasibility, metric projection, and compactness

The vectors \(u,v,w\) are independent since \(h_1,h_2\) are independent and \(\delta<1\); the cone is closed and has interior. Positive combinations with \(c_1+c_2<\delta c_3\) of \(u,v,w\) are in the interiors of both sets. On the other hand, feasibility of \(x=c_1u+c_2v+c_3w\), \(c_i\ge0\), implies \(c_1+c_2\le\delta c_3\), and thus
\[
  z\cdot x=c_1-c_3\le(\delta-1)c_3\le0.
\]
Consequently \(P_{A\cap B}z=0\), without needing to infer the metric projection from convergence of the algorithm.

Finally, intersect both sets with a common closed cube containing \(0\) and every displayed projection in its interior. This changes no computed projection, since each untruncated minimizer is still available in the smaller set. The outputs are bounded by (2)–(3), including the horizontal \(A\)-shadows, and we may take any cube whose radius exceeds \(|z|+1\): the Dykstra \(B\)-inputs are \(z-te\) with \(0\le t<1\), and MAP iterates cannot increase their norm when both sets contain \(0\). Positive scaling of a common interior point ensures the truncated sets still have a common interior point. The explicit cube in §1 has radius \(4\); its choice also follows directly from the displayed numerical iterates. This proves the arbitrary rate claim with compact polyhedra in actual intersection, not just subspaces or a limiting infeasible problem.

For the feasibility-distance statement, distance to the untruncated intersection cone scales linearly on each ray. Its projection also lies inside the same cube by nonexpansiveness from the feasible point zero, so truncation preserves these distances.
