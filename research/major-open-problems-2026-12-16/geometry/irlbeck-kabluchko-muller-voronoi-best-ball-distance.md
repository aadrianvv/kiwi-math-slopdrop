# The exact closest-ball distance of a high-dimensional Poisson–Voronoi cell

Research companion, 19 December 2026. This is separate from the minimum-width analysis but part of the same Irlbeck–Kabluchko–Müller project. [IKM, Appendix A, arXiv:2506.02607v1](https://arxiv.org/html/2506.02607v1#A1) proves a lower bound of \(1/8-o(1)\) in unit-radius normalization for the Hausdorff distance to any ball. The exact limiting distance is \(1/4\). In addition, allowing the ball center to vary cannot yield a macroscopically shifted near-minimizer. The intensity normalization below follows the dilation in their §3.

**Theorem.** Let \(K_d\) be the Palm typical cell of a homogeneous Poisson–Voronoi tessellation in \(\mathbb R^d\), with nucleus at \(0\) and intensity \(\lambda_d>0\). Set \(R_d=(\lambda_d\kappa_d)^{-1/d}\), where \(\kappa_d\) is the Euclidean unit-ball volume. With probability tending to one,
\[
 \left|R_d^{-1}\min_{c\in\mathbb R^d,\ r\ge0}d_H(K_d,B(c,r))-\frac14\right|
 \le C\frac{\log d}{d}.
\]
On the same event every minimizing ball satisfies
\[
 |c|/R_d\le C\sqrt{\log d/d},\qquad |r/R_d-3/4|\le C\log d/d .
\]
In fact any random ball whose error exceeds the minimum by \(o_{\mathbb P}(R_d)\) has \(|c|/R_d\to0\) and \(r/R_d\to3/4\) in probability. By [IKM, Theorem 1](https://arxiv.org/html/2506.02607v1#Thmtheorem1), the distance divided by the cell's diameter tends to \(1/8\).

**Proof.** Scale to \(\lambda_d\kappa_d=1\) and use the Palm construction: \(K=K_d\) is the intersection of the nucleus bisector halfspaces \(\{x:x\cdot z\le |z|^2/2\}\) over the other Poisson points \(z\). Write \(h\) for its support function. For a center \(c\), let \(m(c)=\min_{|u|=1}[h(u)-c\cdot u]\) and \(M(c)=\max_{|u|=1}[h(u)-c\cdot u]\). The support-function expression for Hausdorff distance gives
\[
 d_H(K,B(c,r))=\max\{M(c)-r,\ r-m(c)\}\ge \tfrac12[M(c)-m(c)].
 \tag{1}
\]
Balls are closed; a radius-zero ball is allowed. The minimum exists: distance is continuous in \((c,r)\), and a sublevel at \(E\) implies \(B(c,r)\subset K+EB(0,1)\), hence \(|c|+r\le \max_{x\in K}|x|+E\).

Take \(s=8\log d/d\), and assume \(d\) large so \(0<s<1/4\). With high probability,
\[
 \tfrac12(1-s)B(0,1)\ \subset K\ \subset (1+s)B(0,1). \tag{2}
\]
Indeed the probability of a Poisson point with norm below \(1-s\) is at most \((1-s)^d\). For the second inclusion, if some \((1+s)u\in K\), the ball \(B((1+s)u,1+s)\) is empty. A \(1/d\)-net on the unit sphere has cardinal at most \((1+2d)^d\), by a disjoint-ball volume argument; one of its directions then has the associated concentric-radius-\((1+s/2)\) exclusion ball empty, by the triangle inequality. The union bound is \((1+2d)^d\exp[-(1+s/2)^d]=o(1)\). If \(K\) reached a greater radius it would contain a point at radius \(1+s\) by convexity. From (2), the fixed ball of radius \(3/4\) about \(0\) has error at most \(1/4+s\).

Next order the \(d^2\) nearest nuclei by distance and denote their unit directions by \(U_1,\ldots,U_{d^2}\). The radii are all at most \(1+s\) with high probability by the Poisson count of mean \((1+s)^d\). Their angles are independent uniform marks, so \(\mathbb E|\overline U|^2=1/d^2\) and thus \(|\overline U|\le s\) with high probability. The bisector inequalities give \(h(U_i)\le (1+s)/2\) for each mark. Averaging proves on this event the simultaneous bound
\[
 m(c)\le\tfrac12(1+s)+s|c|\qquad(c\in\mathbb R^d).
 \tag{3}
\]

Finally, the normalized spherical measure of directions \(u\) with \((1-s)u\notin K\) has expectation at most \((1-s)^d\): for a fixed \(u\) this failure is exactly nonemptiness of the Poisson ball centered at \((1-s)u\) with radius \(1-s\). All angular caps of projection threshold \(a=\sqrt{s}\) have mass at least
\[
 c_0d^{-1/2}(1-s)^{(d-3)/2};
\]
this follows by integrating the sphere-coordinate density over \([a,a+1/d]\), where its exponent changes by a bounded amount. The ratio of the expected missing measure to this cap measure tends to zero. Markov's inequality therefore ensures that every such cap, simultaneously over its orientation, contains a direction with \((1-s)u\in K\). Applied to the cap opposite any \(c\), this gives
\[
 M(c)\ge1-s+\sqrt{s}\,|c|\qquad(c\in\mathbb R^d).
 \tag{4}
\]
At \(c=0\) use any cap.

For each minimizing ball, combine (1), (3), (4) and the upper bound \(1/4+s\):
\[
 \tfrac14+s\ \ge\ d_H(K,B(c,r))\
 \ge\ \tfrac14-\tfrac34s+\tfrac12(\sqrt{s}-s)|c|.
\]
This proves the distance and center bounds. Equation (1) also places \(r\) between \(M(c)-d_H\) and \(m(c)+d_H\), and (3), (4) give \(r=3/4+O(s)\).

For nearly minimizing balls, the sublevel bound first gives \(|c|+r=O_{\mathbb P}(1)\), and (3), (4) already imply \(r\to3/4\). To show \(c\to0\), fix \(0<\delta<1\). Repeat the missing-measure argument with fixed \(a=\delta/4\) and \(s'=a^2\) instead of \(s\). Its ratio still tends to zero, now exponentially. If \(|c|\ge\delta\), this yields \(M(c)\ge1-s'+a\delta=1+3\delta^2/16\) uniformly. Meanwhile (3) and boundedness of \(c\) give \(m(c)\le1/2+o_{\mathbb P}(1)\). Equation (1) contradicts near optimality with probability tending to one. This proves the claimed rigidity. \(\square\)
