# A linear upper bound from a polynomial graph

In the notation of [Green, Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35), for $m=n-2\ge3$ we have

$$
f(n,2)\le 2m+2=2n-2.
$$

This construction also has a definite normal Hessian, so the [curvature-dependent lower bound](higher-dimensions.md) of $2m$ is within two points for that class. In dimension five the [six-point argument](../../p13a-six-points.md) and this example leave $6\le f(5,2)\le8$.

Take the graph over $\mathbb R^m$ of

$$
F(x)=|x|^2,\qquad G(x)=|x|^4+\sum_{j=2}^m x_j^{j+1}.
$$

Let an arbitrary affine two-plane project to the input space with rank $r$. If $r=0$ it contains at most one graph point.

If $r=1$, the projected line is $x=p+tv$ with $v\ne0$. At an intersection a fixed nontrivial linear combination of $F,G$ must agree with an affine function of $t$, by annihilating the one-dimensional vertical direction. The restriction of $F$ has degree two. That of $G$ has degree at least four. Indeed if some $v_j\ne0$ for $j\ge4$, the highest such index contributes the unique leading term. Otherwise the quartic coefficient is $|v|^4+v_3^4>0$. The equation therefore has at most $m+1$ roots.

If $r=2$, the two outputs on the plane are affine functions of the projected input. Equating the first one with $F$ gives the empty set, a point, or a circle in the projected plane. On a circle write $x=p+u\cos\theta+v\sin\theta$ with $u,v$ independent. There must be a largest $j\ge2$ for which $x_j$ varies, since the projection has dimension two. The term $x_j^{j+1}$ has a nonzero Fourier coefficient of order $j+1$, namely $((u_j-i v_j)/2)^{j+1}$. Lower indices contribute smaller orders. On the circle $|x|^4$ is the square of the first affine output and has order at most two. The second affine output thus differs from $G$ by a nonzero trigonometric polynomial of degree $j+1$, with at most $2(j+1)$ distinct zeros. This follows by multiplication by $e^{i(j+1)\theta}$ and the univariate polynomial root bound.

This proves the assertion. The radial quartic term ensures the bound also holds over lines, where an affine relation between the two outputs could otherwise put an entire curve into a plane.
