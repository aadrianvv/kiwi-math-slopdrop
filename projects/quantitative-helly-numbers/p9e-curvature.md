# A curvature criterion for the discrete quantitative Helly question

This is a partial answer in dimensions $d\ge3$ to [Averkov et al., Question 1](https://arxiv.org/abs/1602.07839), using the planar result in the [planar proof](p9d-planar-sets.md). It rules out a positive proportion of regularly spaced hull vertices on smooth uniformly curved patches in any putative counterexample.

**Claim.** Let $U\subset\mathbb R^{d-1}$ be a fixed compact convex domain. Let $f$ be $C^2$ on a neighborhood of $U$, with
$$
 \mu I\le \nabla^2 f\le M I
$$
there, for $0<\mu\le M$. Suppose $A$ is a finite point set in $\mathbb R^d$ containing $n$ points $(x,f(x))$ with $x\in U$ separated in base coordinates by $\delta>0$, and $|A|\le Cn$. We allow an invertible affine change of coordinates before imposing these conditions.

Along any such sequence of sets with $n\to\infty$, arbitrarily large empty convex configurations exist under any of the following conditions.

* The separation is at least $c n^{-1/(d-1)}$ for some fixed $c>0$.
* The Hessian is Lipschitz and $n\delta^{d-3/2}\to\infty$.
* The Hessian is constant and $n\delta^{d-2}\to\infty$.

Uniformity over functions in the first case requires a common modulus of continuity of the Hessian. In the second case it requires a common Lipschitz bound for the Hessian. In all three cases $\mu,M,U$ are fixed. No regularity is required of the other points of $A$.

**Proof.** Write $x=(s,z)\in\mathbb R\times\mathbb R^{d-2}$ and $g(x)=\nabla_z f(x)$. Fix $\epsilon>0$ so that $\sqrt{d-2}\epsilon<\mu/4$. Partition the selected points according to the grid boxes containing $(s,g(x))$, using intervals of length $\rho$ in the first coordinate and $\epsilon\delta$ in the rest. We take $\delta\le\rho\le 1$ for large $n$. There are at most $O(\rho^{-1}\delta^{-(d-2)})$ occupied boxes by the upper Hessian bound and boundedness of $U$. Call the selected points for a box $V$ and write $\alpha$ for the center of the gradient part of the box.

Every point of $V$ remains a vertex after the planar linear projection
$$
 (s,z,h)\longmapsto (s,h-\alpha\cdot z).
$$
Indeed, for two different selected points in the box,
$$
 f(x')-f(x)-\alpha\cdot(z'-z)-\partial_s f(x)(s'-s)
 \ge (\mu/2)|x'-x|^2-\sqrt{d-2}\epsilon\delta |x'-x|>0.
$$
This gives a strict supporting line at each image.

We bound the multiplicity of the hulls $\operatorname{conv} V$. Any pair of base points from one box satisfies
$$
 \mu|z'-z|^2\le |z'-z|\left(|g(x')-g(x)|+M|s'-s|\right).
$$
This follows by integrating the $zz$ and $zs$ Hessian blocks along the segment, and gives $|x'-x|\le K\rho$ with $K$ fixed. If $x_*$ is a convex combination of the base points and $\omega$ bounds the modulus of continuity of the Hessian, Taylor expansion of $g$ about $x_*$ shows that $g(x_*)$ lies within $K\rho\omega(K\rho)$ of the same combination of the $g(x)$. The linear terms cancel. Thus provided
$$
 \rho\omega(K\rho)=O(\delta),                                                \tag{1}
$$
each point of $A$ can belong to only $O(1)$ hulls. Its first base coordinate fixes its first bin, and its partial gradient fixes the remaining bins up to bounded multiplicity.

In the constant-Hessian case take $\rho=1$. For a Lipschitz Hessian take $\rho=\sqrt\delta$. For the general $C^2$ case choose $\rho=\delta h(\delta)$ with $h\to\infty$ so slowly that (1) holds, for example $h=\min(\delta^{-1/2},\omega(K\sqrt\delta)^{-1/2})$, interpreting a vanishing denominator as infinity. In all stated cases $n\rho\delta^{d-2}\to\infty$. Consequently the number of boxes is $o(n)$, while the sum of $|A\cap\operatorname{conv} V|$ over all boxes is $O(n)$. Some box therefore has $|V|\to\infty$ and $|A\cap\operatorname{conv} V|=O(|V|)$. Indeed, discard all boxes with ratio greater than twice the uniform multiplicity bound times $C$, which discards at most half the selected points.

Perturb the planar projection for that box slightly to be injective on the finite set $A$, preserving all strict supporting inequalities for $V$. The projected points from $A\cap\operatorname{conv}V$ satisfy the planar proposition. Lift an arbitrarily large empty polygon using the unique preimages. They remain extreme, their hull lies in $\operatorname{conv}V$, and any additional point of $A$ there would project into the empty polygon. This proves the claim. $\square$

**Application.** For a discrete $S$ of finite Helly number, take $A=S\cap P$ for polytopes $P$ with vertices in $S$. Along a sequence with unbounded vertex counts $v$, suppose a fixed positive fraction of their vertices lies as above after affine normalization, with the corresponding separation condition. Then $v=o(|A|-v)$, since otherwise the claim on a subsequence would contradict the uniform bound $h(S)$ on empty configurations. For a unit sphere after affine normalization, the weaker separation requirement $n\delta^{d-2}\to\infty$ suffices. Select a closed hemisphere containing at least half the sample points and restrict the ambient set to their hull. Write the sphere as $|x|^2+t^2=1$ with $t\le0$ on this hemisphere. The projective transformation $(x,t)\mapsto(x/(1-t),(1+t)/(1-t))$ preserves convex hulls there because its denominator is positive. It takes the hemisphere to the graph of $f(z)=|z|^2$ over the unit ball. The inverse parametrization $z\mapsto(2z/(1+|z|^2),(|z|^2-1)/(1+|z|^2))$ is Lipschitz there, so separation in the new base coordinates loses only a fixed factor. Apply the constant-Hessian case.

**Scope.** The argument requires a fixed smooth model or uniform quantitative control of its curvature, and a separation assumption. It gives no general bound for arbitrary discrete sets in dimensions three and higher.

## A fixed graph with Lipschitz gradient

In the first case it suffices to have a **fixed** $C^{1,1}$ function, strongly convex with constant $\mu$ and with $M$-Lipschitz gradient on a neighborhood of $U$. In particular no common rate of continuity for its second derivatives is needed. The supporting inequality follows from strong convexity. To obtain the diameter bound for a box, use
$$
 \mu |x'-x|^2
 \le (\nabla f(x')-\nabla f(x))\cdot(x'-x)
 \le (M\rho+\sqrt{d-2}\epsilon\delta)|x'-x|.
$$

Here is a replacement for (1) with these assumptions. Take $\delta=c n^{-1/(d-1)}$. By Rademacher's theorem the partial gradient $g$ is differentiable almost everywhere. In a bounded neighborhood of $U$ choose a compact set $H$ outside of which the volume is as small as desired, on which the first-order remainder for $g$ at scale $r$ is uniformly $o(r)$. Indeed apply Egorov's theorem to the supremum of the normalized remainder over balls of dyadic radii at differentiability points, followed by inner regularity. Measurability follows by taking a countable dense set of displacements. Use a slightly smaller neighborhood for the centers to stay in the domain.

The disjoint balls of radius $\delta/3$ at sample bases have total volume bounded below by a positive constant. Choosing the exceptional volume smaller than half that constant, at least half the sample points have such a ball meeting $H$. Retain these points. Use $\rho=\delta h(\delta)$ with $h\to\infty$ sufficiently slowly that the uniform remainder on balls of radius $(K+1)\rho$ about points of $H$ is $O(\delta)$, where $K$ is the box diameter constant. Each nonempty box of retained points has such a center within $\delta/3$ of one of its bases. Thus the same affine approximation to $g$ works throughout the convex hull of those bases with error $O(\delta)$. Taking convex combinations gives exactly the bounded multiplicity used above. The box count is $o(n)$ and the rest of the argument applies.

## Comparison

The planar proposition is an input to all of these extensions. The higher-dimensional [Valtr theorem](https://doi.org/10.1007/s00454-002-2898-x) uses a simplex occupancy hypothesis. [Bukh and Dong](https://doi.org/10.19086/aic.2025.1) study convex position in tightly packed sets. Here the additional points of $A$ can cluster arbitrarily, and emptiness is relative to all of $A$. Checks of both repositories, citation records for Averkov et al. and Valtr, Crossref and DataCite including dissertations, Semantic Scholar and MathOverflow did not reveal the same implication. OpenAlex queries were rate limited. These searches do not establish priority.
