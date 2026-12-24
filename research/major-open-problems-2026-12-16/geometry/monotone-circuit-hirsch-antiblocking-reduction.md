# The monotone circuit Hirsch problem reduces to almost-simplex packing polytopes

Research note, 17 December 2026. This is an exact reduction, not an upper bound, a counterexample to the conjecture, or a claim about unoriented circuit distance.

Given a bounded full-dimensional polytope \(P=\{x\in\mathbb R^d:Ax\le b\}\) with its irredundant \(f\)-facet description, a circuit is a nonzero direction \(g\) for which \(\operatorname{supp}(Ag)\) is inclusion-minimal. A circuit step means a **maximal** feasible move along its chosen oriented ray. For a maximizing objective \(c\), write \(D_P^c(u,v)\) for the length of the shortest walk with strictly increasing objective, from the vertex \(u\) to the maximizing vertex \(v\), and separately use the same notation with a superscript “weak” when nondecreasing steps are allowed. An unavailable walk means infinity; if the target is any maximizing vertex, take the minimum over those vertices. In particular no assumption about strict reachability between different tied maximizers is needed.

**Theorem.** For any such \(P\) of positive dimension, objective \(c\), and \(0<\delta<1\), there are a full-dimensional bounded packing polytope
\[
 Q=\{z\in\mathbb R^f:z\ge0,\ Rz\le\boldsymbol1\},\qquad
 R\in(1-\delta,1+\delta)^{(f-d)\times f},
\]
an exposed face \(F=\{z\in Q:Rz=\boldsymbol1\}\), an affine bijection \(\iota:P\to F\), and a maximizing objective \(\widehat c\in(1-\delta,1+\delta)^f\) such that:

1. All \(2f-d\) displayed inequalities of \(Q\) are facets; hence \(\#\operatorname{facets}(Q)-\dim Q=f-d\).
2. \(\arg\max_Q \widehat c=\iota(\arg\max_P c)\).
3. Every \(\widehat c\)-monotone circuit walk beginning on \(F\) stays on \(F\), and the walk corresponds step for step, with maximal lengths, to a \(c\)-monotone circuit walk on \(P\). This holds for both the strict and weak definitions.

Thus monotone circuit distances and their original Hirsch allowance are both preserved exactly. In particular, the bounded **linear monotone** circuit Hirsch bound holds generally if and only if it holds for the displayed narrowly constrained packing class with positive objectives, for every fixed arbitrarily small \(\delta>0\). This equivalence applies with unique optimizers, or to the shortest strict walk to any optimizer, or to the fixed-optimum weak version, always with the same convention on both sides. These packing polytopes are anti-blocking: \(0\le z'\le z\in Q\) implies \(z'\in Q\). They satisfy the explicit sandwich
\[
 \{z\ge0:\textstyle\sum z_j\le(1+\delta)^{-1}\}
 \ \subseteq Q\ \subseteq
 \{z\ge0:\textstyle\sum z_j\le(1-\delta)^{-1}\}.
\]

## 1. A positive slack normal and a narrow upper sheet

The slack map \(s(x)=b-Ax\) is injective because \(A\) has rank \(d\). Its affine image \(L=s(\mathbb R^d)\) has direction \(\operatorname{im} A\); put \(N=\ker A^\top\), \(k=f-d\). Boundedness implies the row normals of \(A\) positively span \(\mathbb R^d\) by the recession-cone criterion and separation. For each row \(a_i\), express \(-a_i\) as a nonnegative linear combination of the rows. Adding the resulting \(f\) nonnegative relations, each with coefficient at least one at its own row, yields some \(\lambda\in N\) with all entries positive.

Choose \(x_*\in\operatorname{int}P\), \(s_*=s(x_*)>0\), and \(l=\lambda^\top s_*>0\). Introduce the positive diagonal scaling \(z_j=\lambda_j s_j/l\), and write \(L'\) for the scaled affine plane, \(z_*>0\) for the scaled \(s_*\), \(N'\) for the normal subspace. Then \(L'\) has the equation \(\boldsymbol1^\top z=1\) among its equations; \(\boldsymbol1\in N'\). Take a basis \(q_1,\ldots,q_k\) of \(N'\) with all vectors as close to \(\boldsymbol1\) as desired, for example \(\boldsymbol1,\boldsymbol1+\epsilon e'_2,\ldots,\boldsymbol1+\epsilon e'_k\) for a basis \(\boldsymbol1,e'_2,\ldots,e'_k\). Normalize to \(r_i=q_i/(q_i^\top z_*)\), which preserves independence and approximates \(\boldsymbol1\) as \(\epsilon\to0\). Choose it so all coordinates of all \(r_i\) are within \(\delta/2\) of one. These are the rows of \(R\). Their equalities cut out \(L'\) exactly, so \(F=L'\cap\mathbb R^f_+\) is precisely the scaled slack image of \(P\). The functional \(h(z)=\sum_i r_i^\top z\) exposes \(F\).

The positive coefficients make \(Q\) bounded. For \(0<t<1\), the point \(tz_*\) is strictly feasible, giving full dimension. To witness the facet \(z_j=0\), set exactly the \(j\)-th coordinate of \(tz_*\) to zero; all other inequalities are strict. To witness upper facet \(i\), use the surjectivity of \(R:\mathbb R^f\to\mathbb R^k\) to select \(w\) with \((Rw)_i=0\) and \((Rw)_j=-1\) for \(j\ne i\). At \(z_*+\eta w\) for small positive \(\eta\), each coordinate is positive and exactly that upper row is tight. If \(k=1\), \(w=0\) suffices. Thus no redundant rows are used to change the circuit set. The sandwich follows by bounding each \(r_i^\top z\) above and below by the corresponding multiple of \(\sum z_j\).

## 2. Exact circuit preservation

In the ambient packing polytope, the support determining circuits is the support of \((g,Rg)\). If \(g\in \ker R\), then every direction with strictly smaller support than \((g,0)\) must itself lie in \(\ker R\). Tangential circuit minimality in \(Q\) is therefore identical to support-minimality of \(g\) in \(\ker R\). The derivative of the scaled slack map is a bijection \(\mathbb R^d\to\ker R\) and does not change which rows of \(Av\) vanish. This proves that its images of the original circuit rays are exactly the circuit rays of \(Q\) tangent to \(F\); normal-to-face circuits are not used in this identification.

Starting in \(F\), along a tangent ray the upper equations remain tight and forever feasible. Precisely the original nonnegative slack inequalities stop its travel. Hence a tangent step is maximal in \(Q\) exactly when the pulled-back step is maximal in \(P\). No intermediate-point vertex condition is imposed.

## 3. A single linear objective keeps all monotone steps inside

Take a linear form \(c'\) on the ambient slack coordinates whose restriction to \(L'\) agrees with \(c\) after transport, up to an additive constant; such an extension exists by the affine injection. Use \(H_M=Mh+c'\). A feasible ray \(g\) from a point of \(F\) has \(Rg\le0\), and if it is not tangent, \(h(g)<0\). There are only finitely many oriented circuit rays: a minimal nonzero support determines a one-dimensional joint kernel of the complementary rows (otherwise a linear combination drops another nonzero coordinate). Choose representatives once. Take \(M\) so large that on each representative with \(Rg\le0\), \(Rg\ne0\), one has \(M h(g)+c'(g)<0\). This inequality uses only the ray, not the initial point or step size. No weak or strict increasing circuit step from \(F\) can now leave \(F\).

We may further enlarge \(M\) so each of the finitely many vertices of \(Q\) outside \(F\) has \(H_M\) smaller than the maximum on \(F\), since it has \(h<k\). On \(F\), \(h=k\), so \(\arg\max H_M\) is exactly the transported original maximum set. Dividing \(H_M\) by \(Mk\) preserves all comparisons and gives \(\widehat c\) with coefficients within \(\delta\) of one, because the normalized row average is within \(\delta/2\) and \(c'/(Mk)\) is arbitrarily small. Step correspondence now follows in both directions from §2. The reverse implication of the conjecture equivalence holds because every such packing polytope is an ordinary bounded polytope.

## 4. Scope and primary comparisons

Borgwardt, Finhold and Hemmecke [*On the circuit diameter of dual transportation polyhedra*, 2015](https://arxiv.org/abs/1405.3184) introduce the circuit abstraction and the linear Hirsch target. Black, Borgwardt and Brugger [*On the Circuit Diameter Conjecture for Counterexamples to the Hirsch Conjecture*, 2025, pp. 2–3 and §2.3](https://arxiv.org/pdf/2302.03977) state the separate linear monotone version, use strict monotonicity, and prove in their Theorem 4 that each point of an anti-blocking polytope can reach the origin in at most its dimension, monotonically for objectives uniquely minimized at zero. That fact does not address our positive maximizing objectives, whose optimizer is on the nonzero upper face. Natura [*Circuit Diameter of Polyhedra is Strongly Polynomial*, 2026, §3.3](https://arxiv.org/pdf/2602.06958) uses the nonincreasing convention, giving \(O(m^2\log m)\) for standard form with \(m\) equations; the linear target remains distinct. The initial slack transformation is standard. The additional point here is the exact facet-budget-preserving positive inequality realization with full monotone walk isomorphism, even with coefficients arbitrarily close to all ones. Targeted searches for such a reduction and the closest circuit/anti-blocking papers did not locate the same conclusion; no certified priority is asserted.

The result does **not** extend its equivalence to the unoriented circuit-diameter conjecture: a nonmonotone walk can leave the exposed face. Unbounded polyhedra and an actual linear upper bound are also outside the claim.
