# The sublinear-exponent clause of Pete's chemical-distance question is false

## 1. Statement and priority

In [Gábor Pete, *Probability and Geometry on Groups*, Question 12.35, equation (12.43), pp.169–170](https://math.bme.hu/~gabor/PGG.pdf#page=170), the first question is whether, on a transitive graph, the conditional mean chemical distance divided by graph distance is bounded uniformly in both vertices for each p>p_u. The second asks whether the bound can have exponent κ<1 in (p−p_u)^(-κ+o(1)) as p decreases to p_u. This is already Question 12.28 in the [January 2013 version](https://www.yumpu.com/en/document/view/7453492/my-notes-on-probability-and-geometry-on-groups).

The **second clause is false**, even for unimodular Cayley graphs and specifically T_k×Z with its ordinary Cartesian edges. More generally, suppose G is a connected, locally finite, nonamenable transitive graph with 0<p_{2→2}(G)=p_u(G)<1. In Bernoulli **bond** percolation, put

    K(p)=sup_{x≠y} E_p[D_p(x,y) | D_p(x,y)<∞]/d_G(x,y),

where D_p is infinite for disconnected pairs. K(p) is permitted to be infinite. With ρ the spectral radius of ordinary simple random walk on G, for every p>p_u,

    K(p) ≥ log(1/ρ)/log(p/p_u) ≥ p_u log(1/ρ)/(p−p_u).       (1)

Moreover, for G=T_k×H, where H is any infinite amenable Cayley graph, and for the switch-or-walk tree lamplighter LL(T_k), one has the explicit axial bound

    K(p) ≥ [½ log(k−1)]/log(p/p_u).                          (2)

The two examples use [Hutchcroft–Pan, Theorem 1.2 and §1.1, arXiv:2412.15895](https://arxiv.org/html/2412.15895v1), which prove that p_{2→2}=p_u for these exact graphs and place p_u in (p_c,1). The old axial two-point input in the T×Z setting is due to [Schonmann, 1999, pp.53–67](https://link.springer.com/chapter/10.1007/978-1-4612-2168-5_3) (the original chapter's abstract is phrased for sites and large tree degree; see also the discussion in Hutchcroft–Pan). Pete’s thinning argument already turns Schonmann’s endpoint estimate into the axial obstruction in the cases where that estimate is known. The proof of (2) below uses the modern bond theorem to obtain all the displayed Cartesian and lamplighter cases, independent of the older site/bond convention.

Pete already uses thinning along a short open path in the [paragraph following Theorem 12.36, p.171](https://math.bme.hu/~gabor/PGG.pdf#page=172), to show that a sublinear divergence bound would contradict p_c=p_u on nonamenable graphs, using Schramm's exponential connectivity estimate at p_c. We credit that mechanism. The new obstruction is that exponential decay at p_u itself holds in the class p_{2→2}=p_u, and therefore directly disproves the literal second clause there even though p_c<p_u. We give an exact endpoint bound with no unknown operator-norm factor and also a conditional lower-tail statement. This argument does **not** refute or resolve the first, fixed-p boundedness clause in these examples. The positive planar and triangular special cases are separate scopes within the same problem.

## 2. Exponential connectivity at the operator threshold without a norm factor

Write τ_q(x,y)=P_q(x↔y), counting x connected to itself (empty path), and T_q for this kernel on ℓ²(V(G), counting measure). Its boundedness threshold is p_{2→2}. Entrywise monotonicity of the nonnegative kernels implies boundedness for each q<p_{2→2}.

Let X be simple random walk independent of percolation, with X₀=o, and set

    f_q(n)=E[τ_q(o,X_n)].

For each triple of deterministic vertices, Harris and concatenation give τ_q(x,z)≥τ_q(x,y)τ_q(y,z). Average with y=X_n, z=X_{n+m}. Given X_n, the mean of τ_q(X_n,X_{n+m}) is f_q(m), by transitivity and the Markov property. Hence f_q(n+m)≥f_q(n)f_q(m). This also holds if any endpoints coincide, with the empty-path convention.

The graph is regular, so its transition operator P is self-adjoint in counting measure, with norm ρ<1 by nonamenability. For q<p_{2→2}, Cauchy–Schwarz gives

    f_q(n)=〈T_q δ_o,P^n δ_o〉 ≤ ||T_q||_{2→2} ρ^n.

For fixed n≥1, use f_q(n)^j≤f_q(jn), take the j-th root, and send j to infinity. Thus f_q(n)≤ρ^n, now uniformly in q<p_{2→2}. For any fixed x,y, τ_q(x,y) is left-continuous in q: couple Bernoulli configurations by independent continuous uniform labels; every connection at a fixed level has a finite witness path all of whose labels are strictly below that level almost surely. Therefore if p_{2→2}=p_u, pass q up to p_u (for each fixed n, the random-walk endpoint has finite support) to obtain

    f_{p_u}(n) ≤ ρ^n.                                       (3)

This does not assume that T_{p_u} itself is bounded.

## 3. Thinning and the lower bound

Fix p>p_u and let λ=log(p/p_u)>0. There is a unique infinite p-cluster almost surely by uniqueness monotonicity; let θ(p)>0 be the probability that a vertex belongs to it. Harris applied to the two infinite-membership events gives τ_p(x,y)≥θ(p)^2 for every pair. On p-connection choose a shortest open path with deterministic tie breaking. After retaining each p-open edge with probability p_u/p independently, the selected path survives conditionally with probability exp(−λD_p(x,y)). The case x=y uses D=0 and the empty path. Consequently, with independent X,

    f_{p_u}(n) ≥ E_p[1_{o↔X_n} exp(−λD_p(o,X_n))].          (4)

If K(p)<∞, conditional on connection and on X_n the mean distance is at most K(p)d_G(o,X_n)≤K(p)n (and 0 when X_n=o). Jensen in (4) and τ_p≥θ(p)^2 give f_{p_u}(n)≥θ(p)^2 exp(−λK(p)n). Compare (3), take logarithms, divide by n, and send n to infinity to get (1). When K(p)=∞ the claimed lower bound is automatic. Since log(1+u)≤u, (1) is incompatible with any proposed κ<1.

More quantitatively, without any mean assumption, for every a≥0,

    P_p(D_p(o,X_n)≤a n | o↔X_n)
       ≤ θ(p)^(−2) exp{ −n[log(1/ρ)−a log(p/p_u)] }.        (5)

Indeed on the event in its numerator the chosen path survives with conditional probability at least exp(−λ a n), and the connection denominator is at least θ(p)^2. This records the actual scale lower bound as well as an expectation obstruction.

## 4. Deterministic axial endpoints in the examples

In T_k×H take the copy T_k×{identity}. In switch-or-walk LL(T_k) use the copy of the marker positions with all lamps off. In both cases the action of tree automorphisms preserves the embedded copy and is radial there. The ambient distance between two such endpoints equals their tree distance: the projection changes by at most one tree edge per ambient step, and unmodified tree moves attain that lower bound.

Let a_q(n) denote the common two-point probability for two vertices in that copy at tree distance n. Harris applied to a middle vertex along the embedded geodesic gives a_q(n+m)≥a_q(n)a_q(m). For q<p_u, the ℓ² norm of T_q δ_o is finite by Hutchcroft–Pan. Restrict its squared norm to the embedded sphere, which has k(k−1)^(n−1) points, to get a_q(n)≤C_q(k−1)^(−n/2). Repeating the j-th root argument and passing q up to p_u therefore gives a_{p_u}(n)≤(k−1)^(−n/2) for *every* n. Apply the same thinning and Jensen proof to two deterministic endpoints at tree distance n, using ambient distance exactly n. This gives (2). The analogue of (5) for these deterministic pairs holds with log(1/ρ) replaced by ½ log(k−1).

Thus the sublinear exponent in the literal general question fails already on a basic tree–line product. The logarithmic hyperbolic-planar law and the triangular-site sublinear bound are complementary positive scopes, not contradictions to this nonplanar obstruction.