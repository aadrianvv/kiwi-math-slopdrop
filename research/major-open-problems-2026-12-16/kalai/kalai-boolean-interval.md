# Large Boolean intervals and rank-flag compatibility

This is a structural companion to the [dyadic multichain bound](kalai-multichain.md), not a proof of any fixed-base improvement. Throughout Q is a polytope face lattice (or an interval), n its rank and S its cardinality including both ends. Write u=log₂(S/2ⁿ). The product inequality |[0,x]||[x,1]|≤S is used below.

## 1. Rare atoms or coatoms

Every non-Boolean such lattice contains an atom v with |[v,1]|≤2S/5 or a coatom H with |[0,H]|≤2S/5. Otherwise choose a facet H missing distinct vertices v,w. Such a facet exists: if each facet missed at most one vertex, an affinely independent spanning simplex already contains all vertices, since each facet contains all but one of the spanning vertices and any additional vertex would belong to every facet. Now [v∨w,1] has cardinality at most |[v,1]|/2 by the product inequality in [v,1]. The families [0,H] and [v,1]∪[w,1] are disjoint, giving
$$
 |[0,H]|+|[w,1]|+\tfrac12|[v,1]|\le S .
$$
This proves the assertion. Dually, among atoms and coatoms whose incidence probabilities exceed 2/5, nonincidence is a matching.

Passing to that rare interval lowers rank by one and u by at least log₂(5/4). Therefore Q contains a Boolean interval of rank at least n−⌊u/log₂(5/4)⌋. In particular S=2^{n+o(n)} implies a Boolean interval of codimension o(n). This alone cannot yield Kalai's conjecture even qualitatively: a centrally symmetric simplicial polytope has Boolean facet intervals.

## 2. Rank-sensitive complements

For x in Q there is a complement y with rk(y)=n−rk(x), and indeed
$$
 M_Q(t)\succeq M_{[0,x]}(t)M_{[x,1]}(t),
 \qquad M_L(t)=\sum_{b\in L}t^{\mathrm{rk}_L(b)}
$$
coefficientwise.

It suffices to find a complement of the stated rank in every interval [a,b] surrounding x: select one such y for every (a,b), and recover a=x∧y and b=x∨y, so this is injective. Intervals are themselves face lattices by the face figure construction. For an endpoint the other endpoint works. For a proper nonempty face X of a polytope R, project along its direction space to get R' with X mapped to exposed vertex 0; write m=dim R'=dim R−dim X. Shoot a ray from 0 through the interior, exiting at a point p in the relative interior of a facet not containing 0. Take the ray generic, avoiding the projected images of faces of dimension below m−1 at p. The exit lies on such a facet for a full open set of rays, and lower-dimensional images cannot cover its relative interior. Lift p by an extreme point y of its compact fibre. Its minimal face C misses X, since C lies over the exit facet. The projection is injective on the direction space of C by fibre extremality (otherwise y is in a segment in the fibre). Thus dim C≤m−1, and equality follows by genericity. Finally a proper face enclosing X,C would have supporting functional annihilating the direction space of X and hence descending to one on R' whose maximizing face contains 0 and p. This contradicts the ray passing through the interior.

## 3. Uniform full flags, pivot motion, and entropy

Let X₀,…,Xₙ be a uniform full flag. For each i=1,…,n, move its i-th step to the last by successively flipping ranks i,i+1,…,n−1. A flip replaces just one rank by the unique other possibility in its surrounding diamond. The resulting coatom Hᵢ has law Xₙ₋₁ since these flips are bijective, contains the original Xᵢ₋₁, and does not contain Xᵢ (the assertion propagates upward: both choices at a flip cannot contain the same missing ray, since their meet is the lower endpoint). In homogenized cone coordinates, choose a vector in each Xᵢ outside the linear span of Xᵢ₋₁, specifically any extreme ray of Xᵢ outside Xᵢ₋₁. Evaluating the n supporting normals for Hᵢ on the n chosen rays gives a triangular matrix with nonzero diagonal. Hence the normals are independent.

Therefore for every fixed face Z of rank r, at most n−r of these coatoms contain Z, proving P(Xₙ₋₁≥Z)≤1−r/n. Iterating in conditional uniform lower intervals gives
$$
 \mathbb P(X_k\ge Z)\le \binom{k}{r}/\binom nr.
$$
The dual statement also holds. In particular F([0,Z])F([Z,1])/F(Q)≤1/binom(n,r), with F the complete flag count.

Write φ(a,b)=E log(F([X_a,X_b])/(b−a)!). For b−a=m≥2 one has
$$
 φ(a,b)-φ(a+1,b)-φ(a,b-1)+φ(a+1,b-1)
 = I(X_{a+1};X_{b-1}\mid X_a,X_b)-\log(m/(m-1))\ge0 .
$$
Indeed, condition on X_a,X_b. Entropy of a uniform flag is log F. The difference of four unnormalized terms is mutual information since the remaining middle flag is conditionally uniform. Under the product of the two marginal laws, the probability of incidence of these endpoints is at most (m−1)/m by the coatom bound, while the actual pair is always incident. The relative entropy is at least the negative logarithm of that product probability.

For a centrally symmetric d-polytope, dual pivot motion also shows for a fixed proper face Z of rank r that P(X₁≤Z)≤(r+1)/(2n), n=d+1. The n first-bubbled homogenized vertex rays are independent, and all rays over Z∪(−Z) live in a subspace of rank ≤r+1 since the two faces are parallel translates up to sign. The two events have equal probability by symmetry and are disjoint.

No extension of this last factor-of-two estimate to macroscopic ranks is asserted.