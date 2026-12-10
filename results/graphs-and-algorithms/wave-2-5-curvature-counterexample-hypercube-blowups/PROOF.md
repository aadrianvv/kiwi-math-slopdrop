> **ID:** `Wave 2.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [Cushing et al. (2018), normalized Bakry–Émery curvature (arXiv:1807.02384)](https://arxiv.org/abs/1807.02384)
> **Verification Status:** ✅ Lean 4 checks the strict curvature–diameter counterexample for the full clique-blowup family, with no external certificate. The displayed exact curvature value at the smallest instance is separate. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Supporting Proofs:** [`supporting/05-curvature-diameter-two.md`](supporting/05-curvature-diameter-two.md), [`supporting/05b-curvature-amply-regular-diameter-three.md`](supporting/05b-curvature-amply-regular-diameter-three.md)
> **Scope & Prior-Work Credit:** Source corrected to Cushing et al. arXiv:1807.02384 (fixing earlier mangled ID); normalized Bakry–Émery curvature convention only.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# A counterexample family to the normalized curvature–diameter conjecture

**Counterexample proof draft.** Let G=Q_k[K_m], obtained by replacing
every vertex of the k-dimensional hypercube by a clique of size m
and joining two cliques completely exactly when the corresponding
cube vertices are adjacent. For all k≥5 and m≥2, this graph violates
[Cushing et al., Conjecture 1.9](https://arxiv.org/abs/1807.02384):
  min_x K_normalized(x,∞) > 1/D + 1/L.
The smallest instance in this family has 64 vertices, degree 11 and
diameter 5. Its exact normalized curvature at each vertex is
(21−√209)/22 = 0.2974167138…, exceeding 16/55 = 0.29090909….
The exact verifier constructs Γ and Γ₂ directly on the 64-vertex graph,
independently of the analytical block decomposition below. This is a
draft requiring independent review; no priority is asserted.

## Geometry and curvature matrix

The degree is D=(k+1)m−1. For distinct cube positions a shortest path
has length their Hamming distance, since a graph edge changes at most
one bit and every cube edge can be followed across its cliques.
Within a fiber distance is one. Hence L=k. Bit translations and
independent permutations of each fiber make G vertex-transitive.

Work with the unnormalized Laplacian Δf(x)=∑_{y∼x}(f(y)−f(x)),
setting f(x)=0. After minimizing Γ₂(f)(x) over the values on the
distance-two sphere, it equals Fᵀ M F, where F lists the values at
neighbors of x. More explicitly, let A be the local adjacency matrix
on N(x), let B be incidence between N(x) and S₂(x), let c_z denote
the number of neighbors of z in N(x), and let t_y be the degree
of y within N(x). Then
   M = diag(D/2+t_y/4) + J/2 − A − B diag(1/c_z) Bᵀ.       (1)
Indeed directly expanding Γ₂ yields
  (1/4)∑_{y∼x,z∼y} f(z)^2 − ∑_{y∼x,z∼y} f(y)f(z)
   + (D/2)∑_{y∼x}f(y)^2 + (1/2)(∑_{y∼x}f(y))².
Each distance-two variable independently minimizes its quadratic at
f(z)=2∑_{y~z,y~x} f(y)/c_z, giving (1).
Since Γ_un(f)(x)=FᵀF/2, unnormalized curvature equals 2 λ_min(M).
Scaling Δ by 1/D scales Γ by 1/D and Γ₂ by 1/D²; thus normalized
curvature is 2 λ_min(M)/D.

## Spectrum for the clique-expanded cube

The neighbors consist of A₀ (m−1 other points of x's fiber) and
k groups B_i of size m (the fibers reached by flipping just bit i).
Internally these groups are cliques; A₀ joins every B_i, but
the B_i are pairwise nonadjacent. Local degrees are t_y=D−1 in
A₀ and t_y=2m−2 in each B_i. The distance-two fibers B_ij have
m vertices each, with c_z=2m from B_i and B_j and none in A₀.

By (1) the sum-zero space inside A₀ has eigenvalue 3(k+1)m/4.
Each sum-zero space inside B_i has eigenvalue (k+2)m/2.
On functions constant on these groups, the subspace given by
A₀-value 0 and zero sum of the k B_i-values has eigenvalue m:
the diagonal-minus-within-clique term there is km/2 and each
distance-two fiber gives m/2 times the sum of its adjacent
group values. The remaining two-dimensional subspace has a
common B_i-value, and (using the two values as coordinates)
its matrix is
  [[(3k+1)m/4+1/2,   −km/2],
   [−(m−1)/2,             m]].
Although displayed in nonorthonormal coordinates it represents
a symmetric restriction: rescale by the square roots of the
two group sizes. Its smaller eigenvalue is at most m, by the
test vector with A₀-value zero.

The conjectured normalized upper bound corresponds to the
eigenvalue threshold T=(D/k+1)/2 on M. We have T<m as k,m>1.
The determinant of the last block minus T times identity is
  (m−1)[(k³−4k²−k+2)m+2(k−1)] / (8k²) > 0
for k≥5. Its lower diagonal entry minus T is
(k−1)(m−1)/(2k)>0, so both eigenvalues exceed T.
All other eigenvalues are at least m, giving the strict violation.
For k=5,m=2 the two-dimensional block is [[17/2,−5], [−1/2,2]].
Its smaller eigenvalue is (21−√209)/4; the other subspaces
give larger eigenvalues. The strict comparison is equivalent to
√209<73/5, which follows by squaring (5225<5329).

## Exact certificate and scope

Run 'python 05c-curvature-counterexample-replay.py' with SymPy.
It builds the adjacency list from bitstrings, evaluates the full
Γ₂ quadratic form by rational polarization, eliminates the
distance-two variables, then independently tests all eleven
Sylvester minors at the conjectured threshold. It also recovers
the exact spectrum. Earlier diameter-two and amply regular
diameter-three arguments are positive results in restricted
classes; the family above is not edge-regular (two edge types
have different triangle counts) and has larger diameter.

## Consequence for any replacement inequality

If a universal bound of the form K_normalized≤1/D+c/L is sought,
this family forces c≥4/3. At fixed m and k→∞, the smaller
block eigenvalue converges to m−(m−1)/3=(2m+1)/3: writing the
characteristic equation as (a−λ)(m−λ)=km(m−1)/4 with
a=(3k+1)m/4+1/2, use λ≤m and divide by k. Thus
  L K_normalized → 4/3+2/(3m),     L/D → 1/m.
The difference requires c≥4/3−1/(3m) for every m≥2.
This is a necessary lower bound on c, not a proof of any revised
inequality; the normalized Bonnet–Myers bound still gives 2/L.
