# Virtual abelianness of cocompact deck groups: a discrete periodic proof

**Theorem.** Let G be a connected locally finite graph, with unit-edge metric, carrying a reversible Markov kernel Q whose transition support is its edges and optional holding. Assume the graph has nonnegative Ollivier–Ricci curvature for Q. Let a finitely generated virtually nilpotent group Γ act freely and cocompactly by graph automorphisms preserving Q and its reversible measure. Then Γ is virtually abelian. Consequently the same holds if the action is only proper and cocompact, provided positive off-diagonal transitions are bounded away from zero: polynomial graph growth by [Ding–Liu–Zhou, arXiv:2612.15157](https://arxiv.org/abs/2612.15157), applied to the weakly reversible chain, and the deck orbit comparison first give virtual nilpotence by Gromov; a torsion-free finite-index nilpotent subgroup acts freely (proper action has finite stabilizers).

This extends the Cayley-graph rigidity of [Brena–Bruè, arXiv:2608.14232](https://arxiv.org/abs/2608.14232) to a periodic graph with a finite motif and a reversible kernel. Their exposed-direction idea motivates the proof. The argument below is discrete, requires no asymptotic Carnot distance convergence and no invariance principle. It is independent of the alternative tangent-law argument. In the statements here a free action means no nonidentity element fixes a vertex; the quotient motif may have loops and parallel labeled transitions.

## 1. Finite motif and a saturated deck cycle

Pass to a torsion-free finite-index nilpotent subgroup, still acting freely with finite quotient. Suppose it is nonabelian. Embed it as a lattice in its simply connected Malcev group, then project its coordinates to the real step-two group corresponding to the Lie algebra modulo its third lower central subalgebra. This projection does **not** quotient the graph or its Markov chain. Write the step-two Lie algebra V⊕Z using a fixed linear horizontal section V of the abelianization and the (central) second layer Z. The bracket [V,V] is nonzero if the original Malcev algebra is nonabelian, since in a nilpotent Lie algebra its lower central series cannot stabilize at a nonzero layer. Write α(g)∈V for the horizontal coordinate of any deck element. It is additive.

Choose representatives v_i of the finite motif. A vertex has a unique form g v_i. Each directed edge type e:i→j has a fixed label γ_e, meaning an edge from g v_i to g γ_e v_j, and its reverse has label γ_e⁻¹. Include holding as identity loops when discussing the Markov chain. The finitely many average horizontal increments (sum of α(γ_e) divided by the number of edges) over simple directed motif cycles generate a centrally symmetric polytope P. They span V: any g is obtained by following a path from v_i to g v_i in the connected graph, then the projected closed motif walk is a sum of directed simple cycles for horizontal increments. Pick a vertex e₀ of P which is noncentral, i.e. [e₀,V]≠0; one exists because the vertices span V. Choose a strictly exposing linear functional ℓ on V with ℓ(e₀)=1 (symmetry and spanning imply that 0 is interior).

The directed motif edge weights 1−ℓ(α(γ_e)) have nonnegative sums on all directed cycles. Finite shortest-path potentials give u_j−u_i≤1−ℓ(α(γ_e)) for each edge type (use an extra source with zero edges to all motif vertices; no negative cycle allows shortest simple routes). Thus
φ(g v_i)=ℓ(α(g))+u_i
is globally 1-Lipschitz, using reversed types for the other inequality. Pick a simple directed motif cycle with average e₀, length L, starting at type i₀, and denote its group product by h. Then α(h)=L e₀. Take o=v_{i₀}. Its repeated lifts give
d(o,h^m o)=mL=φ(h^m o)−φ(o)
for every positive integer m. Such a geodesic, and every geodesic between any two points saturating φ, is directed along edges on which φ increases by exactly one.

## 2. Saturated paths admit bounded transverse drift

Any closed directed motif walk using saturated edge types has total horizontal increment along e₀, indeed average exactly e₀: the motif potentials telescope, so its horizontal average attains ℓ=1, and removing repeated vertices shows that the average lies in P. For any prefix of any saturated path, delete directed simple cycles in the projected walk, leaving a simple path of length bounded by the motif order. Thus the transverse horizontal prefix coordinate, in W=ker ℓ, is bounded by an absolute constant of the motif. This applies to every prefix and every starting motif type.

Let δ be the product of the labels along one such path of length s. Write the horizontal increment of its jth edge as a_j e₀+w_j and its log central increment as z_j; these take finitely many values. Write A_j=sum_{i≤j}a_i and W_j=sum_{i≤j}w_i. The W_j are uniformly bounded as just shown, while |A_j|≤C s. The step-two BCH log central coordinate of δ is
sum_j z_j + (1/2) sum_j [A_{j−1}e₀+W_{j−1}, a_j e₀+w_j].
Every part is O(s) by bounded increments and bounded W_{j−1}, except possibly the part with sum_j A_{j−1}[e₀,w_j]. This too is O(s), by the summation-by-parts identity
sum_j A_{j−1}w_j = A_s W_s − sum_j a_j W_j.
So both the log central coordinate and the central coordinate in the following factored normal form are O(s):
δ = exp(u+z_δ) exp(b e₀), with u∈W bounded and |b|≤Cs.
For the factored coordinate one subtracts (1/2)[u,b e₀] from the log central coordinate, also O(s).

For arbitrary deck position use the same unique 2-step normal form
g=exp(v+z)exp(a e₀), v∈W, a∈R, z∈Z.
Among graph vertices this always means the projection of the unique deck component g to the real step-two group, ignoring its finite motif type. Multiplication on the right by a saturated path product changes v to v+u and changes z by
z_δ+a[e₀,u]+(1/2)[v,u].
In particular the transverse change is bounded, and the central change is at most C(s+|a|+|v|) in norm, with C independent of the starting deck position and length.

## 3. Moment estimates from a finite-motif corrector

Consider the Q-walk X_n started at o. The quotient Markov chain T on motif types is finite and irreducible; the motif reversible measure is obtained by taking the measure of one representative per type. More explicitly each oriented transition type e and its reversal have equal stationary weights, by deck invariance and reversibility on the graph. Their horizontal increments are opposite. Therefore the conditional horizontal drift b_i=sum_{e:i→j}Q(e)α(γ_e) has stationary mean zero. Solve the finite Poisson equation (I−T)χ=b with bounded values χ_i∈V. The corrected horizontal coordinate M(g v_i)=α(g)+χ_i is then a bounded-increment martingale along X_n.

It follows that E(|a_n|²+|v_n|²)≤C(n+1), and |v_n| has an Azuma subgaussian tail on scale sqrt(n), up to a bounded initial shift. Also
E |[e₀,v_n]|² ≥ c n for all sufficiently large n, for some c>0.
To see the lower bound, take a scalar coordinate of the nonzero map A↦[e₀,A]. It annihilates e₀. Its corrected martingale step variances cannot vanish for all motif rows: otherwise every horizontal period around every motif cycle would vanish in that coordinate, contrary to spanning. The expected number of visits to a positive-variance row is bounded below linearly in n by finite irreducibility (e.g. stationarity Cesàro without aperiodicity), so the martingale has variance ≥c' n. Subtracting the bounded corrector cannot remove that order of variation. This proof uses neither a Gaussian limit nor a limiting covariance theorem.

For the central first moment replace the deck position g by g exp(χ_i) in the real step-two group. Its horizontal position is the martingale M, and its step increments have finite support (the corrected labels exp(−χ_i)γ_e exp(χ_j)). The log central coordinate after n steps is its initial coordinate plus a sum of n uniformly bounded log-central edge increments, plus the martingale
(1/2) sum_{j=0}^{n−1} [M_j,M_{j+1}−M_j].
The latter has second moment O(sum_{j<n} E|M_j|²)=O(n²), by martingale orthogonality and bounded horizontal increments. Thus the corrected log central coordinate has first moment O(n+1). Undoing the bounded correction adds at most O(1+|M_n|) in step-two log coordinates. Converting to the factored normal form adds at most C|a_n||v_n|. Therefore E|z_n|≤C(n+1) as required.

## 4. Contradiction from translated optimal couplings

Fix m, and let (X,Y) be an optimal W₁ coupling of the time-n laws started at o and h^m o. These laws have finite supports. Deck invariance means the latter law is exactly h^m times the former. Since the chain is W₁-contractive, expected coupling cost is at most mL. Its expected φ difference is exactly mL by equivariance, so equality holds and each coupling pair satisfies d(X,Y)=φ(Y)−φ(X). Consequently it can be joined by a saturated path of length s=d(X,Y), with E s=mL. Deterministically s≤2n+mL, since each step has distance at most one.

Use the test Z_*(g v_i)=⟨z,[e₀,v]⟩ in the normal coordinates of §2 (any fixed Euclidean inner product on Z). The right-multiplication bounds on a coupling pair imply
|Z_*(Y)−Z_*(X)|≤C |z(X)| + C(s+|a(X)|+|v(X)|)(1+|v(X)|).
All terms not involving s have expectation at most C₁(n+1), from §3, with C₁ independent of m. The expected s term is o_m(n) as n→∞ at fixed m: using the Azuma tail at radius K sqrt(n log(n+2)), the contribution inside this radius is O(m sqrt(n log(n+2))) by E s=mL. Outside it use s≤2n+mL, the deterministic |v(X)|≤C n (plus initial constant), and a tail ≤(n+2)⁻³ by choosing fixed K sufficiently large. Thus
|E[Z_*(Y)−Z_*(X)]|≤C₁ n+o_m(n).

On the other hand h=exp(z_h)exp(L e₀) in the normal coordinates, with zero transverse coordinate, so left multiplication by h^m fixes v and changes z to z+m z_h+mL[e₀,v]. Therefore by the translated marginal law,
E[Z_*(Y)−Z_*(X)]
= m⟨z_h,E[e₀,v_n]⟩ + mL E|[e₀,v_n]|²
≥ c L m n − O(m sqrt(n)).
Fix an integer m sufficiently large that c L m>C₁, and take n→∞. Contradiction. The torsion-free nilpotent finite-index subgroup is abelian, proving the theorem.

**Boundaries.** No use of arbitrary isometric Lie-group actions or non-reversible central drift is hidden in the proof: all group coordinates are reached by a free finite motif and the horizontal martingale corrector uses exact reversibility of the motif edge types. The central increments themselves may have nonzero drift; their deterministic bounded contribution is allowed. No inference is made here for noncocompact deck actions with infinite motif, or for every graph with finitely many vertex orbits but no proper cocompact discrete group action.
