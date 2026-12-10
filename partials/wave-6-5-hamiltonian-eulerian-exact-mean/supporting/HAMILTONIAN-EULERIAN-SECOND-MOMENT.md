# The second moment of signed Eulerian counts in two random Hamiltonian cycles

**Partial result for Wave 6 #5.** Let σ and τ be independent uniform directed Hamiltonian cycles on n labeled vertices, n≥2. Distinguish parallel arcs. Write Z for the number of even minus odd Eulerian arc subsets in their union, including the empty subset. Then, on both parities,

```math
E[Z^2] = \Theta(\sqrt{n} (3/2)^n).
```

The [exact mean](../PROOF.md) is bounded, so the variance has the same order. This neither gives the atom at zero nor rules out large rare contributions. It does show why normalizing by the signed mean is not a viable second-moment route. The transfer formula below computes E[Z²] exactly.

## 1. Cycle coefficient vectors

Let c_σ(α) be the coefficient at exponent vector α∈{0,1,2}^n of ∏_i(x_i−x_{σ(i)}). Complementing all factor choices shows c_σ(2−α)=(−1)^n c_σ(α). Hence Z=(−1)^n⟨c_σ,c_τ⟩. Put C_(α,β)=E[c_σ(α)c_σ(β)]. Independence gives

```math
E[Z^2] = \sum_{\alpha,\beta} C_{\alpha,\beta}^2.
```

For diagonal entries where α has k≥1 zeros and k twos, the proof of the first moment shows that c_σ(α)² is the indicator that the special vertices alternate around the cycle. This event has probability k!(k−1)!/(2k−1)! = 2/binom(2k,k). Thus the diagonal terms alone give

```math
E[Z^2] \ge 4 \sum_{1 \le k \le n/2} \binom{n}{2k} / \binom{2k}{k}.
```

This lower bound is Ω(√n (3/2)^n). For detail, central binomial estimates give 1/binom(j,j/2) = Θ(√j 2^(−j)) for even j≥2. With J binomial of parameters n, 1/3, the sum is therefore of order (3/2)^n E[√J 1{J even, J≥2}]. The probability of even J is (1+(1/3)^n)/2, and P(J<n/6)=o(1) by concentration. The expected factor has order √n.

## 2. A four-state exact formula

Use binary state pairs p,q∈{00,01,10,11} for the factor choices at the incoming and outgoing arcs of a vertex in two copies of P_σ. At that vertex the exponent pair minus (1,1) equals p−q∈{−1,0,1}², and the factor sign is (−1)^|q|. Define the four-by-four matrix

```math
T(x)_{p,q} = (-1)^{|q|} x_{p-q},
```

with nine variables. If m records the multiplicities of the nine difference types, let t_m be [x^m] tr(T(x)^n). The trace sums over all cyclic compatible state sequences. Conditional on the fixed exponent vectors, their difference-type word read along a uniformly random linear listing of vertices is uniform among the multinomial(n;m) words with profile m. A random linear listing induces a uniform directed cycle, and the signed sum does not depend on the choice of start. Consequently C_(α,β)=t_m/multinomial(n;m). There are multinomial(n;m) pairs of exponent vectors with profile m. Therefore

```math
\mathbb{E}[Z^2] = \sum_m \frac{t_m^2}{\binom{n}{m}}.
```

In particular, this is a finite polynomial-time computation for fixed dimension of the profile, without enumerating cycles.

## 3. A complex sphere representation

Let X be uniform on the unit sphere of C^9. By independent phase symmetries E[X^m conjugate(X)^l] is zero unless m=l, in which case it equals 8! ∏ m_i!/(n+8)!. The latter identity follows from the uniform Dirichlet law of squared magnitudes (normalize nine independent exponential random variables). The exact formula gives

```math
\mathbb{E}[Z^2] = \binom{n+8}{8}\,\mathbb{E}\bigl[|\mathrm{tr}(T(X)^n)|^2\bigr].
```

We bound the trace by the location of spectral-radius maxima. Let v=(a,b,c,d) be a unit eigenvector (ordered 00,01,10,11) for some eigenvalue λ of largest modulus. For any y on the sphere and this eigenvector of T(y),

```math
\begin{aligned} \lambda &= v^* T(y) v = \sum_h y_h R_h(v),\\ R_h(v) &= \sum_{p-q=h} (-1)^{|q|}\,\overline{v_p}\,v_q. \end{aligned}
```

Put A=|a|²+|d|², B=|b|²+|c|², u=|ad|, w=|bc|. The zero-difference term is A−B. The two opposite diagonal difference pairs contribute 2u²+2w². The other four differences contribute

```math
2\bigl(|\overline{c}a - \overline{d}b|^2 + |\overline{b}a - \overline{d}c|^2\bigr) \le 2AB + 8uw.
```

Since u≤A/2 and w≤B/2,

```math
\|R(v)\|^2 \le 3/2 - AB \\
- (|a|^2-|d|^2)^2/2 - (|b|^2-|c|^2)^2/2.
```

Indeed, bound 8uw by 2AB and subtract the two displayed imbalance squares from A²/2 and B²/2. Thus |λ|²≤3/2.

## 4. Quadratic localization near the maximizing phase families

Set Δ=3/2−|λ|². If Δ is sufficiently small, the preceding bound implies min(A,B)≤2Δ and that the difference of squared magnitudes within the heavier parity pair is O(√Δ). It follows that v is within Euclidean distance O(√Δ) of a unit vector v₀ supported on the heavier opposite pair, with equal magnitudes 1/√2, using the original phases on that pair. These vectors attain ||R(v₀)||²=3/2; this follows from the explicit zero-difference and diagonal-difference entries. The map R is Lipschitz on the unit sphere.

The deficit in Cauchy–Schwarz also implies that y is within O(√Δ) of a phase multiple of conjugate(R(v))/||R(v)||. Explicitly, the squared distance to the best phase is 2(1−|λ|/||R(v)||), bounded by a constant times Δ for small Δ. Combining the two estimates shows

```math
\mathrm{dist}(y, S) \le K\sqrt{\Delta},
```

where S is the set of all phase multiples of conjugate(R(v₀))/||R(v₀)|| over the two equal-magnitude opposite support pairs. Increasing K makes the bound valid for the remaining Δ as well, since sphere distances are at most two.

Each of the two sets in S is parametrized by two angles: relative phase in the opposite pair (global phase of v₀ cancels), and the outside phase. The parametrizations are smooth and hence Lipschitz, so S can be covered by O(r^(−2)) Euclidean balls of radius r on the sphere. The ambient sphere has real dimension 17 and a radius-O(r) cap has measure O(r^17). By the union bound

```math
\Pr\bigl(\mathrm{dist}(X,S) \le r\bigr) = O(r^{15}) \qquad (0<r\le 1).
```

For any matrix, diagonalizable or not, the trace of its nth power is the sum of the nth powers of its eigenvalues with multiplicity. Therefore

```math
|\mathrm{tr}(T(y)^n)|^2 \le 16\,(3/2)^n \exp\bigl(-c n\,\mathrm{dist}(y,S)^2\bigr)
```

for an absolute c>0. The expected exponential factor is O(n^(−15/2)), using the cap bound (e.g. integrate 2cnr exp(−cnr²) P(dist≤r) in r from zero to infinity). Multiplying by binom(n+8,8)=O(n^8) gives O(√n (3/2)^n). This matches the diagonal lower bound and proves the theorem.

## Attribution, checks and next gap

The Eulerian coefficient identity is the established Alon–Tarsi machinery; the [2019 question](https://sites.google.com/site/sophiespirkl/open-problems/2019-open-problems-for-the-barbados-graph-theory-workshop) and [2025 re-posing](https://arxiv.org/abs/2511.02892) ask for anti-concentration, not the variance. The candidate contributions are the exact four-state profile formula and the matching second-moment order via localization around two phase families. A targeted search for the second moment in this particular two-cycle problem did not locate a matching bound. No priority claim. Check with `python3 check_hamiltonian_eulerian_second_moment.py` (includes exhaustive cycle-pair checks through n=7 using symmetry). The second moment, even combined with the exact first moment, does not imply the conjecture. Next useful questions are whether the typical magnitude is on this scale and whether one can control characteristic functions or conditional signs under local cycle switches.
