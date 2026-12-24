# Shared-axis interpolation for a totally irrational lattice flow

Research note, 16 December 2026. This extends [the return-tower theorem](riesz-tower.md) in totally irrational directions, without assuming positive grading or an integer-frequency basis. The method prescribes sparse resonant frequencies before division by the vertical derivative on a lattice torus.

The [multitile version](riesz-flow-multitile.md) removes the restriction to onefold fundamental domains.

## Statement

Let A={(x,t):x∈X, α(x)≤t≤β(x)} and Q={(y,v):y∈D, ℓ(y)≤v≤r(y)} be bounded measurable sets with bounded measurable endpoints and positive fibre lengths almost everywhere over X⊂R^p and D⊂R^q. Suppose:

* A is a fundamental domain up to null sets for a full-rank lattice L⊂R^p×R and
      η∈L*, η_t=0  ⇒  η=0.                                         (1)
  Here L* is the dual lattice. This is total irrationality of the vertical flow, stronger than absence of a vertical period.
* X is Jordan measurable up to a change on a null set. X, D and Q have exponential Riesz bases, with frequency sets Γ_X, Γ_D and Σ. In particular Γ_X may be an arbitrary real-frequency set.

Then
    K={(x,y,t):x∈X, y∈D, α(x)+ℓ(y)≤t≤β(x)+r(y)}
has an exponential Riesz basis.

Use e(s)=exp(2πi s) and negative phases in Fourier analysis. Integrals on A are unnormalized, including its torus Fourier coefficients. The torus basis has fixed squared norm |A|, harmless in all estimates. Write η=(η_x,η_t) for elements of L*. 

## 1. Folded analysis and its kernel

The intervals
    [α(s−h)+b, β(s−h)+b],    (h,b)∈L,   s−h∈X,                       (2)
tile the vertical line for almost every horizontal s, by Fubini. Each has positive length. The number meeting any interval of a prescribed bounded length is uniformly bounded: the lattice vectors lie in a translate of a fixed bounded box. Remove exceptional horizontal coordinates simultaneously for all countably many translations by components of L. Local finiteness and the absence of positive-measure gaps or overlaps give equality of adjacent endpoints.

Define σ x to be the physical X-coordinate of the successor of the row at x∈X, with offset
    ρ(x)=(x−σ x, β(x)−α(σ x))∈L.
It belongs to a finite list in the bounded set A−A. Successor and predecessor are measurable, translation-equivariant rules on (2), giving inverse bijections of X modulo null sets, preserving measure by piecewise translation. Put d(x)=β(x)−α(x)>0. There are constants N₀,c>0 such that for a.e. x one of x,σ⁻¹x,…,σ^{−N₀}x has width ≥c. Indeed let N₀ bound the number of intervals meeting any length-one interval. The N₀+1 consecutive intervals ending at the top of the row x have total length greater than one, so one has width ≥1/(N₀+1).

Choose a bounded half-open fundamental parallelepiped F of L. For f∈L²(K) extended by zero let
    Pf(s,y,b)=Σ_{ρ∈L} f(s−ρ_x,y,b−ρ_t),   (s,b)∈F, y∈D.
Occupied slots correspond to the intervals (2) enlarged by [ℓ(y),r(y)]. At any b they form a nonempty contiguous run, of bounded length N by local finiteness and bounded endpoints. Their squared slot norm integrates to ‖f‖² by the lattice partition. P is bounded and onto, with bounded right inverse R assigning equal shares among the occupied slots. Analysis at
    Λ₀={(η_x,γ,η_t):η∈L*, γ∈Γ_D}
is B₀P, with B₀ a bounded isomorphism by lattice Fourier series on F and Riesz analysis on D.

For H∈L²(X×Q) extended by zero in y,v, define
    JH(x,y,t)=H(x,y,t−β(x))−H(σ⁻¹x,y,t−α(x)).
Both translated terms lie in K. This is signed incidence on the above finite runs: the overlap of adjacent slots is the shared original endpoint plus [ℓ,r], and the adjacent values corresponding to v∈[ℓ,r] are at physical coordinates β(x)+v and α(σ x)+v. Assign the edge value H(x,y,v), with plus on the lower slot and minus on the upper slot. These edge coordinates are exactly one copy of L²(X×Q): translate the point (x,β(x)+v) into F by its unique lattice offset and retain that offset as the lower-slot index. Conversely every adjacent edge so arises. This preserves measure by fibrewise translation in v and piecewise lattice translations. On paths of length at most N slots, signed incidence is an isomorphism of edge values onto zero-sum slots with norm ≤2 and inverse norm ≤N by partial sums. The finite measurable formulas and norm identities prove that J is a bounded isomorphism onto ker P.

## 2. A uniform single-frequency inverse problem

For λ∈R and η∈L* put b_η=η_t−λ. Choose δ>0 sufficiently small. Set
    E_λ={η_x:η∈L*, |b_η|<δ}.
For any prescribed R₀ one can make E_λ R₀-separated uniformly in λ, with η uniquely determined by its projected point in this slab. Indeed any difference of two such lattice points with projected length ≤R₀ has |η_t−η′_t|<2δ. There are finitely many nonzero lattice differences of projected length ≤R₀ and vertical length ≤1, all of nonzero vertical length by (1), so take 2δ smaller than 1 and all these lengths. By [the real-frequency sparse insertion theorem](riesz-sparse-real.md) we obtain Γ_λ containing E_λ, a Riesz basis set on X with bounds uniform in λ. In applications only countably many λ are needed, so there is no measurability issue in their selection.

Fix λ. For g∈L²(X) define
    f(x)=g(x)−e(λρ_t(σ⁻¹x))g(σ⁻¹x).
Write c_b(s)=∫₀^s e(−bu)du, for signed s, including c_0(s)=s. Consider the following two families of scalar data:
    f̂(κ),                          κ∈Γ_λ minus E_λ,
    p_η=∫_X e(−η_x·x)c_{b_η}(ρ_t(x)) g(x) dx,      |b_η|<δ.           (3)
We claim the map from g onto the two ℓ² blocks is a bounded isomorphism with uniform bounds in λ.

The upper bound on the first block is immediate. On the second block use
    c_b(s)=Σ_{j≥0} (−2πi b)^j s^{j+1}/(j+1)!
and the upper analysis bound for E_λ⊂Γ_λ with |b|<δ and bounded ρ_t. The change x↦σ x in the second term of f̂ shows for each resonant η that
    f̂(η_x)=2πi b_η p_η.                                             (4)
Indeed the phase in that term relative to the first is e(η_x·ρ_x(x)+λρ_t(x))=e(−b_ηρ_t(x)), by lattice duality. Identity (4) includes b_η=0; at such a frequency the datum p_η, not f̂(η_x), carries information.

To prove the lower bound and surjectivity, view W(x,t)=e(λt)g(x) on A as a periodic function on R^{p+1} modulo L. Its Fourier coefficients satisfy
    2πi b_η Ŵ(η)=∫_X e(−η_x·x−b_η α(x)) f(x) dx                     (5)
for all η. This follows by integrating the exponential in t on each row and changing x to σ x in the second term on the right, using
    e(η_x·ρ_x+λρ_t−b_η α(σ x))=e(−b_ηβ(x)).
On the resonant slab one also has
    Ŵ(η)=p_η−∫_X e(−η_x·x)c_{b_η}(α(x)) f(x) dx.                     (6)
For b_η≠0 this follows from (4)–(5); it holds also at zero. Directly, after changing x to σ x in the f term, use the signed identity
    c_b(ρ_t(x))+e(−bρ_t(x))c_b(α(σ x))=c_b(β(x)).
The difference c_b(β)−c_b(α) is the row integral defining Ŵ.

Now prescribe arbitrary square-summable values in (3). First recover f∈L²(X) uniquely via Γ_λ analysis using (4) for the missing values. Its norm is uniformly bounded by a constant times the data norm. Define Ŵ on the resonant slab by (6), off it by dividing (5). These coefficients satisfy (5) everywhere, including b_η=0, by (4). They are square summable with uniform bounds:
* In the slab use the series for c_b(α) as in the direct bound.
* Outside the slab, group b_η by unit intervals [j,j+1). The projected frequencies in each such interval, counted with multiplicity, are a union of a uniformly bounded number of 1-separated sets: a horizontal unit ball times a unit vertical interval contains uniformly boundedly many dual lattice points, so greedy coloring suffices. Therefore analysis in x is uniformly Bessel on the bounded X. For the right side of (5), absorb e(−jα) into f, expand e(−(b_η−j)α) in powers and use bounded α and the uniform Bessel estimate. This gives an ℓ² bound ≤C‖f‖ per interval before division. The supremum of 1/|b_η| off the slab in each interval is square summable in j, uniformly in λ.

Fourier synthesis on the lattice torus therefore gives W∈L²(A) with controlled norm. It remains to justify that it has the required form and traces; this cannot be inferred from weighted L² alone when widths tend to zero.

## 3. Vertical jump recovery

For τ on the lattice torus let μ_f be the pushforward of e(λ α(x))f(x)dx by x↦(x,α(x)) mod L. This is a finite complex measure. Equation (5) exactly says
    (∂_t−2πiλ)W=μ_f
in distributions, since both sides have the same torus Fourier coefficients. Equivalently on R^{p+1}, the periodic extension of W has right side the locally finite sum of the corresponding translated graph measures. These statements follow by testing smooth periodic functions via their rapidly convergent Fourier series, then periodizing compactly supported tests. No derivative of α occurs.

Disintegrate this equation on vertical lines. For a.e. horizontal s the one-dimensional equation has right side
    Σ_{(h,b)∈L, s−h∈X} e(λ α(s−h)) f(s−h) δ_{α(s−h)+b}.
Indeed test products of smooth compactly supported horizontal and vertical functions and use Fubini. One countable dense collection of vertical tests on each bounded interval suffices, by local integrability of W and local finiteness of the graph measures. As in (2) eliminate all horizontal translates of the null exceptional set. Multiplication by e(−λt) makes the equation an ordinary derivative with locally finite atoms. Thus W is a constant times e(λt) in each open interval of (2), with uniquely prescribed jumps. In particular on A it is e(λt)g(x) with measurable g, obtained for example by averaging e(−λt)W over each positive-length row. The neighboring traces are related by periodicity: at α(x) the current right limit is e(λ α(x))g(x) and the previous left limit is e(λβ(σ⁻¹x))g(σ⁻¹x). Their difference is e(λ α(x))f(x). Dividing by the phase yields precisely
    g(x)−e(λρ_t(σ⁻¹x))g(σ⁻¹x)=f(x).
The trace assertions use periodic equality almost everywhere along intervals, which identifies their constant amplitudes; no pointwise boundary values of W were assumed.

Now ∫_X d(x)|g(x)|²dx=‖W‖². For each x, §1 supplies an index 0≤j≤N₀ with d(σ^{−j}x)≥c. Iterating the last recurrence gives
    |g(x)|≤ |g(σ^{−j}x)| + Σ_{i=0}^{j−1}|f(σ^{−i}x)|.
Partition by the first such j and integrate squares, using measure preservation of σ. This proves ‖g‖₂≤C(‖W‖₂+‖f‖₂) with a uniform constant. The reconstructed g gives exactly the prescribed p_η by (6), including when b_η=0, and has the prescribed off-slab data. Uniqueness follows since zero data give f=0 and W=0, hence g=0 by d>0. This proves the claim in §2.

## 4. Returning to physical exponentials

For each (ν,λ)∈Σ take
    g(x)=e(−λβ(x)) Ĥ_x(ν,λ),   Ĥ_x(ν,λ)=∫_Q e(−ν·y−λv)H(x,y,v) dy dv.
These g jointly parametrize ℓ²(Σ;L²(X)) isomorphically by Q-analysis. The corresponding f is exactly the partial y,t-analysis of JH at (ν,λ), by the definition of J. Thus the isomorphisms (3) for all slots give an isomorphism on L²(X×Q), with indices
    S={(κ,ν,λ):(ν,λ)∈Σ, κ∈Γ_λ}.
Off the resonant slots this is already physical Fourier analysis of JH. On a resonant slot κ=η_x the normalized datum p_η is needed before multiplying back the factor 2πi b_η of (4).

Choose ε>0 small. Leave all off-slab slots unchanged. For each resonant slot choose λ′ with |λ′−λ|≤ε and |η_t−λ′|≥ε, by moving to a nearest endpoint of the excluded interval when necessary. Let Λ₁ be the resulting set of (κ,ν,λ′). Unperturbed S is uniformly separated by separation of Σ and the uniform separation of Γ_λ; tiny ε preserves separation and distinctness. No extra coincides with a base frequency: off the slab this follows from exclusion of E_λ; in the slab choose ε<δ so any η′ with η′_x=κ and η′_t=λ′ would also be in the original slab, hence equal to η by uniqueness, contradicting the shift.

We verify that in the resonant rows the normalized data at λ′ are a small operator perturbation, **before** multiplication by 2πi(η_t−λ′). For H this datum is
    ∫_{X×Q} e(−κ·x−ν·y−λ′(v+β(x))) c_{η_t−λ′}(ρ_t(x)) H(x,y,v) dx dy dv.        (7)
One useful representation is to introduce 0≤r≤1 and write
    c_b(ρ)=∫₀¹ ρ e(−brρ) dr.
Equivalently, expand in powers of b and expand the phase change. For precision let B bound |ρ_t|, R₁ bound |v+β(x)| on X×Q, and put a=λ′−λ. Then (7) has integrand equal to
    e(−κ·x−ν·y−λv) e(−λβ(x))
       Σ_{j≥0} (−2πi b_η)^j ρ_t(x)^{j+1}/j!
          ∫₀¹ r^j e(−a(v+β(x)−rρ_t(x))) dr  · H(x,y,v).
For each fixed j,r expand the a-phase minus one in powers n≥1. The operator
    H ↦ (∫_{X×Q}e(−κ·x−ν·y−λ(v+β(x)))H)_{S}
is bounded by the Q-analysis and the uniform Γ_λ analysis, with norm C₀ independent of the coefficients. Multiplication of H by the bounded functions ρ_t^{j+1}(v+β−rρ_t)^n costs ≤B^{j+1}(R₁+B)^n, and output multiplication by b_η^j a^n costs ≤δ^j ε^n on the selected rows. Thus the total change in operator norm is bounded by
    C₀ B exp(2πδ B) (exp(2π ε(R₁+B))−1).
The absolutely converging series justify the expansion on the full Hilbert spaces. This tends to zero, so the perturbed normalized map is an isomorphism for sufficiently small ε. Multiplying back the resonant entries by 2πi(η_t−λ′), whose moduli are between 2πε and 2π(δ+ε), gives precisely analysis of JH at Λ₁, by the same phase computation as (4). No basis Γ_{λ′} is required.

Analysis B₁ at Λ₁ on all L²(K) is bounded by separation and the smooth-majorant Bessel estimate. Every element of L²(K) has unique bounded coordinates Rg₀+JH, and the total analysis at Λ₀∪Λ₁ is
    (g₀,H) ↦ (B₀g₀, B₁Rg₀+B₁JH).
Its diagonal blocks are isomorphisms and its off-diagonal block is bounded. This proves the asserted exponential Riesz basis.

## Scope

Condition (1) is generic in the choice of an axis for any fixed full-rank lattice, but the assumption that the projected domain X admits a basis remains genuine. Projections of lattice tiles need not be known examples. Intermediate orbit-closure dimensions are not addressed by the sparse prescription above; the periodic-axis theorem and this one do not exhaust all directions. No claim of nonmultitiling or priority follows from this analytic argument.
