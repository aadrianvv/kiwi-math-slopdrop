# Fröberg for a quadric and six mixed degrees in five variables

Mixed-degree companion to the [equal-degree quadratic theorem](froberg-five-one-quad-six-equal.md). Scope is one quadric and six high-degree forms, not all five variables. This proof uses the exact four-variable characteristic-zero Theorem 1.1 of [Vojdanovski, Hexagon:2612.00504v3](https://hexagonmath.org/pdf/2612.00504v3). Its five-variable step is the quadratic-cover argument of the companion §§2–6, with all coordinate dependencies audited below.

**Theorem.** Let k have characteristic zero and let e₁,…,e₆ be integers. Put m=min_i e_i. If m≥200 and max_i e_i≤⌊101m/100⌋, then the ideal of a general quadric and six general forms of degrees e_i in five variables has Fröberg's predicted Hilbert series. In fact the decision criterion in §1 applies without either of these two convenient ratio assumptions.

## 1. Exact mixed-degree criterion and explicit cone

Write B(v)=binom(v+3,3) when v≥0 and 0 if v<0. Let P(v) be the degree-v coefficient of ∏_{i=1}⁶(1−z^{e_i})/(1−z)⁴. Write P(v)=0 for v<0, and use t for its first nonpositive coefficient in nonnegative degrees. Set
p=⌊t/2⌋, n=p+1, c=Σ e_i−5n, b=c+3, θ=2n, τ=2p−2.
The following suffice:
max e_i≤p, 0≤c≤p−1, n<2m, t<3m, t−m−n<c.                 (1)
For the exact criterion there is no separate sign assumption on P(t+1): the already attained open upper bounds through t and the square specialization zero at t+1 force the positive truncation to be zero there by the lexicographic lower bound if it has not already stopped. For the explicit cone we independently verify the sign, as follows.

Let M=max_i e_i and suppose m≥200, M≤⌊101m/100⌋. Then
2M ≤ t ≤ ⌊23m/10⌋.
For the lower bound, all triple and higher alternating terms vanish through 2M−1, and all pair terms are nonnegative. For v<m there are no negative terms. For m≤v≤2M−1, P(v)≥B(v)−6B(v−m); the ratio of the second binomial to the first is at most (1−m/(v+3))³≤(103/203)³ and 6(103/203)³<1. For the upper bound, at v=⌊23m/10⌋ the absence of triples gives
P(v)≤ B(v)−6B(v−M)+15B(v−2m).
Use v+3≤(2.3+3/m)m, v−M+1≥1.29m, v−2m+3≤(.3+3/m)m, and bound each product of three factors by the cube of its largest or smallest factor as appropriate. Thus
6 P(v)/m³ ≤ (2.3+3/m)³−6(1.29)³+15(.3+3/m)³
             ≤ (2.315)³−6(1.29)³+15(.315)³ = −0.004690 <0.
All decimal constants here are terminating rationals. The integer bounds follow.

The lower bound gives p≥M. Hence c≤p−5 from Σ e_i≤6p. The upper bound gives n≤1.15m+1, so c≥.25m−5 and n<2m. Also t−m−n≤.15m−.5<.25m−5, and t<3m. This proves all of (1). To check the additional sign P(t+1)≤0, let v=t+1=2m+j. Here v>2M and v<3m. All pairs and only up-to-pair terms occur in the difference P(v)−P(v−1). Put x=j/m∈[0,.305]. Bounding positive factors by their respective largest factor and negative factors by their smallest gives
2(P(v)−P(v−1))/m² ≤ (2+x+.01)²−6(.99+x)²+15(x+.01)².
This quadratic is convex, with endpoint values −1.839 and −3.21455, so is negative throughout. Therefore P(t+1)≤P(t)≤0.

## 2. All changes to the quadratic-cover proof

Use S=k[x₀,…,x₃]. The signed target is (1+z)∏_i(1−z^{e_i})/(1−z)⁴. Its coefficient before t is P(v)+P(v−1)>0. On setting q=y² and keeping the remaining forms general in S, Vojdanovski's theorem gives those exact coefficient values and zero at t+1. Only the upper bound max(0,P(t)+P(t−1)) at t needs new work. Generic lower bounds are lexicographic, not presumed coefficientwise.

Replace G=O(d)⁶⊕O(p)^c in the companion proof by
G=⊕_{i=1}⁶ O(e_i) ⊕ O(p)^c,           H=O(n)^b.
All six retained entries have positive degrees n−e_i≥1; all auxiliary entries are linear. The determinant of the kernel E is still O(θ): Σe_i+cp−bn=2n. The same Vandermonde A_g, fixed explicitly before choosing the six independent columns A_f, works without change. The fibrewise evaluation of those six columns onto the quotient by A_g is still full; bad rank has codimension four. All entries of the dual G*(p) are nonnegative so that E*(p) and ∧²(E*(p))=E(−2) are globally generated. One can therefore take a generic regular section with the same generic-field argument. The H³ vanishing and exact saturation range in §3 of the companion depend only on θ=2n and on the common row shifts, not on e_i. The degree-wise row description for syzygies, the two H⁰(A(−s)) surjections for s=0,1, and field duality C_j^⊥=C_{τ−j} are unchanged.

In degrees v=t−1,t, saturation Q_v=J_v and the auxiliary multiplication v−p≥c are the same. For evaluation injectivity, the full coefficients of the row multiplier u have common degree v−n<n, so u∈J if they vanish. The contraction through any auxiliary slot has degree v−p≤n<2m: there are no Koszul boundaries there, including boundaries involving auxiliaries since p≥M≥m, and only the possible constant row coefficient case remains. The same Vandermonde skew argument erases this case. To prove H₂=0, contract the 2-cycle through retained slot i with its own weight e_i; the resulting degree v−e_i is <2m by t<3m. Its row multipliers have degree v−e_i−n≤t−m−n<c, and the vanishing of the auxiliary outputs makes them zero by the same Vandermonde interpolation. When c=0 this inequality instead gives negative multiplier degree. All chains of homology order at least three vanish because v<3m.

For the conormal lift in twist s∈{0,1}, use x_i∈C_{τ+s−e_i} in retained coordinate i, extend by auxiliary zeros, and pair against the independent sections of each coordinate of G(−s), of degrees e_i−s or p−s. The two paired degrees add to τ in every coordinate. H⁰(A(−s)) onto gives the same lifted row multipliers in degree τ+s−n. Auxiliary coefficients vanish on the finite scheme and are in degree τ+s−p<p and <n, so by saturation they are still generated by retained coordinates alone. Erase them by the same boundary move.

On B=S[y]/(y²−ξL²), the field D' and pairing C'_j⊥=C'_{τ+1−j} are unchanged. In the module of evaluated degree-t relations U the required containment is now
C'_1 ( H'_Z ∩ ∏_{i=1}⁶ (C'_{e_i})^⊥ ) ⊆ U ⊆ H'_Z.
This follows by taking the two conjugate-residue coefficient bounds separately for each e_i and applying the two lifts just checked. Perturb coordinate i by arbitrary general h_i∈B_{e_i}. Differentiation yields βW_i⊆(C'_{e_i})^⊥ for each i, and the same field-generation contradiction gives maximal rank. The Euler characteristic is P(t)+P(t−1) by the graded S⊕yS(−1) decomposition. This proves the degree-t upper bound with no uniformity of the e_i used in the deformation.

Finally all these upper rank constraints hold on nonempty open sets in the common irreducible five-variable coefficient space: fixed square and nonsplit-cover data are merely separate witnesses to the nonzero minors. If P(t)+P(t−1) is nonpositive the positive truncation is already zero from t. If it is positive, the square specialization gives zero at t+1 on the same generic intersection. The lexicographic lower bound and the coefficientwise upper bounds through t imply equality there; if the signed coefficient at t+1 were nevertheless positive, generic zero at t+1 would contradict that bound. This proves the exact criterion as well as the explicit cone.

## Priority boundaries

No claim for other numbers of forms or an unrestricted degree list. [Trung, Theorem 4.6](https://arxiv.org/pdf/1803.04997#page=14) is an existing n+2 theorem with successive-degree lower bounds, not this cone. In its notation σ₆=min(δ₅,⌊δ₆/2⌋) with δ_i the sum of its first i ordered degrees minus i. For (2,e₁,…,e₆) in this cone, each of these two bounds exceeds 1.01m, so its last hypothesis fails. [Fröberg–Hollman’s finite tables and power comparisons](https://staff.math.su.se/shapiro/ProblemSolving/Fr%C3%B6bergHollman.pdf) and [Nicklasson’s large-number equal-degree theorem](https://arxiv.org/abs/1502.06762) are distinct. A targeted search did not locate the full quadratic mixed family. The literature screen is provisional.