> **ID:** `Wave 7.7` · **Category:** Partial Theorem
> **Field:** Posets, set systems and topology · **Source Year:** 2024
> **Target / Source:** [Original or related source](https://arxiv.org/abs/2412.07164)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-7-7.md)

---

# Real-rooted order polytopes of layered posets with matching gaps (Wave 7 #7)

**Scope.** The conjecture asks for real-rooted Ehrhart h-star for every graded poset ([Liu–Xin–Zhang, Open Problem 1.3](https://arxiv.org/abs/2412.07164)). The following unrestricted-height family has a direct proof. General graded posets remain open. The question goes back to Stembridge ([*Counterexamples to the poset conjectures of Neggers, Stanley, and Stembridge*](https://dept.math.lsa.umich.edu/~jrs/papers/pocon.pdf), Trans. AMS 359 (2007), Section 7, question 1) and Ferroni–Higashitani (Section 6), as Liu–Xin–Zhang note; for naturally labelled graded posets the h-star polynomial is the W-polynomial (descent enumerator of linear extensions), known to be symmetric and unimodal (Gasharov 1998 for rank at most 2; Reiner–Welker and Brändén in general).

## Family and statement
Take levels L_1,...,L_h, with endpoints of sizes at least two and all strict internal levels of size at least three, with no upper bound. On each consecutive pair of levels, order every cross-level pair except a matching M_i. Assume also that no vertex is in two omitted pairs anywhere (so the union of M_i is a matching). Elements two or more levels apart are comparable in level order. There are no within-level comparisons. The h-star polynomial of the order polytope has only real negative zeros (or is constant). For h=2 this covers every matching deletion from every complete bipartite height-two poset, with no restriction of equinumerous levels or a full matching.

These are graded: a two-level gap always admits a middle element because the intervening level has at least three vertices and each endpoint forbids at most one. For a larger gap, one can take a vertex in the next level above the lower endpoint, comparable to the upper endpoint by the gap rule. Each nonterminal vertex also has an upper neighbor in the next level and each noninitial vertex has a lower neighbor, since widths are at least two. Thus covers only join consecutive levels and every maximal chain traverses all levels. A width-two internal level with omissions on both sides is not used in this graded assertion.

## Eulerian formula
Let A_j(t)=sum_{pi in S_j} t^des(pi), with A_0=1, and n_i=|L_i|, k_i=|M_i|. For S⊆{1,...,h−1} put d_i(S)=1_{i−1∈S}+1_{i∈S}. We obtain

```math
H(t) = \sum_S (\prod_{i \in S} k_i t) \prod_{i=1}^h A_{n_i-d_i(S)}(t). \qquad (1)
```

Label naturally in increasing order of rank. By Stanley's descent formula H is the descent enumerator of linear extensions. An inversion of ranks must invert an omitted consecutive-level pair. At any boundary at most one omitted pair can be inverted: two such inversions would contradict the other two, still comparable, cross-level pairs. An inverted pair has consecutive positions, since all other vertices of its lower level precede its upper endpoint and all other vertices of its upper level follow its lower endpoint, and the gap rule handles all other levels.

Choose the set S of inverted boundaries and one omitted pair at each. In the initially rank-sorted word put the lower endpoint of every chosen pair last in its own level and the upper endpoint first in its own level. Distinct choices do not conflict because the omissions form a global matching. Permute unpinned labels freely within each level, then swap each chosen consecutive pair. Each swap introduces just one inversion of ranks and hence just one descent, and the only other descents are internal to the unpinned level words. This construction is reversible, proving (1). In particular when h=2 the formula is A_a A_b + k t A_{a−1} A_{b−1}.

## Eulerian polynomials in a real-root coordinate
For Im z>0 put w=sqrt(−z) with Re w>0 and Im w<0. Then x=(1+z)/w=1/w−w is in the upper half-plane. Palindromicity of A_j lets us express it in the basis t^l(1+t)^(j−1−2l), so P_j(x)=A_j(z)/w^(j−1) is a real monic polynomial of degree j−1, for j≥1. For negative real z, x=1/sqrt(−z)−sqrt(−z) increases strictly from −infinity to +infinity. Thus classical strict consecutive Eulerian interlacing implies strict consecutive real interlacing of P_j. In particular g_j=P_j/P_{j−1} has the partial fraction form x+c−sum_u beta_u/(x−r_u), where c,r_u are real and beta_u>0. The residue signs follow from strict interlacing and monicity. Both g_j and its difference g_j−x have nonnegative imaginary part on the upper half-plane, with Im g_j≥Im x>0.

## A two-state transfer through arbitrarily many levels
Writing N=sum n_i, each term of (1) has the common factor w^(N−h): the powers w^(n_i−d_i−1) combine with z^|S|=(-1)^|S| w^(2|S|). There are no A_0 factors in this family. The normalized polynomial therefore has local factors P_{n_i−d_i} and factor −k_i for each selected boundary.

Fix x in the upper half-plane. Let F_i sum contributions through level i with no outgoing chosen boundary and G_i sum them with an outgoing incidence already counted at vertex i but not the edge factor. Then F_1=P_{n_1}, G_1=P_{n_1−1}, and

```math
F_i = P_{n_i} F_{i-1} - k_{i-1} P_{n_i-1} G_{i-1}, \\
G_i = P_{n_i-1} F_{i-1} - k_{i-1} P_{n_i-2} G_{i-1}.
```

The final value is F_h. Start with F_1/G_1=g_{n_1} in the upper half-plane. If R=F_{i−1}/G_{i−1} is there, then a=k_{i−1}/R has nonpositive imaginary part. The new numerator F_i cannot vanish: after dividing it by P_{n_i−1} F_{i−1}, the value is g_{n_i}−a, with positive imaginary part. Likewise for an internal i, G_i is nonzero, by dividing it by P_{n_i−2}F_{i−1} and getting g_{n_i−1}−a.

For an internal level of width m, put g=g_{m−1}. The transfer ratio is

```math
F_i/G_i = g - c/(g-a), \qquad c=(P_{m-1}^2-P_m P_{m-2})/P_{m-2}^2.
```

We prove |Im s|<Im g for either square root s of c at every upper-half-plane x, uniformly in m.

The [classical Eulerian recurrence](https://doi.org/10.1016/j.ejc.2011.10.007) A_{j+1}=(1+jz)A_j+z(1−z)A_j' gives, upon substitution,

```math
P_{j+1} = ((j+1)x P_j - (x^2+4)P_j')/2.
```

Here d w/dz=−1/(2w), d x/dz=(1+w²)/(2w³), and (1+w²)²/w²=x²+4. Taking ratios at the two consecutive indices yields

```math
g_m = g + x/2 - (x^2+4)g'/(2g), \\
2c = (x^2+4)g' - xg. \qquad (2)
```

By parity of P_j, g is odd, so its partial fractions are x−sum beta_r/(x−r) with residues beta_r>0 paired equally at poles r and −r, and possibly a pole at 0. For real x away from poles the contribution of the linear term in (2) is 4. A pole r contributes beta_r(2x²−xr+4)/(x−r)². The pole at 0 contributes positively if present; for each pair ±r, the sum of the two quotients without their common coefficient is

```math
2(2x^4+4x^2+4r^2)/(x^2-r^2)^2 > 0.
```

Thus c(x)>0 for every real x at which g is finite. This is the real-axis Turán inequality that makes the transfer work for arbitrary widths.

To turn it into the desired complex bound, fix any real λ and consider the monic polynomial

```math
Q_\lambda = P_m - 2\lambdaP_{m-1} + \lambda^2P_{m-2}.
```

The rational function g increases strictly from −infinity to +infinity on each real interval between consecutive poles, including the two unbounded intervals, as follows directly from its partial fractions. Thus g=λ has m−2 real solutions, with one pole separating each adjacent pair. At these solutions Q_λ = −c P_{m−2}. These values alternate in sign, since c>0 and the signs of P_{m−2} alternate. Their extreme signs also force a root on either side of the solutions: to the right Q_λ is eventually positive but negative at the largest solution, and at the left the monic signs of Q_λ and −P_{m−2} are opposite. This accounts for all m−1 roots, so Q_λ has only real zeros for every real λ.

If either g+s or g−s were real at an upper-half-plane x (say equal to λ), then (g−λ)²=c would give Q_λ(x)=0, impossible. At x=iY with Y very large both g+s and g−s have positive imaginary part, since g=x+O(1/x) and c stays bounded there by (2). Moving to any upper-half-plane point along a path avoiding the finitely many zeros of c, the square root can be taken continuously, so neither value can cross the real axis. At a zero of c both equal g, already in the upper half-plane. Hence indeed |Im s|<Im g throughout the upper half-plane.

The symmetric matrix

```math
\begin{pmatrix} g & s \\ s & g-a \end{pmatrix}
```

has positive definite Hermitian imaginary part, since the identical diagonal case has smallest imaginary eigenvalue Im g−|Im s|>0 and −Im a≥0 adds to the lower diagonal. Multiplying it by v=(1,−s/(g−a)) gives (g−s²/(g−a),0), so the imaginary part of v* M v, which is Im(F_i/G_i), is positive. This keeps the transfer ratio in the upper half-plane through every internal level. At the arbitrary last width only nonvanishing of F_h is needed. Thus H(z)=w^(N−h)F_h(x) cannot vanish for Im z>0. The coefficients are real and nonnegative and H(0)=1, so all roots are real and negative.

## Prior art, checks and limit of the method
**What is new here.** Real-rootedness for this family: formula (1) and the two-state transfer with the real-axis Turán bound. The single poset with h=2, two levels of size three and a perfect matching omitted is the six-element crown, covered by [Cao–Fu](https://arxiv.org/abs/2610.40496) (posted 29 October 2026); no other member of the family was located in the literature.

**Checks (review, not bundled).** Formula (1) was compared with a brute-force descent count over all linear extensions for 400 random members with up to 16 elements (all equal), and real-rootedness of (1) was confirmed by exact Sturm counts on the squarefree parts for 115 random members with heights 2 to 8, widths up to 12 and up to 65 elements; 45 of them have a repeated root, which the theorem allows.

Stanley's descent formula and consecutive Eulerian real-rootedness/interlacing are classical; for the latter one can also induct from A_{j+1}=(1+j t)A_j+t(1−t)A'_j by evaluating at consecutive roots. Unequal-index Turán expressions were studied for right-half-plane nonvanishing by [Chasse–Grabarek–Visontai](https://arxiv.org/abs/1405.1638); the argument here uses positivity on the whole real axis in the different P_j coordinate. The candidate contributions are this family and its transfer. [Cao–Fu](https://arxiv.org/abs/2610.40496) dealt with cyclically alternating crown posets, whose cover graph is a cycle; do not identify their crown convention with the complete bipartite minus perfect matching family here (the two coincide in the three-by-three cycle case). [Braun–Jal](https://arxiv.org/abs/2607.00922) treat width-two generalized snakes, not this arbitrary-height and unbounded-width family with unrestricted endpoints. Targeted searches did not locate the same matching-gap family theorem, but naming conventions and overlap with other families should be checked before a priority claim.

A simple low-width square identity is unnecessary: the real-axis Turán argument and real-pencil step remove all upper bounds on widths. The global matching restriction still matters. Arbitrary incomparabilities between consecutive ranks do not satisfy enumeration (1). When omissions share endpoints on adjacent boundaries, the inversion choices need not be independent; the transfer above does not cover that setting.
