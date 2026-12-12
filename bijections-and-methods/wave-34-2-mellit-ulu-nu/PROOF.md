> **ID:** `Wave 34.2` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Algebra and coding · **Source Year:** 2024
> **Target / Source:** [MathOverflow 475410](https://mathoverflow.net/q/475410)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Written proof of Mellit's identity (asserted and computer-checked in MO 475410) along the Yokonuma–Hecke route Mellit indicated: the algebra eC[G]e used here is the Yokonuma–Hecke algebra, reduced by the Geck–Pfeiffer minimal-length argument to an explicit cell count. Not the requested bijection.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-34-2.md)

---

# Mellit's ULU = NU: an elementary Bruhat-cell count

**Scope.** [Mellit, MathOverflow 475410](https://mathoverflow.net/questions/475410/why-is-ulu-nu-a-refinement-of-n-qn2-n)
asks for a combinatorial or geometric proof of equality of decomposition
counts, noting a possible Yokonuma–Hecke argument. This is a
finite-field cell count with a double-coset reduction. It does not give a
direct bijection between the two fiber sets. The reduction works in the
algebra $`e\,\mathbb C[G]\,e`$ of $`U`$-bi-invariant functions, which is the
Yokonuma–Hecke algebra of $`GL_n(\mathbb F_q)`$, so it follows the route
Mellit indicates; it uses only the defining relations (proved below) and
the Geck–Pfeiffer theorem for the symmetric group, not Hecke characters.

**Statement.** For every prime power $`q`$, every $`n\ge1`$ and every
$`g\in GL_n(\mathbb F_q)`$,
$`\#\{(u,l,u')\in U\times L\times U: ulu'=g\}=\#\{(m,u)\in N\times U: mu=g\}`$,
equivalently $`|gU\cap UL|=|gU\cap N|`$; in the group algebra,
$`\underline U\,\underline L\,\underline U=\underline N\,\underline U`$.
This is exactly the identity of the source.

Let G=GL_n(F_q), U and L be the upper and lower unitriangular groups,
and N the unipotent set. Write underline X for the sum of X in the
complex group algebra. We prove that underline U underline L
underline U equals underline N underline U.

## 1. Double cosets, and the rank-one reductions

Put e=underline U/|U|, and use the algebra H=e C[G] e with unit e.
For a monomial matrix a let T_a be (1/|U|) times the indicator sum of
UaU. Gaussian elimination gives one representative of this kind per
double coset: its permutation and nonzero pivot entries are unique for
upper row and column additions. The permutation w of a has inversion
length l(w), and |UaU|=q^{l(w)}|U|. Indeed entries allowed in both U
and aUa^{-1} are upper root positions (i,j) with i<j and
w^{-1}(i)<w^{-1}(j), giving the intersection size and the index.
In particular T_a=q^{l(w)} e a e. Write l(a)=l(w).

For a diagonal t, multiplication by T_t on either side simply
multiplies the representative by t on that side. For the permutation
matrix s of an adjacent transposition (i,i+1), one has T_s T_a=T_{sa}
if l(sa)=l(a)+1. To see this, write U as the product of U∩sUs and
the sole root subgroup X={I+x E_{i,i+1}:x in F_q}. Then UsUaU is
the union of Us x a U for x in X. Under the length increase
hypothesis a^{-1} X a lies in U, so the support is exactly UsaU.
The augmentations of the product and of T_{sa} agree, which fixes the
scalar. Inversion gives the right-hand version.

Furthermore T_s^2 is a linear combination of e and the T_{ts}, t
diagonal. Its support follows from UsUsU=U(sXs)U: the zero root
parameter gives U, and a nonzero parameter reduces to a diagonal
times s by upper operations in the corresponding 2-by-2 block.
The coefficient of e is q, since the identity coefficient in
T_s^2 is |UsU|/|U|^2=q/|U|. It follows that T_s is invertible:
subtract a suitable linear combination of T_t from T_s on the
right to get T_s times that difference equal to q e. H is finite
dimensional, so a right inverse is an inverse.

Let C_L=underline U underline L underline U and
C_N=underline N underline U. Both are central in H. For C_N this
is conjugation invariance of N. For C_L, let w0 be the longest
permutation matrix (the reversal). By w0 e w0=e_L and w0^2=I,
C_L=|U| T_{w0}^2. The left and right length-additive decompositions
of w0 show that T_{w0} T_s = T_{s'} T_{w0}, where s'=w0 s w0.
In detail, write u=w0 s=s'w0; then T_{w0}=T_{s'}T_u=T_u T_s
and reorder the product. Also T_{w0} T_t = T_{w0tw0} T_{w0}.
Consequently its square commutes with these generators, and hence
with all of H.

Write τ for coefficient at identity, a trace on the group algebra.
For C=C_L−C_N, the functional f(h)=τ(Ch) is also a trace on H.
The following shows that f is determined by its values on monomial
matrices whose permutations are backward cyclic shifts on disjoint
consecutive intervals.

First apply the Geck–Pfeiffer minimal-length theorem (the Red-Min
property for S_n): any permutation can be brought to minimum length in
its conjugacy class by conjugating by simple adjacent transpositions
with nonincreasing length. Carry the monomial matrix along each move.
If l(sas)=l(a) and l(sa)=l(a)−1, write
T_a=T_sT_{sa} and T_{sas}=T_{sa}T_s, so their traces agree. If instead
l(sa)=l(a)+1, the identity T_sT_a=T_{sas}T_s gives the same conclusion
by invertibility. If l(sas)=l(a)−2, then
f(T_a)=f(T_{sas}T_s^2). Expanding the quadratic relation just proved
expresses this as a linear combination of f(T_b) with strictly shorter
permutations: the torus terms times s add one to l(sas), and e adds none.
Thus induction on length handles every decreasing move.

In minimum length, a permutation with c cycles has length n−c.
This is a lower bound since a transposition changes the cycle count by
one, and is attained by taking adjacent cyclic shifts on consecutive
intervals of the prescribed cycle sizes. In a reduced expression of
such a minimal element every transposition only merges cycles.
No adjacent generator can repeat: its endpoints have already joined
the same cycle after its first appearance and never separate.
Thus the support intervals give the disjoint cycles, each represented
by a product using every adjacent generator of that interval once.

Within each interval we can cyclically permute the reduced word and
commute disjoint adjacent transpositions to get the backward cyclic
shift (the generators in reverse index order). Indeed, relative
orders of neighboring generators specify an orientation of the Dynkin
path. Words giving the same orientation differ by commutations (they
are linear extensions of that orientation's partial order). Moving
a first generator to the back flips a source to a sink, and vice versa
for moving a last generator to the front. Any orientations of a tree
are connected by such flips: induct on the number of vertices, simulate
flips of the smaller tree after deleting a leaf, correcting the leaf
first if it blocks its neighbor's flip, then set the leaf edge as
desired. These operations are equal-length simple conjugations or
commutations, so corresponding trace values agree for the monomial
matrices, with their torus labels carried along.

## 2. A direct count on the remaining cells

The trace of C against T_a is q^{l(a)} times the coefficient of a^{-1}
in C, since C is bi-U-invariant. It suffices to show equality of the
two fiber counts on every aU where a has forward cyclic shifts on
consecutive intervals, the inverses of the representatives above.
Here 'forward' sends each column i to row i+1, with the last column
sent to row 1 in the interval.

A ULU decomposition of a corresponds to one matrix in aU∩UL:
its factorization in UL is unique because U∩L={I}. An NU
decomposition corresponds to one in aU∩N. Matrices in aU are
block upper triangular, with diagonal blocks of the same form for
each interval. The above-diagonal blocks are free. Membership in N
is equivalent to unipotence of every diagonal block. Membership in
UL is equivalent to all trailing principal minors being 1 by the
reverse Gaussian pivot criterion. For a block upper triangular matrix
this is equivalent to the same criterion separately on all diagonal
blocks: start at the last block and work backward, using the product
rule for the determinants of block triangular trailing submatrices.
It remains to compare counts within a single interval of length k.

The first row has just its nonzero last entry a_k. For i=1,...,k−1,
row i+1 has its first nonzero entry a_i in column i and arbitrary
entries to its right. This follows directly by multiplying the fixed
monomial a by an upper unitriangular matrix. All choices of the
arbitrary entries occur once. If det(a)≠1 both fibers are empty.
Assume det(a)=1. Fix all free entries outside the last column,
leaving (k−1)(k−2)/2 free fixed choices to count. The k−1 free
entries in the last column are now determined uniquely in either
problem:

* For UL, require trailing minors of sizes 1,...,k−1 to equal one,
  in increasing order. In each equation the only not-yet-set last
  column entry is the top entry of that trailing block. Its cofactor
  is a signed product of the fixed nonzero subdiagonal entries.
  Thus each is solved uniquely, and the full determinant is already 1.
* For N, put B for the bottom-right (k−1)-square block. Expansion
  by the first row yields det(tI−A)=t det(tI−B)+(−1)^k det(A).
  The cofactor of the last entry in the first row is constant because
  the remaining matrix (using columns 1 through k−1) is upper triangular
  with fixed nonzero diagonal. To obtain (t−1)^k, B must have the
  fixed monic characteristic polynomial ((t−1)^k−(−1)^k)/t.
  The matrix B is upper Hessenberg with nonzero subdiagonal and only the
  last column variable. If B has size r=k−1, the basis e_1,B e_1,...,
  B^{r−1}e_1 is independent of the last column and is triangular
  with nonzero diagonal; its last vector has nonzero last coordinate.
  Changing the last column therefore changes the image of that
  last basis vector bijectively and leaves all earlier images fixed.
  In this basis B is a companion matrix with precisely the given
  characteristic polynomial for one choice of its final image.
  Thus there is exactly one suitable last column. Size k=1 is immediate.

Both counts on the single interval are therefore q^{(k−1)(k−2)/2}
when det(a)=1, and zero otherwise. The independent block counts
agree, and Section 1 propagates the equality to every double coset.

## Prior work and what is new

- **Source.** A. Mellit, [MO 475410](https://mathoverflow.net/q/475410)
  (2024), states the identity, reports a computer check for small $`n,q`$,
  and says he thinks he has a proof via the centre of the Yokonuma–Hecke
  algebra, not written down; he asks for a combinatorial (bijective) or
  geometric proof. No answer had been posted when checked (2026-12).
- **Hecke-algebra facts.** The basis $`T_a`$ of $`e\,\mathbb C[G]\,e`$ indexed by
  monomial matrices, the relations $`T_sT_a=T_{sa}`$ for length-additive
  products and the quadratic relation for $`T_s^2`$ are Yokonuma's
  presentation of this algebra (T. Yokonuma, C. R. Acad. Sci. Paris Sér.
  A 264 (1967) 344–347); they are re-derived above.
- **Minimal-length reduction.** That a trace on an Iwahori–Hecke algebra
  is determined by its values on $`T_w`$ for $`w`$ of minimal length in their
  conjugacy classes, via conjugation by simple reflections with
  nonincreasing length, is due to M. Geck and G. Pfeiffer (*On the
  irreducible characters of Hecke algebras*, Adv. Math. 102 (1993) 79–94;
  book *Characters of finite Coxeter groups and Iwahori–Hecke algebras*,
  Oxford 2000, Thm 3.2.9 and §8.2); see also
  [Geck–Kim–Pfeiffer, J. Algebra 229 (2000) 570–600](https://doi.org/10.1006/jabr.1999.8253).
  Section 1 carries this argument over to the Yokonuma–Hecke algebra
  with torus labels; the description of minimal-length elements of
  $`S_n`$ as Coxeter elements of parabolic subgroups on consecutive
  intervals is also standard.

**What is new here** (no written proof located; not a priority
certification): a complete written proof of the identity, with the
explicit count $`q^{(k-1)(k-2)/2}`$ of both fibers on the cells of
forward cyclic shifts (Section 2) as the new computation. It is not the
bijective proof the source asks for.

## Reproducibility

The proof uses no computation and none is bundled (**NONE**). During
the 2026-12 review the identity was checked by brute force for
$`(n,q)=(3,2),(3,3),(4,2)`$ (all cosets $`gU`$; not bundled).
