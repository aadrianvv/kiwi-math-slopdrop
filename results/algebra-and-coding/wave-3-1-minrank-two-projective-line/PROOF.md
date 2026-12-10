> **ID:** `Wave 3.1` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2012
> **Target / Source:** [Dau–Skachek–Chee, arXiv:1202.1150](https://arxiv.org/abs/1202.1150)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Rank-one and rank-two characterizations and correctness of the coloring reduction; no formal complexity theorem. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Exact-two NP-completeness for each fixed nonbinary field, with a complete proof via fair (q+1)-colouring. Binary case: Dau–Skachek–Chee (Thms 4.7, 5.2); the fixed-field NP-completeness was already stated without proof by Maleki–Cadambe–Jafar (arXiv:1205.1483, remark after Thm 4), whose alignment subsets are the quotient classes used here.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-3-1.md)

---

# Rank-two index coding over every fixed finite field

**Proof draft; no priority claim.** Let D be a nonempty finite digraph
and q a prime power. Its scalar min-rank over F_q is at most two
if and only if its directed complement is fairly (q+1)-colorable.
A fair coloring requires that the endpoints of every arc differ
and all out-neighbors of any fixed vertex have one common color.
For every fixed q, recognizing digraphs of min-rank exactly two
over F_q is NP-complete. The field F_q is held fixed, not part of
the input. This also gives an explicit quotient graph and recovers
the large-field polynomial-time regime.

Prior comparison: [Dau–Skachek–Chee (2012 preprint)](https://arxiv.org/abs/1202.1150)
and their [2014 journal paper](https://ymchee66.github.io/home/PDF/nearextremejournal.pdf)
give the binary characterization (Theorem 4.7), binary
NP-completeness (Theorem 5.2) and NP-completeness of fair k-coloring
for each k>=3 (Theorem 5.1). The latter proof is already reusable;
the fixed-field extension here is a projective-line observation.
The original abstract's general-field phrasing does not distinguish
unbounded input field from a particular fixed nonbinary field,
whereas the theorem statement explicitly uses the binary field.
This is a short extension of existing methods; the searches
were not comprehensive enough to claim it has never appeared.

> **Credit correction (verification campaign 2026-12):** Maleki, Cadambe and Jafar
> ([arXiv:1205.1483](https://arxiv.org/abs/1205.1483), ISIT 2012; journal version
> IEEE Trans. Inf. Theory 60(9) (2014)) already define the quotient classes used below
> ("alignment subsets", §4.2), give the large-field polynomial test (Theorem 4, part 1,
> with $`|\mathbb F|\ge Z`$ classes), and **state** that deciding rate-half (i.e.
> $`\mathrm{minrk}\le2`$) feasibility is NP-complete when the field and the number of
> channel uses are fixed — as a remark after Theorem 4, without a proof. See
> "Prior work and what is new" at the end.

## Statement and definitions (added in the 2026-12 verification campaign)

**Definitions.** A digraph $`D`$ on $`[n]`$, $`n\ge1`$, has no loops and no multiple
arcs. An $`n\times n`$ matrix $`M`$ over a field $`\mathbb F`$ *fits* $`D`$ if
$`M_{ii}\ne0`$ for all $`i`$ and $`M_{ij}=0`$ whenever $`i\ne j`$ and $`(i,j)\notin E(D)`$;
$`\mathrm{minrk}_{\mathbb F}(D)`$ is the least rank of a matrix fitting $`D`$ (Bar-Yossef–Birk–Jayram–Kol:
the length of an optimal scalar linear index code for side-information digraph $`D`$).
The *directed complement* $`\bar D`$ has arcs $`(i,j)`$, $`i\ne j`$, $`(i,j)\notin E(D)`$.
A *fair $`k`$-colouring* of a digraph $`H`$ (Dau–Skachek–Chee, Definition 4.5) is a map
$`\varphi:V(H)\to[k]`$ with (C1) $`\varphi(u)\ne\varphi(v)`$ for every arc $`(u,v)`$ and
(C2) all out-neighbours of each vertex have the same colour.

**Source.** Dau, Skachek and Chee (IEEE Trans. Inf. Theory 60(3) (2014) 1515–1527;
arXiv:1202.1150) prove $`\mathrm{minrk}_{\mathbb F_2}(D)\le2\iff\bar D`$ is fairly
3-colourable (Theorem 4.7) and that deciding $`\mathrm{minrk}_{\mathbb F_2}(D)=2`$ is
NP-complete (Theorem 5.2), and state that these three results (Theorem 4.7,
Corollary 4.8, Theorem 5.2), unlike the rest of their paper, are proved only for the
binary field. The question addressed is the same problem over other fixed fields.

**Theorem (precise form).** Let $`q`$ be a prime power and $`D`$ a digraph on $`n\ge1`$
vertices. (a) $`\mathrm{minrk}_{\mathbb F_q}(D)\le2`$ iff $`\bar D`$ is fairly
$`(q+1)`$-colourable; $`\mathrm{minrk}_{\mathbb F_q}(D)=1`$ iff $`D`$ is complete.
(b) For each fixed $`q`$, the problem "given $`D`$, is $`\mathrm{minrk}_{\mathbb F_q}(D)=2`$?"
is NP-complete (under many-one reductions; $`q`$ is not part of the input). Hardness
holds already when $`\bar D`$ is acyclic, has maximum out-degree $`2`$ and no directed
path with more than two arcs. (c) Fair colourability of $`\bar D`$ with $`k`$ colours is
ordinary $`k`$-colourability of the explicit quotient graph below; in particular, for
$`q+1`$ at least the number of quotient classes, or for an infinite field, the test is
"no self-loop in the quotient" (polynomial time).

## Matrix to fair coloring, and back

A fitting matrix M has nonzero diagonal and M_ij=0 if i!=j
and D has no arc i->j. Other entries are unrestricted; any row
can be scaled to make its diagonal entry one. If rank(M)<=2, factor
M=UV with row vectors u_i and column vectors v_j in two dimensions,
padding the dimensions if needed. The diagonal condition makes each
u_i and each v_i nonzero. A nonzero linear functional on a plane has
a one-dimensional kernel. Thus all v_j for the missing arcs in a
fixed row belong to one projective line, different from the line of
v_i. Coloring by the lines of the v_i gives the fair coloring, since
there are q+1 lines in F_q².

Conversely, associate each of the q+1 colors with a distinct line
and choose nonzero representatives v_i. Where a vertex has a
nonempty out-neighborhood in the complement, take a nonzero row
functional with kernel the line of that neighborhood. It is
nonzero on v_i by the proper-color condition. If the neighborhood
is empty, take any row functional nonzero on v_i. The product matrix
fits D and has rank at most two. Rank one is possible exactly when
D is complete: for a rank-one outer product every row and column
factor is nonzero by the diagonal condition, so no entry can be
zero. Conversely the all-ones matrix fits the complete digraph.

## Explicit quotient and complexity

Force equality of j,k whenever they both belong to the same
complement out-neighborhood, and take equivalence closure. Make
an undirected graph whose vertices are the classes, with an edge
between the classes of i and j for each complement arc i->j.
Retain self-loops as contradictions. Fair coloring is exactly
ordinary coloring of the quotient by q+1 colors. (Condition (C2)
says exactly that a colouring is constant on each generating pair,
hence on each class; condition (C1) says that the endpoints of each
complement arc, hence of each quotient edge, get different colours,
which is impossible across a self-loop.) If q+1 is at
least the number of classes, absence of self-loops suffices, an
explicit polynomial large-field test.

NP membership follows from this coloring certificate. For hardness,
one can invoke Dau et al. Theorem 5.1 with k=q+1; the following is
a second direct description. Given an undirected graph X with at
least one edge, orient the notation (a,b) for each edge arbitrarily.
Construct a complement digraph on its vertices plus r_ab,s_ab for
each edge, with only arcs

```math
r_{ab} \to b,\qquad s_{ab} \to a,\qquad s_{ab} \to r_{ab}.
```

The last two arcs force a and r_ab to have the same color. The
first forces them to differ from b. Conversely, starting from a
proper k-coloring of X, give r_ab the color of a and s_ab any
different color. Thus proper k-colorability of X reduces to fair
k-colorability of this complement and hence to rank exactly two
in its directed complement, which is not complete. For every fixed
k>=3, k-colorability is NP-complete (attach a (k-3)-clique joined to
the entire original graph to reduce from 3-colorability). The
edgeless input case is trivially yes and can be sent to a fixed
yes-instance. This proves the claimed fixed-q complexity. In fact the complement
in this reduction is acyclic, has maximum outdegree two, and has
no directed path with more than two arcs, so hardness persists even
under all three restrictions.

The proof does not settle the different digraph problem at rank n-2.
For an infinite field the same argument gives the loop-free quotient
criterion without any palette bound. These observations concern
scalar linear index coding, not vector or nonlinear codes.

## Prior work and what is new

*(Section added in the 2026-12 verification campaign; all three main sources opened.)*

- **Binary field.** S. H. Dau, V. Skachek, Y. M. Chee, *Optimal index codes with
  near-extreme rates*, IEEE Trans. Inf. Theory 60(3) (2014) 1515–1527
  ([arXiv:1202.1150](https://arxiv.org/abs/1202.1150)): Definition 4.5 (fair colouring),
  Theorem 4.7 ($`\mathrm{minrk}_{\mathbb F_2}(D)\le2\iff\bar D`$ fairly 3-colourable),
  Corollary 4.8, Theorem 5.1 (fair $`k`$-colouring NP-complete for every fixed
  $`k\ge3`$, by a clone gadget from $`k`$-colouring), Theorem 5.2 (binary min-rank two
  NP-complete). Proposition 4.3 (min-rank one iff complete) is folklore. Part (b) for
  general $`q`$ follows from part (a) and their Theorem 5.1 with $`k=q+1`$; the gadget in
  this file is a second, smaller reduction.
- **General fixed fields (statement).** H. Maleki, V. R. Cadambe, S. A. Jafar,
  *Index coding — an interference alignment perspective*, IEEE Trans. Inf. Theory 60(9)
  (2014) 5402–5432 ([arXiv:1205.1483](https://arxiv.org/abs/1205.1483); ISIT 2012).
  Their "alignment relation/subsets" (§4.2) are exactly the generating pairs and classes
  of the quotient here, Corollary 1 (from Blasiak–Kleinberg–Lubetzky) is the self-loop
  criterion, Theorem 4(1) gives scalar rate half over $`\mathbb F`$ with two channel uses
  when $`|\mathbb F|\ge Z`$ (number of classes), and the paragraph after Theorem 4 states,
  without proof, that minimising the number of classes is NP-hard and hence that
  rate-half feasibility for fixed field and fixed number of channel uses is NP-complete.
  Chawin–Haviv ([arXiv:2301.00732](https://arxiv.org/abs/2301.00732), §1) still cite
  the digraph rank-two hardness only over $`\mathbb F_2`$.
- **Homomorphism view.** J. B. Ebrahimi, M. Jafari Siavoshani,
  [arXiv:1408.7019](https://arxiv.org/abs/1408.7019), Theorem 2: for every $`k`$ and
  prime power $`q`$, $`\mathrm{minrk}_{\mathbb F_q}\le k`$ iff the complement maps
  homomorphically to a fixed digraph $`H_k^q`$ (proved there for $`q=2`$, general $`q`$
  deferred to a technical report). Part (a) is the explicit $`k=2`$ form of this, with
  colours the $`q+1`$ points of the projective line.
- **What this writeup adds.** A complete, short proof of (a) for every field (the exact
  palette $`q+1`$, slightly sharper than $`|\mathbb F|\ge Z`$), and hence a written proof
  of the fixed-field NP-completeness (b) that Maleki–Cadambe–Jafar assert, with the
  degree/acyclicity restrictions. The statement of (b) is therefore not new; the
  contribution is the proof and the projective-line characterisation.

## Reproducibility

The proof uses no computation. The added script
[`checks/sanity_minrank_two.py`](checks/sanity_minrank_two.py) (**SANITY-ONLY**,
standard library) checks (a) by exhaustive search for all digraphs on at most 4 vertices
over $`\mathbb F_2`$ and at most 3 vertices over $`\mathbb F_3,\mathbb F_4,\mathbb F_5`$
(where it mainly tests the self-loop criterion, since $`q+1\ge n`$), and checks the
hardness gadget against ordinary $`k`$-colourability ($`k=3,4`$) for all labelled graphs
with at least one edge on at most 5 vertices. Commands and expected output:
[`checks/REPLAY.md`](checks/REPLAY.md).
