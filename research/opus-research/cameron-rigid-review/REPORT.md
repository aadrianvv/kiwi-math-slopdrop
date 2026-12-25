# Referee report on `../cameron-rigid/PROOF.md`

*AI-generated referee report, 25 December 2026. This is not a peer review by a human expert, and nothing here is formally verified.*

I assumed there was an error, rederived every step by hand, read the sources, and wrote an independent script. I found no gap. The repairs listed at the end concern wording only.

| Claim | Verdict | Novelty |
|---|---|---|
| 1. Q10.2: Aut(M) is simple | **Correct.** The reservation about Li's theorem can be dropped: I checked Li's proof line by line, and the step deferred to Tent–Ziegler is written out in (c) below | No earlier answer found |
| 2. Q10.3 | **Correct** | No earlier answer found |
| 3. [CL] §5(b): not simple | **Correct** | No earlier answer found; the idea is standard for trees |
| 4. Q2.3 | **Correct** for every k ≥ 2 (k ≤ 1 is impossible) | No earlier answer found; it is a small variant of Cameron's own example |

[AH] = arXiv:2602.22181v1. [CL] = arXiv:2512.05684v1. For [CL] I also opened the published version, Electron. J. Combin. 33(3), P3.13.

## (d) The sources

**Q2.3**, [AH] §2. Context: "One can make a silly example where these concepts differ … ρ(x, y, z) holds if x, y, z are all distinct and x < y … there are two ρ-isomorphisms between any two sets of size 2, only one of which extends to an automorphism." The question:

> "Is there a weakly homogeneous infinite structure M for which, for every k, there is an isomorphism between two k-element substructures which does not extend to an automorphism of M?"

- Weak homogeneity, from the introduction: "if two finite induced substructures are isomorphic, then some isomorphism between them can be extended to an automorphism".
- Read literally, "every k" includes k = 1. That case is impossible, because the only map between isomorphic one-point substructures must extend. So k ≥ 2 is the only sensible reading, and the text says so.

**Q10.2**, [AH] §10. Context: "Let C be such a class [a Fraïssé class of rigid structures] and M its Fraïssé limit. Then Aut(M) is a torsion-free group … From now on I also assume that M has no reduct which is a total order." The question:

> "Are there examples where Aut(M) is a simple group?"

- "Rigid" means no non-trivial automorphism.
- §10 states no language condition. Theorem 9.1 of [AH] and all of [CL] assume a finite relational language. M has one, so the example qualifies on either reading.

**Q10.3**, [AH] §10. Note 1 says M always has a tournament reduct. "I will call a ternary relation which distinguishes one of its three arguments an AM-relation." Note 2 says M always has an AM-relation reduct. The question:

> "In our first example, the tournament and AM-relation suffice to make the structures rigid; presumably this is not true in general. Find examples."

- Theorem 3 of the text handles every choice of tournament and AM-relation reduct at once, which is stronger than what is asked.

**[CL] §5(b)**. The wording is the same in the preprint and the journal version:

> "The Fraïssé limit of the structure constructed in Section 3 has automorphism group which is torsion-free but not extremely amenable. This group could be investigated further. In particular, does it have any properties related to amenability? Is it simple? What are its reducts?"

- Section 3 constructs the class of finite sets "carrying both a tournament and a C-relation, these being chosen independently", with rooted *binary* trees. This is the structure of Theorem 2.
- [AH] §10 defines C₁ ⊙ C₂ as independent superposition of two classes with strong amalgamation.
- The text answers only "Is it simple?", and says so.

Each claim answers its question as posed.

## (e) Basic facts about M

- **Fraïssé class.** A one-point extension of a D-structure is a choice of edge of the tree. Two new points on the same edge can be attached at different nodes, so amalgamation is strong. The tournament and the choice function on triples have free choices on new sets. The superposition therefore has strong amalgamation, and joint embedding holds.
- **Rigidity.** Take an automorphism of prime order p.
  - p = 2: it swaps two points and so reverses an arc.
  - p = 3: a 3-orbit is preserved but its chosen point moves.
  - p ≥ 5: it acts on the tree, fixes a vertex (odd order rules out inverting an edge), then fixes the at most three neighbours of each fixed vertex, and so is trivial.

  This is correct. The author's "715 structures" are a random sample (n ≤ 6), not an exhaustive check. My script checks the case p ≥ 5 exhaustively for n = 5, 6, 7: no permutation of order 5 or 7 preserves any of the 15, 105, 945 trees.
- **No total-order reduct.** By homogeneity G is transitive on arcs. An invariant total order would therefore be T or its reverse, but T contains 3-cycles. Correct.

## (b) §4.3: Lemmas 4.1 and 4.2

**The old error is gone.** I looked for every use of "both ends fixed, so the nodes between are fixed". The text warns against it and never uses it. The only passage from ends to interior is the definition of "solid" (all nodes in between are fixed). Passages from interior to ends use Lemma 4.1(i), which is proved.

**Lemma 4.1**

- **(i)** If m is the median of r₀, s, gs, then (r₀,s) ∩ (r₀,gs) is an initial segment ending at m. Fixed nodes close to s force m = s. Doing the same for g⁻¹ gives the contradiction. The leaf case is fine.
- **(ii)** Correct. The use of (E) with F = {y, gy} is legitimate because gy ≠ y and both lie outside W. "All leaves of W fixed implies all nodes of W fixed" needs three leaves of W with a given median; they exist because the segment from the vertex of W to the node has hanging cones inside W.
- **(iii)** Correct. V ∪ {t} is connected and avoids gt, so V lies in the component of t in the tree minus gt. gV is a different component there.
- **(iv)** I redid all the betweenness statements.
  - From gt₁ ∉ gQ₂ ∋ t₂ we get gt₂ ∈ (t₂, gt₁).
  - From t₁ ∉ P₂ ∋ gt₂ we get t₂ ∈ (t₁, gt₂).
  - If t₂ ∈ Q₁, the order is gt₁, t₁, t₂, gt₂.
  - If t₂ ∈ P₁, then gt₁ ∈ (t₁, gt₂).
  - Both cases contradict the first line. t₂ cannot lie in the cone at t₁ that contains m.

**Lemma 4.2**

- *The conditions do the job.* u is fixed by [g,h] iff h(gu) = g h(u), and (N1) forbids exactly this. The conditions are symmetric under f ↦ f⁻¹ with the same g, so "back" steps are covered.
- *(N1).* A violation created by the new pair (s,m) either has gs = s and gm = m, which (N2) excludes, or puts m in g^{±1}(old vertices). So finitely many m are forbidden.
- *Case 1* (one of e, f(e) solid). Correct in both directions, including s ∉ Φ with m ∈ Φ.
- *Case 2.* s, m ∉ Φ̄, so by (i) no part of either edge is solid.
- *Case 3.* If (u,s) is solid then u ∈ Φ̄, so u* ∉ Φ̄ by (N2), so fixed nodes do not accumulate at u*, and m can be placed in a free initial piece. (m,v*) is not solid because m ∉ Φ̄. (s,v) is not solid because e is not.
- *New edge (s,x).* If it is solid then s ∈ Φ, so m ∉ Φ, and (iv) applies in the hanging cone. Otherwise y not fixed is enough.
- *Start.* A free cone exists by (ii) and (iii). There are no nodes yet, so (N1) is empty.

## (f) Group theory

- **Lemma 4.3** (no finite orbits). Correct. Each new pair has no V-link (forth step) or no U-link (back step) to itself or to earlier pairs. The node and the leaf added together are never linked to each other. In the cyclic sequence of length 2n every term is V-linked to one neighbour and U-linked to the other. For n = 1 the two terms are linked to each other both ways. The last-added pair gives the contradiction.
- **From stabilisers to G** (§4.6). Primitivity is not needed. The text shows directly that K acts transitively on arcs with prescribed disjoint endpoints: the map (a,a′,x,y) ↦ (b,b′,x,y) is an isomorphism, because D(aa′|xy) and D(bb′|xy) hold and c takes the values x or y on every mixed set. Two such steps and G_{aa′} ≤ K give q ∈ K. Correct. The disjointness of {b,b′} from {e,e′} needed for l′ is assumed.
- **Lemma 4.6.** k fixes a, a′ since h fixes a, a′, ga, ga′. The identity k⁻¹ = g⁻¹[g⁻¹,h]g is right, and A₀ is the same set for the data (g⁻¹; ga, ga′). Transport by g⁻¹ is right. The reduction from arbitrary tuples to tuples of distinct new points is right, because ⊥ depends only on A∖B⁺ and A ∪ B⁺.

## (c) Li's theorem and its hypotheses

**Statement** (arXiv:1911.08540v1, Theorem 1.2): "Suppose M is a countable structure with a stationary weak independence relation and g ∈ Aut(M) is such that g and g⁻¹ move both almost R-maximally and almost L-maximally. Then any element of G is a product of eight conjugates of g."

**Hypotheses.**

- M is a homogeneous structure in a relational language (assumed throughout Li's §2). Free amalgamation, transitivity, finiteness of the language and symmetry are not assumed.
- Definition 2.1 requires invariance, two-sided monotonicity, two-sided transitivity, two-sided existence, and two-sided stationarity.
- Definition 2.3: g moves almost R-maximally if every n-type over every finite X has a realisation a with a ⊥_X g(a). For L-maximally the condition is g(a) ⊥_X a.
- Existence and stationarity over B = ∅ are included, so this is not the "local" notion.

§4.1 of the text reproduces these definitions correctly. The later version in Li's thesis, quoted as Fact 1.4 in arXiv:2603.27890, needs only that g itself moves both ways, with 16 conjugates of g^{±1}. With that version the k⁻¹ part of Lemma 4.6 would not be needed.

**Verification for N = (M,a,a′).**

- N is homogeneous after substituting the constants. The unary predicates for a and a′ handle points equal to a or a′.
- Both equivalences in Lemma 4.4 are correct. After A ⊥_B C, elements of A stay attached at the same node, in the lowest part of the edge. Elements of C stay in the highest part after adding A.
- Existence and stationarity: conditions 2 and 3 determine exactly one amalgam. The value c(S ∩ (A ∪ B⁺)) always lies in S.
- Condition 1 passes through both equivalences.
- My script confirms the tree part exhaustively: both equivalences on all 27 888 labelled trees with at most 6 leaves, and exactly one independent amalgam for each compatible pair of types in 8 size patterns with up to 7 leaves.
- Only c(S) for S meeting both sides is constrained, and N has two named points, so B⁺ always spans an edge. Naming one leaf would not give an orientation of the edges.

**Li's proof.** I checked Lemmas 2.4, 2.5, Proposition 2.6 (all six steps), Lemmas 2.7, 2.9, and Propositions 2.10, 2.12. They are correct up to misprints. The use of the four conjugates is consistent: g₁ and g₄⁻¹ need L-maximality, g₂⁻¹ and g₃ need R-maximality.

**The step deferred to Tent–Ziegler, written out.** Let φ: G⁴ → G, φ(h₁,…,h₄) = g^{h₁}⋯g^{h₄}. By Proposition 2.12, for every non-empty open U the set φ(U) is dense in some non-empty open set.

1. *φ(G⁴) is not meagre.* Otherwise φ(G⁴) ⊂ ⋃Fₙ with Fₙ closed and nowhere dense. By Baire's theorem in G⁴ some φ⁻¹(Fₙ) contains a non-empty open U. Then φ(U) ⊂ Fₙ is dense in no non-empty open set, a contradiction.
2. *Conjugation on G is topologically transitive.*
   - Let p: ā → ā′ and q: b̄ → b̄′ be finite partial isomorphisms. By existence, replace q by a conjugate so that āā′ ⊥_∅ b̄b̄′.
   - By monotonicity ā, ā′ ⊥_∅ b̄, and by stationarity āb̄ ≡ ā′b̄.
   - Likewise ā′ ⊥_∅ b̄, b̄′ gives ā′b̄ ≡ ā′b̄′.
   - So p ∪ q is a partial isomorphism, and it extends to an element of G. Hence any two non-empty open sets U, V satisfy U ∩ V^x ≠ ∅ for some x.
3. *φ(G⁴) is comeagre.* It is analytic, so it has the Baire property, and it is conjugation invariant. By 2 and the topological 0–1 law it is meagre or comeagre, and by 1 it is not meagre.
4. *Conclusion.* If C = φ(G⁴) is comeagre and x ∈ G, then C ∩ xC⁻¹ ≠ ∅, so x ∈ C·C. Every element is a product of eight conjugates of g. ∎

So Theorem 4 rests on nothing unpublished that I have not rederived.

## (a) §4.5, Lemma 4.5

- **Data fixed first.** gkX = f⁻¹(g f(X)) ⊂ A holds once A ⊇ X ∪ gX and B ⊇ f(X) ∪ gf(X). The germs δⱼ are defined for the same reason.
- **Order of choices.** Cⱼ (Step 1) depends on f only. Jⱼ (Step 2) depends on C. x̄ (Step 3) depends on J. C′ⱼ ⊂ Cⱼ (Step 4) depends on x̄ and gx̄. J′ⱼ (Step 5) depends only on f and g on the image side. z̄ depends on J′, and w̄ on everything. Nothing chosen later is used earlier, so there is no circularity.
- **Acyclicity.** i → j means f(γᵢ) = g f(γⱼ). A cycle of length d (including d = 1) gives gᵈ f(sᵢ) = f(sᵢ), a finite orbit on leaves or nodes, which Lemma 4.3 excludes. The relation is injective and functional both ways, so an order of choice exists, with J′ⱼ before J′ᵢ.
- **Order of the groups on each edge.** On an edge E of tree(A) there is at most one i with E(γᵢ) = E and at most two j with E(δⱼ) = E, one for each end.
  - If δⱼ = γᵢ, then i → j. Step 2(a) gives Jᵢ before Cⱼ, and Step 5 gives J′ᵢ before gJ′ⱼ.
  - If δⱼ is the opposite germ, Step 2(a) and the "halves" give the same order on both sides.
  - Two C's on one edge are handled by Step 1 and the halves.

  The segments are disjoint, so the tree of f₁ is an isomorphism.
- **Condition (1) against the partial isomorphism.** f₁ prescribes c on subsets of A ∪ x̄ ∪ w̄. The sets in (1) meet gx̄, and gx̄ ∩ (A ∪ x̄ ∪ w̄) = ∅ because x̄ ∩ g⁻¹A = ∅, x̄ ∩ gx̄ = ∅, and w̄ avoids gx̄. So no set is prescribed twice. Choosing the entries of w̄ one at a time, the prescribed value always lies in S. This includes the sets {gx, w, w′} in the second statement, where the value is c{w,w′}, fixed at the same moment.
- **Step 8.** hw̄ = gz̄ gives kx̄ = g⁻¹w̄. gJⱼ lies in the lowest part of geⱼ by Step 2(b). Each element of gkX ∪ w̄ attached on geⱼ is above it, in all four cases of the text. Condition 3 for sets missing w̄ is the g-image of the condition in Step 3.
- **Second statement.** With the top germs in place of the bottom ones the same argument works. The germ at the leaf a′ causes no problem.
- **Stability.** The conclusion holds for every h extending f₁, so it survives later steps of the chain, and all (X,p), both sides, and both g and g⁻¹ can be interleaved.

Conclusion: correct.

## (g) Claim 3

- **Subgroup.** The nodes above v form a chain, and two nodes have a common upper bound w. So if g and g′ fix everything above v and v′, both fix everything above w. Conjugation by q replaces v by qv. N is a normal subgroup.
- **Proper.** The pair (xₙ, yₙ) with a∨yₙ > a∨xₙ, both above the finite tree, extends any finite partial isomorphism fixing a. Every node v lies below some a∨mₙ < a∨xₙ, and a∨xₙ is moved. Correct.
- **Non-trivial.** I checked the invariant "good" and its inverse. In the case u = a∨x ≥ v₀, u is not a node of the image tree: a∨f(d) = u ≥ v₀ would give a∨d = u. The leaf y in the hanging cone at u with prescribed arcs exists by homogeneity. The union fixes every node ≥ v₀ and moves x₀.
- **No conflict with claim 1.** Lemma 4.1(ii) says that a non-trivial automorphism of the *other* structure cannot fix all nodes of a cone. Here only a chain of nodes is fixed, and the cones hanging on it are moved.
- **Comparison with the literature.** For automorphism groups of semilinear orders, normal subgroups are studied by Droste, Holland and Macpherson ("Automorphism groups of homogeneous semilinear orders: normal subgroups and commutators", Canad. J. Math. 43 (1991), and the earlier papers I, II in Proc. London Math. Soc.). N looks like the analogue of their subgroups of automorphisms trivial above a point. I saw only summaries of these papers. The adaptation to the leaf set with a tournament is routine but not covered by them, as far as I could see.

## (h) Claim 2

My script runs over all 36 choices of (T,R) on ℤ₅ that commute with x ↦ x+1 on the four orbits of 2- and 3-subsets. Each has automorphism group exactly C₅. With each of the 15 D-structures the group is trivial, as it must be. Since D is empty on triples, G-orbits of triples from X are determined by (T,R). So α preserves every G-invariant relation of arity ≤ 3 on X. Correct.

## (i) Claim 4

x < y iff ∃w ρ(w,x;y), so Aut(M) = Aut(ℚ,<). Any two k-sets are conjugate, and the transposition of the two least points preserves ρ on S but not <. By script, |Aut(S)| = 1, 2, 2, 2, 2, 2, 2 for k = 1,…,7. Correct.

## Scripts

`review_check.py` (this folder; standard library; trees are coded by splits, sharing no code with the author's script). It took about 20 seconds.

```
$ python3 -I review_check.py
rigidity n=5: 15 trees, 24 permutations of order 5 or 7, none preserves a tree
rigidity n=6: 105 trees, 144 permutations of order 5 or 7, none preserves a tree
rigidity n=7: 945 trees, 1224 permutations of order 5 or 7, none preserves a tree
5-point example: 36 equivariant (T,R) on Z_5, each with automorphism group C5; with each of the 15 D-structures: trivial
Q2.3 k=1: |Aut(S)|=1; Q2.3 k=2: |Aut(S)|=2; ... k=7: |Aut(S)|=2;
transitivity+monotonicity, both sides, exhaustive on <=6 leaves: 27888 labelled trees (20756 independent)
existence+stationarity ... (8 lines) exactly one independent amalgam each
```

I also ran a copy of the author's `check.py`. It passes, in about 2.5 minutes, with the printed output as stated.

## Literature

**Searched**

- *Citations (OpenAlex).* [AH] is cited only by arXiv:2610.25022. [CL] is cited only by [AH].
- *arXiv:2610.25022* (Sutherland, countably infinite B-groups). I downloaded the full text and searched it for the relevant terms. It cites [AH] only in connection with B-groups and does not treat §10 or Q2.3.
- *arXiv API:* author Lashkarighouchani; rigid + Fraïssé; simplicity of automorphism groups of homogeneous structures; stationary weak independence; dendrites; meet-trees.
- *zbMATH Open API and Crossref:* a few queries each.
- *General web search*, and web search restricted to hexagonmath.org and zenodo.org.
- *Cameron:* a search of the blog for "rigid", the blog post of 8 December 2025 (through search summaries), and the talk of 22 January 2026.

**Nearest work found**

- arXiv:2603.27890 (Bernert–Sullivan–Winkel–Yang): the method of naming constants to get a SWIR. Its examples are hypertournaments, the semigeneric tournament and other oriented graphs, not rigid classes.
- arXiv:1908.05249 (Calderoni–Kwiatkowska–Tent): simplicity for order and tournament expansions of free amalgamation structures. The ages with a tournament are not rigid; three unrelated points on a 3-cycle have an automorphism.
- arXiv:2310.07614 (Kaplan–Riahi–Rodríguez Fanlo, J. Algebra 677 (2025)): simplicity for generic meet-tree expansions of free structures, also not rigid. This should be cited, as it is the closest result combining trees with a second structure.
- arXiv:1801.09787 (Duchesne–Monod–Wesolek, kaleidoscopic groups): includes simplicity results for permutation groups on dendrites. I read the abstract only. It is relevant background for the group of the bare D-relation.

**Novelty per claim.** I found no earlier answer to any of the four questions. Claim 1 appears to be new and is the substantial one. Claims 2 and 4 are short observations. Claim 3 is a routine transfer of a known idea to this group.

**Not reached or not opened**

- Several zbMATH and Crossref queries returned no usable answer, and some OpenAlex title searches were rate limited.
- Cameron's problem page on the QMUL server gave no response.
- Not opened: the full texts of Droste–Holland–Macpherson; Li's thesis (quoted here from 2603.27890); Lashkarighouchani's thesis (St Andrews, 2025). The thesis is the source of the [CL] §3 example, so it is the most likely place for an overlooked remark on claim 3.

## Suggested edits (none affects correctness)

1. State Theorem 4 without the reservation, by including the four-step argument in (c), or at least mention that Li's thesis contains the full theorem.
2. N denotes the normal subgroup in §2, the structure (M,a,a′) in §4.4, and (in script type) the set of nodes. Rename one of them.
3. In §5, say that item 2 of `check.py` is a random sample.
4. In §6, add arXiv:2310.07614, and note that 2610.25022 has now been opened and is unrelated.
5. For Theorem 1, move the remark that k ≤ 1 is impossible into the verdict line, since the question says "every k".

## What I did not check

- No computer test was made of the back-and-forth constructions (Lemmas 4.2, 4.3, 4.5). I checked them by hand only.
- The basic theory of D- and C-relations (the relation determines the tree) was taken from Adeleke–Neumann.
- The standard descriptive set theory used in (c) (Baire's theorem, analytic sets have the Baire property, the topological 0–1 law) was used without proof.
