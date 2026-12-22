# Referee report: `thomas/PROOF.md` (stable case of Thomas's conjecture)

*AI-generated review (22 December 2026). Independent of the author, but not a human peer review and not a formal verification.*

## Verdict: CORRECT, with small presentational fixes

I looked for an error in every step and found none. Theorem A (stable, homogeneous in a finite relational language) and Theorem A′
(ω-categorical, ω-stable, interpretable in (Q;<)) follow from the written argument plus the cited theorems (C1) and (C2).
No gap needs a new idea. The fixes are listed in section 4. I found no earlier proof, but two sources could not be read (section 5).

## 1. Statement

* **Bodirsky–Bodor, arXiv:1810.05657, Section 10** (read in full text): "Do ω-stable homogeneous structures with finite relational signature in general satisfy
  Thomas' conjecture, i.e., do they have finitely many reducts up to interdefinability?" and "Let K_= be the class of all structures with a first-order
  interpretation over (N;=) … Do the structures in K_= satisfy Thomas' conjecture?" Theorems A and A′ answer both positively, as claimed.
* The same paragraph also asks whether the model companion of a structure in K_= is in K_=. The proof does not address that, and does not claim to.
* The paragraph then asks "the same question for the model-complete cores of structures in K_=". As far as this means Thomas's conjecture, A′ covers it too: these cores lie in Lachlan's
  class (arXiv:2512.21278, Cor. 5.3) and hence are interpretable in (Q;<). The draft could say so.
* Thomas's question also appears as Problem 25 in Cherlin's 1992 problem list, and is still listed as open in general in Cameron, arXiv:2602.22181, Question 8.1.
* **Known infinite example.** Bodor–Cameron–Szabó (arXiv:1609.07694): F_p^ω with a constant is ω-stable and ω-categorical. It is outside both theorems: it has a strictly minimal projective/affine set, so it is not in 𝔇,
  not interpretable in (Q;<), and not finitely homogeneous in a relational language. In the proof it fails at purity (3.2, 3.5(c)); its infinite chain consists of Reed–Muller-type groups acting on the cosets of ⟨C⟩, the
  situation Theorem B excludes over Q. The other example there, the atomless Boolean algebra, is unstable.
* **Known lists.** The pure set (1 reduct), the pure set with a constant (2), and the k-subsets of N (Sym is the only proper closed overgroup; Thomas 1996, quoted in arXiv:2501.03789) are consistent. This is a weak test, since the theorem
  only asserts finiteness.
* **Consistency with linear results.** Evans (arXiv:2603.29606) notes that infinite length of a permutation module over a finite field would refute Thomas's conjecture. For (N;=) and (Q;<) finite length is a published theorem
  (references in arXiv:2605.21681), which agrees with Theorem B for abelian fibres.

## 2. Steps rederived

| Step | Result of my check |
|---|---|
| §1 topology and limits | Correct. Convergence of orbit equivalence relations; the limit system has the extension property, so back-and-forth gives a closed overgroup with exactly those orbits. An infinite X gives distinct K_i → H, and passing to ⟨K_i,H⟩ reduces to (Above) and (Below). |
| 2.1 coordinates | Correct. Uses ⟨G_(A),G_(B)⟩ = G_(A∩B); stated without proof, proof in section 4 below. |
| 2.2–2.3 pull-back, canonisation | Correct. Product Ramsey is applied to finitely many colourings; closedness and compactness of E are used properly. |
| 2.4 Step 1 | Correct. y_I(A)=1 unless I ⊆ A, and at level k only the factor I = A∩C′ survives, so the order of the product does not matter even for nonabelian fibres. |
| 2.4 Step 2 (rounding) | Correct. The induction on (size of S, sum of labels) works: ρ_S never increases a label, so a support treated earlier can only round onto S if it equals S. At most 2N extra points are used, uniformly in y and C. Finiteness follows since E∩Θ is a G_(c)-invariant subset of a set with finitely many G_(c)-orbits. |
| 3.1 | Correct. Definability of types by a Morley rank condition; the partial map on S∪C extends one element at a time. |
| 3.2 | Correct, including that N_(b) induces Sym(F∖F(b)) while fixing F(b) pointwise. |
| 3.3 matching | Correct. The three-conjugate argument gives β_{b′}(x)=β_{b″}(x) whenever both are defined, hence f′ ∈ dcl(s,y,f). A finite-to-finite ambiguity between two pure fibres is impossible. |
| 3.4 | Correct. s need not be chained; the predecessor y of ζ_i is in dcl(Z), which is what 3.3 needs. |
| 3.5 | Correct. (a) needs only one-basedness and finite U-rank; (b) terminates because U drops by 1 each time; (c) 2-transitivity forces U-rank 1, then primitivity forces strong minimality, then 𝔇 gives purity. |
| §4 tower, 4.1, 4.2 | Correct. s̄ may contain chained elements outside S′; the proof allows it. Alternative (i)/(ii) and ≈ depend only on orbits on pairs. |
| 4.3 | Correct. Infinite-type layers have no nontrivial continuous finite quotient; in finite-type layers every closed Y′ between ker θ and Y_m is normalised by G_(s̄), so Theorem B applies. The hypothesis that L contains the image of G_(s̄) is really used. |
| 5.1 | Correct in both directions. For K_i ≤ H the fibres are pure in K_i by 3.5(c), because one orbit on triples (t,f₁,f₂) is preserved for large i. |
| 5.2, K_i ≥ H | Correct. After passing to a constant kernel U all K̂_i equal ĤU. |
| 5.2, K_i ≤ H | Correct. N* depends only on R and s̄, not on i, so s̄′ is chosen before i; then v ∈ V is matched on s̄∪s̄′∪F_s̄ by some k ∈ K̂_i, which gives V=U on F_s̄. |

**Hypotheses for an arbitrary closed overgroup H (the point I expected to fail).** The proof never assumes that H is the automorphism group of a finitely homogeneous structure. It needs only that its canonical structure, and
that of each K_i, is in 𝔇. This holds: a reduct of an ω-categorical ω-stable structure interpretable in (Q;<) has the same three properties, and Theorem 5.2 of arXiv:2512.21278 ((2)⇒(3)⇒(1), from Lachlan 1987, Thm 4.6) has no
homogeneity hypothesis. (C2) also holds for all ω-categorical ω-stable structures.
A direct reason that strictly minimal sets in 𝔇 are pure: otherwise, by the Cherlin–Mills–Zilber theorem, an infinite affine or projective space over F_q would be interpretable in (Q;<) with parameters. That is impossible by
growth: structures interpretable in (Q;<) have at most n^{O(n)} orbits on n-tuples, while these spaces have at least q^{cn²}.

**Uniformity in i.** Finitely many "for all large i" conditions are used: one bounded arity for S to make sense, triples and pairs for each infinite layer, and one n depending on (s̄, v) in 5.2. In 5.2 the last bound changes with v, but U is
constant on the subsequence, so V=U follows. No infinite intersection of thresholds is hidden.

## 3. Search for counterexamples; computations

* The author's `check_theoremB.py` reruns as described. It tests the two factorisation steps, not the statement.
* `check_theoremB_independent.py` (this folder; about 4 minutes on the shared machine, ends with `ok`) tests the *statement* of Theorem B on finite restrictions.
  * Fibre group S₃, N=1: 12 invariant closed groups come from elements canonical over ≤2 points. Groups generated by random elements over 3, 4, 5 points give no others, and each is generated by the ≤2-point elements it contains.
  * Fibres F₂ on pairs: 8 invariant closed submodules; random and structured elements over 5 and 6 points give no others. By hand I get the same 8: 0, constants, f(min), f(max), f(min)+f(max), that plus constants, f(min)+g(max), everything.
  * These are truncations to 3–5 points with random sampling, so they are evidence and not proof.
* By hand I tried to break 3.3 with two-valued matchings between pure fibres, 3.4 with elements algebraic over a set but over no single member (this occurs in vector spaces, not over pure fibres), and (Below) with descending finite-index subgroups K_i of H=(Z/2)≀Sym(N).
  The last do not exist above Aut(M): a finite-index open subgroup containing the image of G is constrained by 4.3.

## 4. Fixes suggested (none affects validity)

1. **2.1**: prove ⟨G_(A),G_(B)⟩ = G_(A∩B). Short proof: G_(A∩B) is a product over the gaps of A∩B, so assume A∩B=∅ and induct on |A|+|B|. Let K be the generated group, a the largest point of A∪B, say a∈A, p=max(A∖a), b=max B (−∞ if empty).
   In K₀=K∩G_(A∖a) the orbit of a contains (max(p,b),∞), by G_(B∪A∖a). For a′>a in this orbit, a conjugate of G_(A) shows G_((A∖a)∪{a′}) ≤ K₀, and this is transitive on (p,a′). So the orbit is (p,∞), and as G_(A)≤K₀, K₀=G_(A∖a). Continue by induction.
2. **C1**: Theorem 5.2 of arXiv:2512.21278 has "ω-stable" in the items about reducts of homogeneous structures. That a *stable* finitely homogeneous structure is ω-stable needs its own citation: Lachlan 1984, also stated in Simon,
   arXiv:1807.07102, Section 8. Interpretability in dense linear orders is credited to Lachlan 1984 in Onshuus–Simon, arXiv:2107.02727.
3. **C2**: one-basedness is not the wording of the 1985 paper; add a textbook reference (e.g. Pillay, *Geometric Stability Theory*).
4. **§1**: say why (Q;<,e) is interpretable in (Q;<) without parameters. It is finitely many copies of Q and finitely many points in a definable order; the copies can be coded by equality patterns of tuples, the points as one-class quotients.
5. **4.1**: Y is closed because N_(s̄)|_{S′∪T} is closed (3.1(b)) and Y is the pointwise stabiliser of S′ in it. The text cites 3.1(b) only.
6. **Priority paragraph**: mention that Thomas 1996 already settled the k-subset actions without constants.

## 5. Priority

I found no published proof of the stable case.

* Bodirsky–Bodor 1810.05657 poses it as open ("might be very ambitious"). Bodor 2011.08793 covers monadically stable structures; 2507.16985 covers the class S, whose stable members are monadically stable. Both state narrower results.
* Simon 1807.07102 (Section 8) recalls what is known for stable finitely homogeneous M: ω-stable, interpretable in a distal finitely homogeneous structure (Lachlan 1987), quasi-finitely axiomatizable (Hrushovski 1989). Nothing about finitely many reducts.
* Cherlin–Hrushovski, *Finite Structures with Few Types*, Chapter 7 and Theorem 3 (text searched; Section 7.5 read in part): reducts of Lie coordinatizable structures are weakly Lie coordinatizable. This is closure of the class, not finiteness of the number.
* Bodirsky–Bodor–Marimon 2512.21278 (Dec 2025) studies exactly this class; a text search finds no mention of Thomas's conjecture. Evans 2603.29606 (Sept 2026) and Yang–Bojańczyk–Klin 2605.21681 (July 2026) treat the conjecture as open and do not mention a stable case.
* Lachlan's ICM survey: a text search finds no mention of reducts.

## 6. Not checked

* Full texts of Lachlan 1984 and 1987, Cherlin–Harrington–Lachlan 1985, Cherlin–Lachlan 1986 and Hrushovski 1989. I relied on how later papers quote them.
* Lachlan's 1996 survey *Stable finitely homogeneous structures* (paywalled) and Bodor's thesis (download failed). **The survey is the likeliest place for an earlier remark on reducts; someone with access should look before a novelty claim is made.**
* My web and arXiv searches were by keyword only, and the arXiv listing queries returned mostly unrelated papers.
* No formal verification, and no end-to-end computation of a full lattice of reducts.
