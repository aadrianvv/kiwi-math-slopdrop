---
id: Wave 3.8
rank: 49
path: results/posets-and-topology/wave-3-8-stacked-filling-double-suspension-counterexample/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — builds on Murai–Nevo Example 6.2 (B * simplex) and Cannon's double suspension; Adiprasito–Benedetti Thm B is the closest related (non-sphere boundaries)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The k-fold suspension of a Poincaré-sphere-minus-ball joined with a simplex gives, for every d ≥ 6, a topological (non-PL) sphere with h₂ = h₃ and char-0 WLP whose canonical filling Δ(d−3) is not a ball, answering MN Q6.6 negatively; argument checked, credit and statement sections added.
---

## 1. Statement reviewed

For every d ≥ 6: a simplicial Δ ≅ S^(d−1) (topologically), h₂ = h₃, WLP over ℚ, with Δ(d−3) a
homology d-ball with boundary Δ that is not homeomorphic to a ball. Source: Murai–Nevo,
arXiv:1203.1720v2 (fetched), Question 6.6 at the end of §6: "With the same notation as in Theorem
1.3, is it true that if Δ is a triangulation of a sphere then Δ(d − r) is a triangulation of a
ball?" Theorem 1.3's notation: homology (d−1)-sphere with WLP in char 0, 1 ≤ r ≤ d/2, h_{r−1} = h_r.
The entry takes r = 3 (h₂ = h₃), which needs d ≥ 6 — consistent. One counterexample answers the
question; the following PL sentence ("plausible … PL-ball") is a separate remark, correctly
excluded in the header. The "Q6.6" numbering is the arXiv one; I could not check the Acta
numbering. Header scope line accurate. Added a Statement section quoting the question.

## 2. Correctness

Read in full: §1 (link computation in a join; interior faces of K = B * D contain D and an interior
face of B, hence ≥ 2 vertices of B since B has no interior vertices, so dim ≥ k+2 = d−2, i.e. K is
2-stacked; MN Thm 2.3(ii) with r = 3 ≤ (d+1)/2 then gives K = Δ(d−3) — hypotheses checked against
the fetched statement). §2: subdivision identity (∂B*u*∂D) ∪ (B*∂D) = (B ∪ u*∂B) * ∂D, hence
|Δ| = Σ^k H, k ≥ 2, a sphere by Cannon; non-PL via the link B ∪ v*∂B ≅ H of a facet of ∂D.
Recomputed the h-polynomial gluing h_Δ = h_B(1+…+t^k) + t^{k+1} h_{∂B} (codimension-one
inclusion–exclusion), the counts f₂ = 2f₃ + f₀ − 2, f₁ = f₃ + 2f₀ − 3 and h₃(B) = −4 + 3f₀ − 2f₁ + f₂ = 0,
and the h₃ − h₂ differences for k ≥ 3 and k = 2. §3: the char-2 → char-0 lift (rank of the θ-part
is N_j − h_j in both characteristics by Cohen–Macaulayness; a nonzero minor mod 2 lifts) is
correct; PP Thm 3.3 applies to topological spheres (their definition: realization homeomorphic
to S^n), and Thm 9.1 needs anisotropy of the suspension, also a topological sphere. §4: local
model (K,Δ) ≅ U × (c°B, c°∂B) at a point of relint D (lk_K D = B, lk_Δ D = ∂B), complement
U × (0,ε) × int B with π₁ = π₁(H) ≠ 1 and isomorphisms under shrinking; the half-ball sandwich
argument and the identification of the manifold boundary with |Δ| via local homology are
correct. No issues.

## 3. Edge cases and hypotheses

k = d−4 ≥ 2 is needed for the double suspension (k = 1 would give a non-manifold); d = 6 is the
smallest case and satisfies r = 3 ≤ d/2. B needs all vertices on ∂B (Bing) for h₃(B) = 0 and for
2-stackedness. The WLP hypothesis is now automatic for all spheres (Adiprasito 2018), so it
imposes no restriction.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Murai–Nevo, arXiv:1203.1720 (Acta Math. 210 (2013) 185–202) | Q6.6, Thm 1.3, Thm 2.3(ii), Example 6.2 | opened, §§1, 2, 6 read |
| Novik–Swartz, Algebraic Combin. 3 (2020) 887–911 (alco.121) | Bing's theorem via ref. [9] after Thm 7.6 | opened; p. 905 text "no further topological restrictions [9]", [9] = Bing 1964 — accurate |
| Cannon, Ann. of Math. 110 (1979) 83–112 | double suspension | landing page opened (title, pages); theorem statement from standard knowledge |
| Papadakis–Petrotou, arXiv:2012.09815 | char-2 anisotropy (Thm 3.3), WLP from suspension (Thm 9.1) | opened; statements and definition of simplicial sphere read |
| Adiprasito, arXiv:1812.10454 | (added) char-0 Lefschetz for spheres | via PP Remark 9.3 only; not opened |

## 5. Prior work

Queries: web "Murai Nevo question stacked homology sphere Δ(d−r) triangulation of a ball …",
"\"Murai and Nevo\" asked whether … non-PL double suspension", "stacked triangulation homology ball
Poincaré homology sphere join simplex …", "stacked ball Cannon Edwards homology sphere not a ball";
arXiv API: stacked AND homology sphere AND ball AND Murai; "stacked triangulation" ball sphere;
"generalized lower bound" stacked; "canonical filling". Read: Swartz survey arXiv:1411.0987
(stacked-manifold section, p. 23–24), Murai–Nevo arXiv:1209.0868 (closing questions),
Adiprasito–Benedetti arXiv:2011.08312 (intro, Thm B), abstracts of Bagchi–Datta 1208.1389,
Datta–Murai 1407.6767, Novik–Swartz 1509.05115, Novik–Zheng 2005.01155 (answers Q6.5 only). None
answers Q6.6. `NO-EARLIER-MATCH`; the ingredients are classical and the construction is a direct
combination of MN Example 6.2 with Cannon's theorem, which the new section says plainly.

## 6. Reproducibility

No computation. Added a one-line Reproducibility section.

## 7. Changes made

- c62db4f [Wave 3.8] Add statement, prior-work and reproducibility sections
- (this commit) [Wave 3.8] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column suggestion: "Topological Q6.6 only (r = 3, d ≥ 6; PL question
unclaimed; distinct from Novik–Zheng Q6.5). Builds on Murai–Nevo Example 6.2 and Cannon's double
suspension theorem." Rank 49 is perhaps generous for a short combination of classical
constructions, but it does settle a published question; no change requested.
