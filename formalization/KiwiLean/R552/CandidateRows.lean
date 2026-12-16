import KiwiLean.R552.BlockSides
import KiwiLean.R552.BadPartners

/-!
# Candidate incidences and reassignment

Only originally wrong edges and edges incident to a bad vertex
can become incompatible. A second bound applies to those candidates
that actually belong to an output matching.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {q d : ℕ} {a b : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)}

def directed (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (L : Vert q d → Colour q) := pairs univ (incompatible G L)

def stars (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) := pairs B (fun a => G.neighborFinset a)

def candidates (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) :=
  directed G side ∪ (stars G B ∪ (stars G B).image Prod.swap)

@[simp] lemma mem_directed {L : Vert q d → Colour q} {p : Vert q d × Vert q d} :
    p ∈ directed G L ↔ G.Adj p.1 p.2 ∧ bar (L p.1) ≠ L p.2 := by
  simp [directed]

lemma candidates_le (hr : G.IsRegularOfDegree d) (B : Finset (Vert q d)) :
    ((candidates G B).card:ℝ) ≤ 2 * (wrong G).card + 2 * B.card * d := by
  have he : ((directed G side).card:ℝ) = 2 * (wrong G).card := by
    rw [directed,card_pairs_real]
    exact load_sum G
  have hs : (stars G B).card = B.card * d := by
    simp only [stars,card_pairs,G.card_neighborFinset_eq_degree,hr.degree_eq,
      sum_const,nsmul_eq_mul,Nat.cast_id]
  have hc : (candidates G B).card ≤ (directed G side).card + (B.card*d+B.card*d) := by
    unfold candidates
    exact (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add hs.le (card_image_le.trans hs.le))) _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,he] at hc'
  linarith

def shift (B : Finset (Vert q d)) (M : State (Vert q d)) (a : Vert q d) :=
  if a ∈ B ∧ mate M a ∉ B then bar (side (mate M a)) else side a

lemma shift_good (M : State (Vert q d)) (ha : a ∉ B) : shift B M a = side a :=
  ite_eq_right (fun h => ha h.1)

lemma shift_free (B : Finset (Vert q d)) (ha : a ∈ free M) : shift B M a = side a := by
  simp [shift,mate_free ha]

lemma directed_candidate {p : Vert q d × Vert q d} (hp : p ∈ directed G (shift B M)) :
    p ∈ candidates G B := by
  obtain ⟨hab,h⟩ := mem_directed.mp hp
  by_cases ha : p.1 ∈ B
  · exact mem_union_right _ (mem_union_left _ (mem_pairs.mpr
      ⟨ha,(G.mem_neighborFinset _ _).mpr hab⟩))
  by_cases hb : p.2 ∈ B
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨p.swap,mem_pairs.mpr ⟨hb,(G.mem_neighborFinset _ _).mpr hab.symm⟩,Prod.swap_swap p⟩))
  rw [shift_good M ha,shift_good M hb] at h
  exact mem_union_left _ (mem_directed.mpr ⟨hab,h⟩)

def affected (G : SimpleGraph (Vert q d)) (B : Finset (Vert q d)) (M : State (Vert q d)) :=
  B.image (mate M) ∪ covered (selected G M)

omit [DecidableRel G.Adj] in
lemma affected_le (B : Finset (Vert q d)) (hm : IsMatching G M) :
    ((affected G B M).card:ℝ) ≤ B.card + 2*selectedCount G M := by
  have he : (affected G B M).card ≤ B.card + 2*(selected G M).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le
      (covered_card (hm.mono inter_subset_right)).le)
  unfold selectedCount
  exact_mod_cast he

omit [DecidableRel G.Adj] in
lemma wrong_selected {p : Vert q d × Vert q d} (hw : s(p.1,p.2) ∈ wrong G)
    (he : s(p.1,p.2) ∈ M) : p.1 ∈ affected G B M :=
  mem_union_right _ (mem_covered.mpr ⟨_,mem_inter.mpr ⟨hw,he⟩,by simp⟩)

lemma candidate_output (hm : IsMatching G M) {p : Vert q d × Vert q d}
    (hp : p ∈ candidates G B) (he : s(p.1,p.2) ∈ M) :
    p ∈ partnerFlags (B ∪ affected G B M) M := by
  refine mem_image.mpr ⟨p.1,?_,Prod.ext rfl (mate_of_edge hm he)⟩
  rcases mem_union.mp hp with h | h
  · exact mem_union_right _ (wrong_selected (p := p) ((wrong_side G).mp
      (mem_pairs.mp h).2) he)
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (mem_pairs.mp h).1
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact mem_union_right _ (mem_union_left _ (mem_image.mpr
    ⟨z.1,(mem_pairs.mp hz).1,mate_of_edge hm (by rw [Sym2.eq_swap]; exact he)⟩))

#print axioms candidates_le
#print axioms candidate_output
end KiwiLean.R552.High
