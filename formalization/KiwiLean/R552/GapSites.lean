import KiwiLean.R552.ImbalanceSwitch
import KiwiLean.R552.HighActivityGap

/-!
# Clean sites in a witnessed imbalanced block

Each free vertex pays for both its wrong neighbors and its missing
ones. Removing sites whose incident edge is spoiled at either end
leaves clean selected edges; deleting one of them exposes unequal
bounded free degrees.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {q d : ℕ} {u v : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {K : ℕ} {c : Colour q}

def faults (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj] (M : State (Vert q d)) :=
  (free M).biUnion fun a =>
    incompatible G side a ∪ (part d (bar (side a)) \ G.neighborFinset a)

lemma fault_cost (hr : G.IsRegularOfDegree d) (M : State (Vert q d)) :
    ((faults G M).card:ℝ) ≤ 2 * freeLoad G M := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum,freeLoad,mul_sum]
  refine sum_le_sum fun a _ => ?_
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add,missing_load G hr,two_mul]
  exact le_rfl

lemma exact_neighbors (hu : u ∉ faults G M) :
    freeNeighbors G M u = part d (bar (side u)) ∩ free M := by
  ext a
  rw [mem_freeNeighbors,mem_inter,mem_part,show (side a = bar (side u) ∧ a ∈ free M) ↔ _ from and_comm]
  refine and_congr_right fun ha => ?_
  constructor
  · intro h
    by_contra hn
    have hh : bar (side a) ≠ side u := fun h' => hn (bar_flip.mp h').symm
    exact hu (mem_biUnion.mpr ⟨a,ha,mem_union_left _
      ((mem_incompatible G).mpr ⟨h.symm,hh⟩)⟩)
  · intro h
    by_contra hn
    have hh : u ∉ G.neighborFinset a :=
      fun h' => hn ((G.mem_neighborFinset _ _).mp h').symm
    exact hu (mem_biUnion.mpr ⟨a,ha,mem_union_right _
      (mem_sdiff.mpr ⟨mem_part.mpr (bar_flip.mp h.symm).symm,hh⟩)⟩)

lemma deleted_degree (hM : IsMatching G M) (he : s(u,v) ∈ M) (hu : u ∉ faults G M) :
    freeDegree G (M.erase s(u,v)) u = countSide (bar (side u)) M + 1 := by
  have ha : G.Adj u v := hM.1 _ he
  have h : freeNeighbors G (M.erase s(u,v)) u = insert v (freeNeighbors G M u) := by
    ext z
    rw [mem_insert,mem_freeNeighbors,mem_freeNeighbors,erase_free_pair hM he]
    simp only [mem_insert]
    have hn := G.loopless.irrefl u
    grind
  have hn : v ∉ freeNeighbors G M u := fun h' =>
    mem_free.mp ((mem_freeNeighbors G).mp h').1 _ he (by simp)
  rw [freeDegree,h,card_insert_of_notMem hn,exact_neighbors hu,countSide]

def cleanSites (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (M : State (Vert q d)) (c : Colour q) :=
  (part d c \ free M) \ (covered (selected G M) ∪
    (faults G M ∪ (faults G M).image (mate M)))

lemma clean_lower (hr : G.IsRegularOfDegree d) (hM : IsMatching G M) (c : Colour q) :
    (d:ℝ) ≤ ((cleanSites G M c).card:ℝ) + countSide c M +
      2*selectedCount G M + 4*freeLoad G M := by
  have hs : (part d c \ free M).card + countSide c M = d := by
    rw [countSide,card_sdiff_add_card_inter,size_part]
  let S := covered (selected G M) ∪ (faults G M ∪ (faults G M).image (mate M))
  have ht : S.card ≤ 2*(selected G M).card + ((faults G M).card + (faults G M).card) := by
    exact (card_union_le _ _).trans (Nat.add_le_add (covered_card (hM.mono inter_subset_right)).le
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)))
  have hc : (part d c \ free M).card ≤ (cleanSites G M c).card + S.card := by
    have hu := card_sdiff_add_card_inter (part d c \ free M) S
    exact hu.ge.trans (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
  have hh : (d:ℝ) ≤ ((cleanSites G M c).card:ℝ) + countSide c M +
      2*selectedCount G M + 2*(faults G M).card := by
    unfold selectedCount
    exact_mod_cast (show d ≤ (cleanSites G M c).card + countSide c M +
      2*(selected G M).card + 2*(faults G M).card by omega)
  linarith only [hh,fault_cost hr M]

lemma clean_gap (hM : IsMatching G M) (hu : u ∈ cleanSites G M c)
    (hc : countSide c M ≤ K+2) (hb : countSide (bar c) M ≤ K+2)
    (hne : countSide c M ≠ countSide (bar c) M) :
    s(u,mate M u) ∈ M ∧ (⟨u,mate M u⟩ : Σ _ : Vert q d, Vert q d) ∈
      boundedGapPairs G (K+3) (M.erase s(u,mate M u)) := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨hu,hf⟩ := mem_sdiff.mp hu
  have he := mate_edge hf
  have hu' : u ∉ faults G M := fun h => hn (mem_union_right _ (mem_union_left _ h))
  have hv : mate M u ∉ faults G M := fun h =>
    hn (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,h,mate_involution hM u⟩)))
  have hu₁ := mem_part.mp hu
  have hv₁ : bar (side u) = side (mate M u) := by
    by_contra h
    have hw := (wrong_side G).mp ((mem_incompatible G).mpr ⟨mate_adj hM hf,h⟩)
    exact hn (mem_union_left _ (mem_covered.mpr ⟨_,mem_inter.mpr ⟨hw,he⟩,by simp⟩))
  have hy := deleted_degree hM (show s(mate M u,u) ∈ M by rw [Sym2.eq_swap]; exact he) hv
  rw [Sym2.eq_swap,← hv₁,bar_bar,hu₁] at hy
  refine ⟨he,?_⟩
  rw [mem_boundedGapPairs,mem_freeNeighbors,erase_free_pair hM he,
    deleted_degree hM he hu',hu₁,hy]
  exact ⟨mem_insert_self _ _,⟨mem_insert_of_mem (mem_insert_self _ _),mate_adj hM hf⟩,
    by omega,by omega,by omega⟩

#print axioms clean_lower
#print axioms clean_gap
end KiwiLean.R552.High
