import KiwiLean.R412.AnchorPacking
import Mathlib.Data.Finset.Sort

/-!
# R412: the ordered choice of primary anchors

Scan from left to right. A site is retained exactly when separated
from all earlier retained sites. Each discarded site has a preceding
representative, not merely an unordered near neighbor. This is the
one-sided property needed for bracketing.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X J : Type*} [LinearOrder J]

def scanSites (M : PseudoMetricSpace X) (p : J → X) (ε : ℝ) : List J → Finset J
  | [] => ∅
  | i :: l =>
    let S := scanSites M p ε l
    if ∀ j ∈ S, ε ≤ pdist M (p i) (p j) then insert i S else S

theorem scanSites_spec (M : PseudoMetricSpace X) (p : J → X) {ε : ℝ} (he : 0 < ε)
    (l : List J) (hl : l.Pairwise (· ≥ ·)) :
    let S := scanSites M p ε l
    (∀ i ∈ S, i ∈ l) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ pdist M (p i) (p j)) ∧
    (∀ i ∈ l, ∃ j ∈ S, j ≤ i ∧ pdist M (p j) (p i) < ε) := by
  induction l with
  | nil => simp [scanSites]
  | cons i l ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hl
    obtain ⟨hm,hs,hc⟩ := ih ht
    dsimp only [scanSites]
    split
    · rename_i h
      refine ⟨?_,?_,?_⟩
      · intro j hj
        exact List.mem_cons.mpr ((mem_insert.mp hj).imp_right (hm j))
      · intro a ha b hb hne
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · exact (hne rfl).elim
        · exact h b hb'
        · rw [pdist_sym]
          exact h a ha'
        · exact hs a ha' b hb' hne
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨a,mem_insert_self ..,le_rfl,by rw [pdist_zero]; exact he⟩
        · obtain ⟨j,hj,h1,h2⟩ := hc a ha
          exact ⟨j,mem_insert_of_mem hj,h1,h2⟩
    · rename_i h
      refine ⟨fun j hj => List.mem_cons_of_mem _ (hm j hj),hs,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · push Not at h
        obtain ⟨j,hj,hj'⟩ := h
        exact ⟨j,hj,hl j (hm j hj),by rw [pdist_sym]; exact hj'⟩
      · exact hc a ha

variable [Fintype J]

def primaries (M : PseudoMetricSpace X) (p : J → X) (ε : ℝ) :=
  scanSites M p ε (univ.sort (· ≥ ·))

theorem primaries_spec (M : PseudoMetricSpace X) (p : J → X) {ε : ℝ} (he : 0 < ε) :
    let S := primaries M p ε
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε ≤ pdist M (p i) (p j)) ∧
    (∀ i, ∃ j ∈ S, j ≤ i ∧ pdist M (p j) (p i) < ε) := by
  have hh := scanSites_spec M p he _ (univ.pairwise_sort (· ≥ ·))
  exact ⟨hh.2.1,fun i => hh.2.2 i ((mem_sort _).mpr (mem_univ i))⟩

end KiwiLean.R412.Threshold
