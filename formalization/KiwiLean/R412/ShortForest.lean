import KiwiLean.R412.ShortConnectivity
import Mathlib.Data.List.Sort

/-!
# R412: the short forest with the bottleneck exchange bound

Scan edges from lowest price to highest. A discarded edge already
has a retained detour no more expensive per edge. This direct
Kruskal argument avoids a separate minimum-total-length theorem.
Only the existence of the short forest is used during enumeration;
the unknown prices are not required as input to the final program.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Diagram

variable {V E : Type*} (H : Diagram V E)

def thin : List E → Finset E
  | [] => ∅
  | e :: l =>
    let S := thin l
    if H.Linked S (H.src e) (H.dst e) then S else insert e S

def Cheap (w : E → ℝ) (S : Finset E) (e : E) :=
  H.Linked (S.filter (fun f => w f ≤ w e)) (H.src e) (H.dst e)

variable (w : E → ℝ)

theorem thin_spec (l : List E) (hl : l.Pairwise (fun e f => w f ≤ w e)) :
    H.Forest (H.thin l) ∧ (∀ e ∈ H.thin l, e ∈ l) ∧ ∀ e ∈ l, H.Cheap w (H.thin l) e := by
  induction l with
  | nil =>
    refine ⟨?_,?_,?_⟩ <;> simp [thin,Forest]
  | cons e l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hl
    obtain ⟨hf,hs,hw⟩ := ih h₂
    simp only [thin]
    split
    · rename_i h
      refine ⟨hf,fun a ha => List.mem_cons_of_mem _ (hs a ha),fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h.mono (fun f h => mem_filter.mpr ⟨h,h₁ _ (hs _ h)⟩)
      exact hw _ ha
    rename_i h
    refine ⟨hf.insert h,fun a ha => ?_,fun a ha => ?_⟩
    · exact List.mem_cons.mpr ((mem_insert.mp ha).imp_right (hs a))
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Linked.edge (mem_filter.mpr ⟨mem_insert_self ..,le_rfl⟩)
    exact (hw _ ha).mono (filter_subset_filter _ (subset_insert ..))

def priced (S : Finset E) :=
  H.thin (S.toList.mergeSort (fun e f => decide (w f ≤ w e)))

theorem priced_spec (S : Finset E) :
    H.Forest (H.priced w S) ∧ H.priced w S ⊆ S ∧ ∀ e ∈ S, H.Cheap w (H.priced w S) e := by
  let r (a b : E) := decide (w b ≤ w a)
  let l := S.toList.mergeSort r
  have hh : l.Pairwise (fun a b => w b ≤ w a) := by
    have hu := List.pairwise_mergeSort (le := r)
      (fun a b c hab hbc => by
        simp only [r,decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b => by simpa [r] using le_total (w b) (w a))
      S.toList
    simpa [r,l] using hu
  have he (e : E) : e ∈ l ↔ e ∈ S := by simp [l]
  obtain ⟨hf,hs,hw⟩ := H.thin_spec w l hh
  exact ⟨hf,fun ⦃e⦄ he' => (he e).mp (hs e he'),fun e h => hw e ((he e).mpr h)⟩

theorem priced_iff (S : Finset E) (x y : V) :
    H.Linked (H.priced w S) x y ↔ H.Linked S x y := by
  obtain ⟨_,hs,hw⟩ := H.priced_spec w S
  refine ⟨fun h => h.mono hs,fun h P hp => h P ?_⟩
  intro e he
  exact ((hw _ he).mono (filter_subset ..)) _ hp

end Diagram
end KiwiLean.R412.Routing
