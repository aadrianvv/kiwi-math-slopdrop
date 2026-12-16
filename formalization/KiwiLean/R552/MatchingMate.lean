import KiwiLean.R552.GibbsCounting
import KiwiLean.R552.FreeGraph

/-!
# The matching partner involution

Fixed points are exactly the free vertices. All partner identities
are derived from a finite matching, with no supplied labeling.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : State V} {a b : V}

def mate (M : State V) (a : V) : V :=
  if h : ∃ b, s(a,b) ∈ M then h.choose else a

lemma free_iff (a : V) : a ∈ free M ↔ ¬ ∃ b, s(a,b) ∈ M := by
  constructor
  · rintro ha ⟨b,hb⟩
    exact mem_free.mp ha _ hb (by simp)
  · intro hn
    refine mem_free.mpr fun e he ha => ?_
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ha
    exact hn ⟨b,he⟩

lemma mate_free (ha : a ∈ free M) : mate M a = a := by
  rw [mate,dite_eq_right ((free_iff a).mp ha)]

lemma mate_edge (ha : a ∉ free M) : s(a,mate M a) ∈ M := by
  have he := not_not.mp (mt (free_iff a).mpr ha)
  rw [mate,dite_eq_left he]
  exact he.choose_spec

lemma mate_of_edge (hM : IsMatching G M) (he : s(a,b) ∈ M) : mate M a = b := by
  have h : ∃ b, s(a,b) ∈ M := ⟨b,he⟩
  rw [mate,dite_eq_left h]
  have hi := hM.eq_of_incident h.choose_spec he (v := a) (by simp) (by simp)
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact hi.2
  · exact hi.2.trans hi.1

lemma mate_adj (hM : IsMatching G M) (ha : a ∉ free M) : G.Adj a (mate M a) :=
  hM.1 _ (mate_edge ha)

lemma mate_not_free (ha : a ∉ free M) : mate M a ∉ free M :=
  fun hb => mem_free.mp hb _ (mate_edge ha) (by simp)

theorem mate_involution (hM : IsMatching G M) : Function.Involutive (mate M) := by
  intro a
  by_cases ha : a ∈ free M
  · rw [mate_free ha,mate_free ha]
  · exact mate_of_edge hM (by rw [Sym2.eq_swap]; exact mate_edge ha)

lemma mate_injective (hM : IsMatching G M) : Function.Injective (mate M) :=
  (mate_involution hM).injective

lemma erase_free {e : Sym2 V} (hM : IsMatching G M) (he : e ∈ M) :
    free (M.erase e) = e.toFinset ∪ free M := by
  have h := hM.insertable_erase he
  have hh : free M = free (M.erase e) \ e.toFinset := by
    rw [← free_insert,insert_erase he]
  rw [hh]
  exact (union_sdiff_of_subset (fun _ hz => h.2 (Sym2.mem_toFinset.mp hz))).symm

lemma erase_free_pair (hM : IsMatching G M) (he : s(a,b) ∈ M) :
    free (M.erase s(a,b)) = insert a (insert b (free M)) := by
  rw [erase_free hM he]
  ext c
  simp only [mem_union,mem_insert,Sym2.mem_toFinset,Sym2.mem_iff,or_assoc]

#print axioms mate_involution
#print axioms erase_free_pair
end KiwiLean.R552.High
