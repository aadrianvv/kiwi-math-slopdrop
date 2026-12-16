import KiwiLean.R552.MatchingMate

/-!
# Replacing two selected edges by a single new edge

The two former partners are the only newly free vertices. Marking
them together with the selected edge in the output suffices to
recover the ordered switch and its input.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : State V} {a x : V}

def CanLink (G : SimpleGraph V) (M : State V) (a x : V) : Prop :=
  G.Adj a x ∧ a ∉ free M ∧ x ∉ free M ∧ s(a,x) ∉ M

instance [DecidableRel G.Adj] : Decidable (CanLink G M a x) := by
  unfold CanLink
  infer_instance

def link (M : State V) (a x : V) : State V :=
  insert s(a,x) ((M.erase s(a,mate M a)).erase s(x,mate M x))

def restore (N : State V) (a x b y : V) : State V :=
  insert s(a,b) (insert s(x,y) (N.erase s(a,x)))

lemma CanLink.mate_ne (h : CanLink G M a x) : mate M a ≠ x := by
  intro he
  exact h.2.2.2 (he ▸ mate_edge h.2.1)

lemma CanLink.flip (h : CanLink G M a x) : CanLink G M x a :=
  ⟨h.1.symm,h.2.2.1,h.2.1,by rw [Sym2.eq_swap]; exact h.2.2.2⟩

lemma CanLink.erase_right (h : CanLink G M a x) : s(x,mate M x) ∈ M.erase s(a,mate M a) := by
  refine mem_erase.mpr ⟨fun he => ?_, mate_edge h.2.2.1⟩
  rcases Sym2.eq_iff.mp he with he | he
  · exact h.1.ne he.1.symm
  · exact h.mate_ne he.1.symm

lemma CanLink.restore_eq (h : CanLink G M a x) :
    restore (link M a x) a x (mate M a) (mate M x) = M := by
  have hn : s(a,x) ∉ (M.erase s(a,mate M a)).erase s(x,mate M x) :=
    fun ht => h.2.2.2 (mem_of_mem_erase (mem_of_mem_erase ht))
  rw [restore,link,erase_insert hn,insert_erase h.erase_right,insert_erase (mate_edge h.2.1)]

lemma CanLink.free_before (h : CanLink G M a x) (hM : IsMatching G M) :
    free ((M.erase s(a,mate M a)).erase s(x,mate M x)) =
      insert x (insert (mate M x) (insert a (insert (mate M a) (free M)))) := by
  rw [erase_free_pair (hM.mono (erase_subset _ _)) h.erase_right,
    erase_free_pair hM (mate_edge h.2.1)]

lemma CanLink.valid (h : CanLink G M a x) (hM : IsMatching G M) :
    IsMatching G (link M a x) := by
  have hi : Insertable G ((M.erase s(a,mate M a)).erase s(x,mate M x)) s(a,x) := by
    rw [insertable_mk,h.free_before hM]
    exact ⟨h.1,by simp,by simp⟩
  exact hi.isMatching (hM.mono ((erase_subset _ _).trans (erase_subset _ _)))

lemma CanLink.free_after (h : CanLink G M a x) (hM : IsMatching G M) :
    free (link M a x) = insert (mate M a) (insert (mate M x) (free M)) := by
  rw [link,free_insert,h.free_before hM]
  have h1 := (mate_adj hM h.2.1).ne
  have h2 := (mate_adj hM h.2.2.1).ne
  have h3 := h.mate_ne
  have h4 := h.flip.mate_ne
  have ha := h.2.1
  have hx := h.2.2.1
  ext v
  simp only [mem_sdiff,mem_insert,Sym2.mem_toFinset,Sym2.mem_iff]
  grind

lemma CanLink.card (h : CanLink G M a x) (hM : IsMatching G M) :
    M.card = (link M a x).card + 1 := by
  have he := free_card_add (h.valid hM)
  have hn : mate M a ∉ insert (mate M x) (free M) := by
    rw [mem_insert]
    exact not_or.mpr ⟨(mate_injective hM).ne h.1.ne,mate_not_free h.2.1⟩
  rw [h.free_after hM,card_insert_of_notMem hn,card_insert_of_notMem (mate_not_free h.2.2.1)] at he
  have := free_card_add hM
  omega

lemma link_mark : s(a,x) ∈ link M a x := mem_insert_self _ _

#print axioms CanLink.restore_eq
#print axioms CanLink.free_after
#print axioms CanLink.card
end KiwiLean.R552.High
