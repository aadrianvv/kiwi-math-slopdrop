module

public import KiwiLean.P26a.RationalChains

public section

/-!
# Contracting cochains on the star of a vertex

The coefficient identity is stated first for arbitrary equal-size sets.
It is the cancellation needed for a cochain homotopy that inserts a
fixed vertex. It applies on any part of a complex closed under inserting
that vertex.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Chains

open Matrix

variable {V F : Type*} [DecidableEq V] {Δ : Complex V} {k : ℕ}
    (o : V → ℕ) (v : V)

@[expose] def first (s t : Finset V) : ℤ :=
  if v ∈ s then 0 else sign o s v * entry o t (insert v s)

@[expose] def second (s t : Finset V) : ℤ :=
  if v ∈ t then entry o (t.erase v) s * sign o (t.erase v) v else 0

omit [DecidableEq V] in
theorem sign_sq (s : Finset V) : sign o s v * sign o s v = 1 := by
  rw [sign, ← mul_pow]
  simp

private theorem omit_sub {s t : Finset V} (hv : v ∉ t) (h : t ⊆ insert v s) : t ⊆ s := by
  intro x hx
  exact (Finset.mem_insert.mp (h hx)).resolve_left (fun e => hv (e ▸ hx))

theorem homotopy_entry (inj : Function.Injective o) {s t : Finset V} (hc : s.card = t.card) :
    first o v s t + second o v s t = if s = t then 1 else 0 := by
  by_cases eq : s = t
  · subst t
    rw [ite_eq_left rfl, first, second]
    by_cases h : v ∈ s
    · have he : entry o (s.erase v) s = sign o (s.erase v) v := by
        simpa [Finset.insert_erase h] using entry_insert o (Finset.notMem_erase v s)
      rw [ite_eq_left h, ite_eq_left h, he, zero_add, sign_sq]
    · rw [ite_eq_right h, ite_eq_right h, entry_insert _ h, add_zero, sign_sq]
  rw [ite_eq_right eq, first, second]
  have no : ¬ t ⊆ s := fun sub => eq (Finset.eq_of_subset_of_card_le sub hc.le).symm
  by_cases hs : v ∈ s
  · have ne : ¬ t.erase v ⊆ s := by
      intro sub
      apply no
      intro x hx
      by_cases e : x = v
      · exact e.symm ▸ hs
      · exact sub (Finset.mem_erase.mpr ⟨e,hx⟩)
    simp [hs,entry,ne]
  rw [ite_eq_right hs]
  by_cases ht : v ∈ t
  · rw [ite_eq_left ht]
    by_cases sub : t.erase v ⊆ s
    · obtain ⟨a,ha,sa⟩ := single sub (by rw [Finset.card_erase_of_mem ht]; have := Finset.card_pos.mpr
                                          (show t.Nonempty from ⟨v,ht⟩); omega)
      have ne : a ≠ v := by
        intro e
        apply hs
        rw [sa,e]
        exact Finset.mem_insert_self _ _
      have e₁ : entry o t (insert v s) = sign o t a := by
        rw [sa, Finset.insert_comm, Finset.insert_erase ht]
        exact entry_insert _ (fun h => ha (Finset.mem_erase.mpr ⟨ne,h⟩))
      have e₂ : entry o (t.erase v) s = sign o (t.erase v) a := by rw [sa, entry_insert _ ha]
      rw [e₁,e₂,sa]
      have h := cancel o inj ha (Finset.notMem_erase v t) ne
      rw [Finset.insert_erase ht] at h
      have h' := congrArg (fun z => z * sign o (t.erase v) v * sign o (insert a (t.erase v)) v) h
      simp only [zero_mul] at h'
      calc
        _ = sign o (t.erase v) a * sign o (t.erase v) v *
            (sign o (insert a (t.erase v)) v * sign o (insert a (t.erase v)) v) +
            sign o (insert a (t.erase v)) v * sign o t a *
            (sign o (t.erase v) v * sign o (t.erase v) v) := by rw [sign_sq, sign_sq]; ring
        _ = 0 := by convert h' using 1 ; ring
    · have ns : ¬ t ⊆ insert v s := by
        intro incl
        exact sub (omit_sub v (Finset.notMem_erase _ _) ((Finset.erase_subset _ _).trans incl))
      simp [entry,ns,sub]
  · have ns : ¬ t ⊆ insert v s := fun incl => no (omit_sub v ht incl)
    simp [ht,entry,ns]

#print axioms homotopy_entry

end KiwiLean.P26a.FaceRing.Chains
