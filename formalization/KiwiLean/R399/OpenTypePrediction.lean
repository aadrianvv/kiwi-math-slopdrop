import KiwiLean.R399.Damping
import KiwiLean.R399.RowBudget

/-! R399 §§2,6: the explicit first open type pins every selected
vertex. Symmetric adjacency makes any selected row constant on
target first types, so it is a lawful block prediction. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V F : Type*}

noncomputable def openType (row : V → V → Prop) (A : Finset V) (x : V) :
    V ⊕ Finset V :=
  if x ∈ A then Sum.inl x else Sum.inr (trace row A x)

theorem agree_of_openType {row : V → V → Prop} {A : Finset V} {u v : V}
    (h : openType row A u = openType row A v) : Agree row A u v := by
  classical
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · have eq : u = v := by simpa [openType,hu,hv] using h
    subst v; exact fun _ _ => rfl
  · simp [openType,hu,hv] at h
  · simp [openType,hu,hv] at h
  · apply (agree_iff_trace row).mpr
    simpa [openType,hu,hv] using h

theorem openType_refines {row : V → V → Prop} {A B : Finset V} (hAB : A ⊆ B)
    {u v : V} (h : openType row B u = openType row B v) :
    openType row A u = openType row A v := by
  classical
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  · have eq : u = v := by simpa [openType,hu,hv] using h
    subst v; rfl
  · simp [openType,hu,hv] at h
  · simp [openType,hu,hv] at h
  · have hu' : u ∉ A := fun hh => hu (hAB hh)
    have hv' : v ∉ A := fun hh => hv (hAB hh)
    have agree := agree_of_openType h
    have low : Agree row A u v := fun x hx => agree x (hAB hx)
    simp [openType,hu',hv',((agree_iff_trace row).mp low)]

theorem selected_row_constant {row : V → V → Prop} (symm : ∀ ⦃u v⦄, row u v → row v u)
    {A : Finset V} {s u v : V} (hs : s ∈ A)
    (h : openType row A u = openType row A v) : row s u = row s v := by
  apply propext
  have point := agree_of_openType h s hs
  constructor
  · intro hsu; exact symm (point ▸ symm hsu)
  · intro hsv; exact symm (point.symm ▸ symm hsv)

/-- Choosing a representative for each nonempty first type and damping
it against a selected vertex yields the directed mismatch bound. -/
theorem firstType_source_prediction [Fintype V] {row : V → V → Prop} {S : Finset V} {P : V → F}
    {k H : ℕ} (d : Damped row P S k H) (u : V) :
    ∃ s ∈ S, ∀ v, openType row S u = openType row S v →
      mismatch row P v s ≤ 10*k^2 + 4*H := by
  obtain ⟨s,hs,hus⟩ := d.cover u
  refine ⟨s,hs,?_⟩
  intro v hv
  have vu : mismatch row P v u ≤ 8*k^2 + 2*H :=
    d.close v u (agree_of_openType hv.symm)
  exact (mismatch_triangle row P v u s).trans (by omega)

#print axioms openType_refines
#print axioms selected_row_constant
#print axioms firstType_source_prediction

end KiwiLean.R399
