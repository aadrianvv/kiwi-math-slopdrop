import KiwiLean.P25b.RawTree

/-! R408 §2. To expand a bounded leaf, name its entire guard and
data together and keep these names unchanged below the first split.
This yields one actual data entry or none at every terminal. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {k : ℕ} {F E V U W : Finset α}

inductive Atomic (G : GroupOn α) (k : ℕ) : Finset α → Finset α → Prop
  | leaf {F V : Finset α} (guardSize : F.card ≤ k) (small : V.card ≤ 1) : Atomic G k F V
  | fork {F V E U D W : Finset α} {f : α → α} (guardSize : F.card ≤ k)
      (partition : V = U ∪ W) (disjoint : Disjoint U W)
      (right : Raw G F D f) (window : Window G F E U D f) (op : Joint G F V E U D W id f)
      (first : Atomic G k E U) (second : Atomic G k D W) : Atomic G k F V

theorem Atomic.bound (t : Atomic G k F V) : F.card ≤ k := by
  cases t <;> assumption

omit [DecidableEq α] in
private theorem fixed (cl : Closed G) (su : U ⊆ E) :
    Scope G E U ⊆ (E : Set α) := by
  rintro _ ⟨x,h,g,hg,rfl⟩
  have hx : x ∈ E := h.elim (fun a => a) (fun a => su a)
  rwa [(residual_le (cl.fix _) hg).2 x hx]

omit [DecidableEq α] in
private theorem literal (cl : Closed G) (su : U ⊆ E) (H : GroupOn α) :
    Lifts (strong G E) H (Scope G E U) id :=
  fun _ hv _ hg _ => ⟨1,H.one_mem,fun z hz =>
    ((residual_le (cl.fix _) hg).2 z (fixed cl su (hv hz))).symm⟩

private theorem expand_small {F V : Finset α} (cl : Closed G) (small : (F ∪ V).card ≤ k) : Atomic G k F V := by
  have bound : F.card ≤ k := (card_le_card subset_union_left).trans small
  by_cases single : V.card ≤ 1
  · exact .leaf bound single
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by omega)
  let A := F ∪ V
  have l : {z} ⊆ A := singleton_subset_iff.mpr (mem_union_right _ hz)
  have r : V.erase z ⊆ A := (erase_subset ..).trans subset_union_right
  have inside : (A : Set α) ⊆ Scope G F V := by
    rw [show A = F ∪ V from rfl,coe_union]
    exact Scope.base
  have op : Joint G F V A {z} A (V.erase z) id id :=
    ⟨fun _ h => inside (fixed cl l h),fun _ h => inside (fixed cl r h),
      Agree.refl _ _ _,Agree.refl _ _ _,fun _ _ => rfl,fun _ _ => rfl,
      literal cl l _,literal cl r _⟩
  exact .fork bound (singleton_union .. |>.trans (insert_erase hz) |>.symm)
    (disjoint_singleton_left.mpr (notMem_erase _ _)) (.inl rfl) (Window.id ..) op
    (.leaf small (by simp)) (expand_small (F := A) (V := V.erase z) cl (by rwa [union_eq_left.mpr r]))
termination_by V.card
decreasing_by exact card_erase_lt_of_mem hz

theorem Decomposed.atomic (h : Decomposed G k F V) (cl : Closed G) : Atomic G (k+k) F V := by
  induction h with
  | leaf u v => exact expand_small cl ((card_union_le ..).trans (Nat.add_le_add u v))
  | fork b e d r w p _ _ l h => exact .fork (by omega) e d r w p l h

#print axioms Decomposed.atomic
end KiwiLean.P25b
