import KiwiLean.S0012.TreeReindex
import Mathlib.Data.Fintype.EquivFin

/-! Any isomorphism expressed solely by bijections on the finite child
sets lifts to an ambient permutation of Ulam labels. Illegal vertices
need no input data. -/
namespace KiwiLean.S0012
open Set
open scoped Classical
noncomputable section

def extendFinIso {k l : ℕ} (e : Fin k ≃ Fin l) : ℕ ≃ ℕ where
  toFun i := if h:i<k then (e ⟨i,h⟩).val else i
  invFun j := if h:j<l then (e.symm ⟨j,h⟩).val else j
  left_inv i := by
    have hkl : k=l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    by_cases h : i<k
    · simp [h,(e ⟨i,h⟩).isLt]
    · have h' : ¬i<l := hkl ▸ h
      simp [h,h']
  right_inv j := by
    have hkl : k=l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    by_cases h : j<l
    · simp [h,(e.symm ⟨j,h⟩).isLt]
    · have h' : ¬j<k := hkl.symm ▸ h
      simp [h,h']

theorem extendFinIso_legal {k l : ℕ} (e : Fin k ≃ Fin l) {i : ℕ} (hi : i<k) :
    extendFinIso e i=(e ⟨i,hi⟩).val := by simp [extendFinIso,hi]

theorem extendFinIso_range {k l : ℕ} (e : Fin k ≃ Fin l) (i : ℕ) :
    i<k ↔ extendFinIso e i<l := by
  by_cases h : i<k
  · rw [extendFinIso_legal e h];exact iff_of_true h (e ⟨i,h⟩).isLt
  · have hkl : k=l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    have h' : ¬i<l := hkl ▸ h
    simp [extendFinIso,h,h']

structure ChildIsomorphism (T U : Tree) where
  vertex : Address → Address
  root : vertex [] = []
  children : ∀ v, Legal T v → Fin (T v) ≃ Fin (U (vertex v))
  child : ∀ v (hv : Legal T v) (i : Fin (T v)),
    vertex (v++[i.val])=vertex v++[(children v hv i).val]

def ChildIsomorphism.reindex {T U : Tree} (e : ChildIsomorphism T U) : Reindex :=
  fun v=>if h:Legal T v then extendFinIso (e.children v h) else Equiv.refl ℕ

theorem rename_snoc (φ : Reindex) (v : Address) (i : ℕ) :
    rename φ (v++[i])=rename φ v++[φ v i] := by
  induction v generalizing φ with
  | nil=>rfl
  | cons j v ih=>simp only [List.cons_append,rename,ih];rfl

theorem ChildIsomorphism.reindex_vertex {T U : Tree} (e : ChildIsomorphism T U) (v : Address) (hv : Legal T v) :
    rename e.reindex v=e.vertex v := by
  induction v using List.reverseRecOn with
  | nil=>exact e.root.symm
  | append_singleton v i ih=>
    obtain ⟨h0,hi,_⟩:=(legal_append T v [i]).mp hv
    have hi' : i<T v := by simpa [below] using hi
    rw [rename_snoc,ih h0,e.child v h0 ⟨i,hi'⟩]
    simp only [reindex,h0,dite_eq_left,extendFinIso_legal _ hi']

theorem ChildIsomorphism.presents {T U : Tree} (e : ChildIsomorphism T U) : PresentsIso e.reindex T U := by
  intro v hv
  rw [e.reindex_vertex v hv]
  refine ⟨by simpa only [Fintype.card_fin] using Fintype.card_congr (e.children v hv),?_⟩
  intro i
  simpa only [reindex,hv,dite_eq_left] using extendFinIso_range (e.children v hv) i

#print axioms ChildIsomorphism.presents
end
end KiwiLean.S0012
