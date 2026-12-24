module

public import KiwiLean.P26a.ConeContraction

public section

/-!
# Exactness on restricted cochains

If a collection of faces stays inside the complex on adjoining v,
a cocycle on that collection has an explicit primitive there. This is
the part of star cohomology used at each nonconstant monomial.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Chains

noncomputable section

open Matrix

variable {V F : Type*} [DecidableEq V] [Fintype V] [CommRing F] {Δ : Complex V} {k : ℕ}
    (o : V → ℕ) (v : V)

@[expose] def delta (Δ : Complex V) (F : Type*) [CommRing F] (k : ℕ) :
    (Face Δ k → F) →ₗ[F] (Face Δ (k+1) → F) := (matrix o F Δ k)ᵀ.mulVecLin

theorem delta_apply (c : Face Δ k → F) (s : Face Δ (k+1)) :
    delta o Δ F k c s = ∑ r : Face Δ k, (entry o r.val s.val : F) * c r := rfl

theorem delta_square (inj : Function.Injective o) (c : Face Δ k → F) :
    delta o Δ F (k+1) (delta o Δ F k c) = 0 := by
  rw [delta, delta, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
    matrix, matrix, ← Matrix.map_mul, boundary_sq o inj]
  simp

variable (F) in
@[expose] def insertEntry (r : Face Δ k) (t : Face Δ (k+1)) : F :=
  if v ∉ r.val ∧ t.val = insert v r.val then sign o r.val v else 0

@[expose] def contract (c : Face Δ (k+1) → F) (r : Face Δ k) : F :=
  ∑ t, insertEntry F o v r t * c t

private theorem contract_eval (c : Face Δ (k+1) → F) (s : Face Δ k) (hv : v ∉ s.val)
    (hs : Δ.face (insert v s.val)) :
    contract o v c s =
      (sign o s.val v : F) * c ⟨insert v s.val,hs,by rw [Finset.card_insert_of_notMem hv,s.card]⟩ := by
  let t : Face Δ (k+1) := ⟨insert v s.val,hs,by rw [Finset.card_insert_of_notMem hv,s.card]⟩
  rw [contract, Finset.sum_eq_single t]
  · simp [insertEntry, t, hv]
  · intro u _ ne
    have hu : u.val ≠ insert v s.val := fun e => ne (Face.ext e)
    simp [insertEntry,hu]
  · simp

private theorem second_sum (s t : Face Δ (k+1)) :
    (∑ r : Face Δ k, (entry o r.val s.val : F) * insertEntry F o v r t) =
      (second o v s.val t.val : F) := by
  by_cases hv : v ∈ t.val
  · let r : Face Δ k := ⟨t.val.erase v, Δ.down (Finset.erase_subset _ _) t.face,
      by rw [Finset.card_erase_of_mem hv,t.card]; omega⟩
    rw [Finset.sum_eq_single r]
    · simp [insertEntry, second, r, hv]
    · intro a _ ne
      have not : ¬ (v ∉ a.val ∧ t.val = insert v a.val) := by
        rintro ⟨na,eq⟩
        apply ne
        apply Face.ext
        change a.val = t.val.erase v
        rw [eq, Finset.erase_insert na]
      simp [insertEntry,not]
    · simp
  · rw [second, ite_eq_right hv, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro r _
    have ne : t.val ≠ insert v r.val := fun eq => hv (by rw [eq]; exact Finset.mem_insert_self _ _)
    simp [insertEntry,ne]

open Classical in
theorem primitive (inj : Function.Injective o) (c : Face Δ (k+1) → F)
    (s : Face Δ (k+1)) (hs : Δ.face (insert v s.val))
    (zero : ∀ t : Face Δ (k+1+1), t.val = insert v s.val → delta o Δ F (k+1) c t = 0) :
    delta o Δ F k (contract o v c) s = c s := by
  have vanish : ∑ t, (first o v s.val t.val : F) * c t = 0 := by
    by_cases hv : v ∈ s.val
    · simp [first,hv]
    let t : Face Δ (k+1+1) :=
      ⟨insert v s.val,hs,by rw [Finset.card_insert_of_notMem hv,s.card]⟩
    have eq := zero t rfl
    rw [delta_apply] at eq
    simp only [first, ite_eq_right hv, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ u, (entry o u.val (insert v s.val) : F) * c u) = 0 from eq, mul_zero]
  rw [delta_apply]
  simp only [contract, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, second_sum]
  rw [← zero_add (∑ t, (second o v s.val t.val : F) * c t), ← vanish, ← Finset.sum_add_distrib]
  have coeff (t : Face Δ (k+1)) :
      (first o v s.val t.val : F) * c t + (second o v s.val t.val : F) * c t =
        if s = t then c t else 0 := by
    classical
    rw [← add_mul, ← Int.cast_add, homotopy_entry o v inj (s.card.trans t.card.symm)]
    by_cases e : s = t
    · simp [e]
    · have ne : s.val ≠ t.val := fun h => e (Face.ext h)
      simp [e,ne]
  simp only [coeff]
  simp

#print axioms primitive

end
end KiwiLean.P26a.FaceRing.Chains
