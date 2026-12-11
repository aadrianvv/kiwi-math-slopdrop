import KiwiLean.PermutationCompression.Wave42_6OpNorm
import KiwiLean.PermutationCompression.Wave42_6SupportSize

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [DecidableEq α] {p h : ℕ}

local notation "E" => EuclideanSpace ℝ α
local notation "T" => Fin p × Fin h × Bool

noncomputable def blockVector (e : T ↪ α) (i : Fin p) : E :=
  (Real.sqrt (2*h : ℝ))⁻¹ • ∑ j : Fin h,
    (EuclideanSpace.single (e (i,j,false)) 1 - EuclideanSpace.single (e (i,j,true)) 1)

def blockSupport (e : T ↪ α) : Finset α := Finset.univ.map e

omit [DecidableEq α] in
theorem sum_coord {ι : Type*} (s : Finset ι) (F : ι → E) (a : α) :
    (∑ i∈s,F i) a = ∑ i∈s,F i a :=
  map_sum (PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : α => ℝ) a : E →ₗ[ℝ] ℝ) F s

omit [DecidableEq α] in
theorem blockSupport_card (e : T ↪ α) : (blockSupport e).card = p*(2*h) := by
  simp [blockSupport]
  omega

theorem blockVector_outside (e : T ↪ α) (i : Fin p) {a : α} (ha : a∉blockSupport e) :
    (blockVector e i) a = 0 := by
  have H (x : T) : e x ≠ a := by
    intro hx
    apply ha
    exact Finset.mem_map.mpr ⟨x,Finset.mem_univ _,hx⟩
  simp [blockVector,sum_coord,EuclideanSpace.single,Ne.symm (H _)]

theorem blockVector_at (e : T ↪ α) (i k : Fin p) (j : Fin h) (b : Bool) :
    (blockVector e i) (e (k,j,b)) =
      if i=k then (if b then -1 else 1) / Real.sqrt (2*h : ℝ) else 0 := by
  unfold blockVector
  rw [PiLp.smul_apply,smul_eq_mul,sum_coord]
  by_cases hI : i=k
  · subst k
    rw [Finset.sum_eq_single j]
    · cases b <;> simp [EuclideanSpace.single, e.injective.eq_iff,div_eq_mul_inv]
    · intro t _ ht
      cases b <;> simp [EuclideanSpace.single,e.injective.eq_iff,ht]
    · simp
  · rw [ite_eq_right hI,Finset.sum_eq_zero,mul_zero]
    intro t _
    cases b <;> simp [EuclideanSpace.single,e.injective.eq_iff,hI]

#print axioms blockVector_at
end KiwiLean.Wave42_6
