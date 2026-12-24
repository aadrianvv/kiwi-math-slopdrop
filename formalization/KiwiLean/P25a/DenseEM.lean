import KiwiLean.P25a.PatchUnion
import KiwiLean.R418.NamedTupleDenseStretch

/-! The finite hereditary row extraction of R418 on the rational order.
It preserves each prescribed finite observation on an actual finite
sublist without naming the exterior as part of the extraction. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α}

theorem dense_em [Infinite α] (o : ∀ n, Finite (TupleOrbits G α n)) (w : ℕ)
    (P : (n : ℕ) → (Fin n → Fin w → α) → Prop)
    (inv : ∀ n v v' (g : G), (∀ i j, g.val (v i j) = v' i j) → P n v → P n v')
    (pull : ∀ n m (v : Fin n → Fin w → α) (e : Fin m ↪o Fin n), P n v → P m (v ∘ e))
    (possible : ∀ n, ∃ v, P n v) :
    ∃ J : ℚ → Fin w → α, TupleRowIndiscernible G ∅ J ∧
      ∀ n (e : Fin n ↪o ℚ), P n (J ∘ e) := by
  classical
  have inv' (n : ℕ) (v v' : Fin n → Fin w → α) (g : G)
      (_ : ∀ z ∈ (∅ : Finset α), g.val z = z) (m : ∀ i j, g.val (v i j) = v' i j) :
      P n v ↔ P n v' :=
    ⟨inv n v v' g m,inv n v' v g⁻¹ (fun i j => g.val.symm_apply_eq.mpr (m i j).symm)⟩
  obtain ⟨I,ind,h⟩ := hereditary_tuple_row_em G o ∅ w P inv' pull possible
  let H := pointTupleAction G ∅ w
  let src (i : ℤ) : PointTupleSort α w := Sum.inr (I i)
  obtain ⟨f,_,copy⟩ := dense_copy_of_orbit_indiscernible H ∅
    (tuple_sort_oligomorphic G o ∅ w) src (tuple_row_indiscernible_lift G ∅ I ind)
  have each (z : ℚ) : ∃ t, f z = Sum.inr t := by
    let e : Fin 1 ↪o ℚ := .ofStrictMono (fun _ => z)
      (fun _ _ h => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim)
    let d := (nonempty_orderEmbedding_of_finite_infinite (Fin 1) ℤ).some
    obtain ⟨g,⟨a,_,rfl⟩,_,mv⟩ := (copy 1 e d).symm
    exact ⟨a ∘ I (d 0),(mv 0).symm⟩
  choose J eq using each
  have move (n : ℕ) (e : Fin n ↪o ℚ) (d : Fin n ↪o ℤ) :
      ∃ g : G, ∀ i j, g.val (I (d i) j) = J (e i) j := by
    obtain ⟨g,⟨a,ha,rfl⟩,_,mv⟩ := (copy n e d).symm
    refine ⟨⟨a,ha.1⟩,?_⟩
    intro i j
    have same : (Sum.inr (a ∘ I (d i)) : PointTupleSort α w) = Sum.inr (J (e i)) :=
      (mv i).trans (eq _)
    exact congrFun (Sum.inr.inj same) j
  refine ⟨J,?_,?_⟩
  · intro n p q
    let d := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℤ).some
    obtain ⟨g,hg⟩ := move n p d
    obtain ⟨f,hf⟩ := move n q d
    refine ⟨f*g⁻¹,by simp,?_⟩
    intro i j
    change f.val (g.val.symm (J (p i) j)) = J (q i) j
    rw [← hg i j,g.val.symm_apply_apply,hf]
  · intro n e
    let d := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℤ).some
    obtain ⟨g,hg⟩ := move n e d
    exact inv _ _ _ g hg (h n d)

#print axioms dense_em
end KiwiLean.P25a
