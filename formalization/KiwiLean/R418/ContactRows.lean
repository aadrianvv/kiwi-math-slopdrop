import KiwiLean.R418.ContactThinning
import KiwiLean.R418.RobustCut
import Mathlib.Data.Finset.Image

/-! From singleton exceptions on the opposite sequence to two disjoint
infinite row families with **no** surviving exceptional incidence. -/
namespace KiwiLean.R418

open Finset

private noncomputable def targetRow {α : Type*} (p : ℕ × Fin 2 ↪ α) (e : Option α) (defaultRow : ℕ) : ℕ := by
  classical exact if h : ∃ z, some (p z) = e then h.choose.1 else defaultRow

private theorem targetRow_of_eq {α : Type*} (p : ℕ × Fin 2 ↪ α) {e : Option α}
    {j : ℕ} {d : Fin 2} (he : e = some (p (j,d))) (i : ℕ) : targetRow p e i = j := by
  classical
  have h : ∃ z, some (p z) = e := ⟨(j,d),he.symm⟩
  rw [targetRow,dite_eq_left h]
  exact congrArg Prod.fst (p.injective (Option.some.inj (h.choose_spec.trans he)))

/-- The images of all the even and all the odd input positions of a single
injection into an infinite natural set give two infinite disjoint parts. -/
theorem split_infinite_rows {U : Set ℕ} (hU : U.Infinite) :
    ∃ T S : Set ℕ, T ⊆ U ∧ S ⊆ U ∧ T.Infinite ∧ S.Infinite ∧ Disjoint T S := by
  classical
  let : Infinite U := hU.to_subtype
  let e := (Infinite.natEmbedding U).trans (Function.Embedding.subtype (· ∈ U))
  let a (n : ℕ) := e (2*n)
  let b (n : ℕ) := e (2*n+1)
  have ai : Function.Injective a := fun _ _ H => by have := e.injective H; omega
  have bi : Function.Injective b := fun _ _ H => by have := e.injective H; omega
  refine ⟨Set.range a,Set.range b,?_,?_,Set.infinite_range_of_injective ai,Set.infinite_range_of_injective bi,?_⟩
  · rintro _ ⟨n,rfl⟩; exact (Infinite.natEmbedding U (2*n)).property
  · rintro _ ⟨n,rfl⟩; exact (Infinite.natEmbedding U (2*n+1)).property
  · apply Set.disjoint_left.mpr
    rintro _ ⟨n,rfl⟩ ⟨m,hm⟩; have := e.injective hm; omega

/-- Each row contains exactly two terms of each original sequence, one on
each side of its cut. An entry may designate at most one exception in the
other sequence. Infinite thinning removes *all* inter-family exceptions,
even if infinitely many sources designate a fixed target. -/
theorem mutually_exception_free_rows {α β : Type*} (a : ℕ × Fin 2 ↪ α) (b : ℕ × Fin 2 ↪ β)
    (A : ℕ × Fin 2 → Option β) (B : ℕ × Fin 2 → Option α) :
    ∃ T S : Set ℕ, T.Infinite ∧ S.Infinite ∧ Disjoint T S ∧
      ∀ i ∈ T, ∀ j ∈ S, ∀ c d, A (i,c) ≠ some (b (j,d)) ∧ B (j,d) ≠ some (a (i,c)) := by
  classical
  let outA (i : ℕ) (c : Fin 2) := targetRow b (A (i,c)) i
  let outB (i : ℕ) (c : Fin 2) := targetRow a (B (i,c)) i
  let bad (i : ℕ) := univ.image (outA i) ∪ univ.image (outB i)
  have bound (i : ℕ) : (bad i).card ≤ 4 := calc
    _ ≤ (univ.image (outA i)).card + (univ.image (outB i)).card := card_union_le ..
    _ ≤ (univ : Finset (Fin 2)).card + (univ : Finset (Fin 2)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp
  obtain ⟨U,_,hU,free⟩ := bounded_designation_thinning 4 Set.univ Set.infinite_univ bad (fun i _ => bound i)
  obtain ⟨T,S,hT,hS,iT,iS,ds⟩ := split_infinite_rows hU
  refine ⟨T,S,iT,iS,ds,?_⟩
  intro i hi j hj c d
  have ne : i ≠ j := fun H => (Set.disjoint_left.mp ds) (H ▸ hi) hj
  constructor
  · intro H; apply free i (hT hi) j (hS hj) ne
    rw [← targetRow_of_eq b H i]; exact mem_union_left _ (mem_image_of_mem (outA i) (mem_univ c))
  · intro H; apply free j (hS hj) i (hT hi) ne.symm
    rw [← targetRow_of_eq a H j]; exact mem_union_right _ (mem_image_of_mem (outB j) (mem_univ d))

/-- The same data point still breaks a selected subsequence retaining
infinitely many indices on *each* side: both adjacent counts are again
realized on that genuinely smaller sequence. -/
theorem cut_break_on_thinning {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}
    (I : ι → α) (y : α) (J L T : Set ι) (hT : T ⊆ J) (left : (T ∩ L).Infinite)
    (right : (T \ L).Infinite) {n : ℕ} (r : Fin n)
    (witness : ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
       leftCount L p = r.val → leftCount L q = r.val+1 → ¬MatchOrbit G {y} (I ∘ p) (I ∘ q)) :
    ¬OrbitIndiscernibleOn G I T {y} := by
  obtain ⟨p,hp,cp⟩ := realize_left_count T L left right r.isLt.le
  obtain ⟨q,hq,cq⟩ := realize_left_count T L left right r.isLt
  exact fun H => witness p q (fun j => hT (hp j)) (fun j => hT (hq j)) cp cq (H n p q hp hq)

#print axioms mutually_exception_free_rows
#print axioms cut_break_on_thinning
end KiwiLean.R418
