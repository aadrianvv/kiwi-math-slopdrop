import KiwiLean.R418.Compression
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-! Simultaneous local-to-global orbit matching for R418 §§7–8.
Local types are compared over every finite part of the exterior; no element of
the group fixing the entire exterior is presumed to exist. -/
namespace KiwiLean.R418

variable {α ι : Type*} [Fintype ι]

/-- The exact equivalence tested over finite exterior sets, for tuples. -/
def ExteriorTupleTypeEq (G : Subgroup (Equiv.Perm α)) (C : Set α) {n : ℕ}
    (x y : Fin n → α) : Prop :=
  ∀ D : Finset α, (∀ d ∈ D, d ∉ C) → ∃ g ∈ G,
    (∀ d ∈ D, g d = d) ∧ (∀ j, g (x j) = y j)

/-- The exact equivalence tested over finite exterior sets, for unordered
finite sets. -/
def ExteriorSetTypeEq (G : Subgroup (Equiv.Perm α)) (C : Set α)
    (x y : Finset α) : Prop :=
  ∀ D : Finset α, (∀ d ∈ D, d ∉ C) → ∃ g ∈ G,
    (∀ d ∈ D, g d = d) ∧ (∀ z : α, (∃ w ∈ x, g w = z) ↔ z ∈ y)

/-- Matching one component at a time proves that agreement of exterior tuple
types on every component implies agreement of the global labelled orbit. -/
theorem assemble_tuple_types (G : Subgroup (Equiv.Perm α)) (C : ι → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (n : ι → ℕ) (x y : ∀ i, Fin (n i) → α)
    (hx : ∀ i j, x i j ∈ C i) (hy : ∀ i j, y i j ∈ C i)
    (he : ∀ i, ExteriorTupleTypeEq G (C i) (x i) (y i)) :
    ∃ g ∈ G, ∀ i j, g (x i j) = y i j := by
  classical
  have step (S : Finset ι) : ∃ g ∈ G, ∀ i j,
      g (x i j) = if i ∈ S then y i j else x i j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      let D := (Finset.univ.erase a).biUnion (fun i =>
        Finset.univ.image (x i) ∪ Finset.univ.image (y i))
      have hd : ∀ d ∈ D, d ∉ C a := by
        intro d h hdC
        obtain ⟨i,hi,hd'⟩ := Finset.mem_biUnion.mp h
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rcases Finset.mem_union.mp hd' with hd' | hd'
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd'
          exact Set.disjoint_left.mp (hdisj i a hia) (hx i j) hdC
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd'
          exact Set.disjoint_left.mp (hdisj i a hia) (hy i j) hdC
      have hxD : ∀ i, i ≠ a → ∀ j, x i j ∈ D := by
        intro i hi j
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have hyD : ∀ i, i ≠ a → ∀ j, y i j ∈ D := by
        intro i hi j
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      obtain ⟨k,hk,hfix,hmatch⟩ := he a D hd
      refine ⟨k*g,G.mul_mem hk hg,?_⟩
      intro i j
      change k (g (x i j)) = _
      rw [hg']
      by_cases hia : i = a
      · subst i; simp [ha,hmatch]
      · simp only [Finset.mem_insert,hia,false_or]
        by_cases hiS : i ∈ S
        · simp only [hiS,ite_true]; exact hfix _ (hyD i hia j)
        · simp only [hiS,ite_false]; exact hfix _ (hxD i hia j)
  obtain ⟨g,hg,hg'⟩ := step Finset.univ
  exact ⟨g,hg,by simpa using hg'⟩

/-- Matching one component at a time also works for unordered finite sets,
where the automorphism need only carry each set onto its partner. -/
theorem assemble_set_types (G : Subgroup (Equiv.Perm α)) (C : ι → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (x y : ι → Finset α)
    (hx : ∀ i z, z ∈ x i → z ∈ C i) (hy : ∀ i z, z ∈ y i → z ∈ C i)
    (he : ∀ i, ExteriorSetTypeEq G (C i) (x i) (y i)) :
    ∃ g ∈ G, ∀ i z, (∃ w ∈ x i, g w = z) ↔ z ∈ y i := by
  classical
  have step (S : Finset ι) : ∃ g ∈ G, ∀ i z,
      (∃ w ∈ x i, g w = z) ↔ z ∈ if i ∈ S then y i else x i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      let D := (Finset.univ.erase a).biUnion (fun i => x i ∪ y i)
      have hd : ∀ d ∈ D, d ∉ C a := by
        intro d h hdC
        obtain ⟨i,hi,hd'⟩ := Finset.mem_biUnion.mp h
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rcases Finset.mem_union.mp hd' with hd' | hd'
        · exact Set.disjoint_left.mp (hdisj i a hia) (hx i d hd') hdC
        · exact Set.disjoint_left.mp (hdisj i a hia) (hy i d hd') hdC
      have hxD : ∀ i, i ≠ a → ∀ z ∈ x i, z ∈ D := by
        intro i hi z hz
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_left _ hz⟩
      have hyD : ∀ i, i ≠ a → ∀ z ∈ y i, z ∈ D := by
        intro i hi z hz
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_right _ hz⟩
      obtain ⟨k,hk,hfix,hmatch⟩ := he a D hd
      refine ⟨k*g,G.mul_mem hk hg,?_⟩
      intro i z
      have hcomposition : (∃ w ∈ x i, (k*g) w = z) ↔
        (∃ w ∈ if i ∈ S then y i else x i, k w = z) := by
        constructor
        · rintro ⟨w,hw,heq⟩
          exact ⟨g w,(hg' i _).mp ⟨w,hw,rfl⟩,heq⟩
        · rintro ⟨w,hw,heq⟩
          obtain ⟨u,hu,egu⟩ := (hg' i _).mpr hw
          exact ⟨u,hu,by change k (g u) = z; rw [egu,heq]⟩
      rw [hcomposition]
      by_cases hia : i = a
      · subst i; simpa [ha] using hmatch z
      · simp only [Finset.mem_insert,hia,false_or]
        by_cases hiS : i ∈ S
        · simp only [hiS,ite_true]
          constructor
          · rintro ⟨w,hw,rfl⟩
            simpa [hfix w (hyD i hia w hw)] using hw
          · intro hz
            exact ⟨z,hz,hfix z (hyD i hia z hz)⟩
        · simp only [hiS,ite_false]
          constructor
          · rintro ⟨w,hw,rfl⟩
            simpa [hfix w (hxD i hia w hw)] using hw
          · intro hz
            exact ⟨z,hz,hfix z (hxD i hia z hz)⟩
  obtain ⟨g,hg,hg'⟩ := step Finset.univ
  exact ⟨g,hg,by simpa using hg'⟩

end KiwiLean.R418
