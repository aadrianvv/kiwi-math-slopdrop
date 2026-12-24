import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.CutProfileBase
import Mathlib.Data.Finset.Sort

/-! A same-left-count orbit match is *derived* from literal first-order
mutual indiscernibility of the two sides over a singleton. First change
the left subtuple fixing the old right-side points, then change the right
subtuple fixing the new left-side points. No automorphism fixing the
whole opposite infinite side is required. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)}

noncomputable def leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : Finset (Fin n) := by
  classical exact univ.filter fun j => p j ∈ L

@[simp] theorem mem_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) (i : Fin n) :
    i ∈ leftSlots L p ↔ p i ∈ L := by classical simp [leftSlots]

theorem card_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) :
    (leftSlots L p).card = leftCount L p := by
  classical
  simp only [leftCount,indexBlock,filter_map,card_map,leftSlots]
  rfl

/-- Initial subsets of a finite linear order are determined by their
cardinality. In particular equal left counts identify the actual slots,
not just a bijection between unnamed sets of slots. -/
theorem equal_leftSlots {L : Set ι} (hL : IsLowerSet L) {n : ℕ}
    (p q : Fin n ↪o ι) (h : leftCount L p = leftCount L q) :
    leftSlots L p = leftSlots L q := by
  classical
  have hc : (leftSlots L p).card = (leftSlots L q).card := by simpa only [card_leftSlots] using h
  by_cases hsub : leftSlots L p ⊆ leftSlots L q
  · exact eq_of_subset_of_card_le hsub hc.ge
  · obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hsub
    have H : leftSlots L q ⊆ leftSlots L p := by
      intro b hb
      rcases le_total b a with hba | hab
      · exact (mem_leftSlots ..).mpr (hL (p.monotone hba) ((mem_leftSlots ..).mp ha))
      · exact False.elim (ha' ((mem_leftSlots ..).mpr (hL (q.monotone hab) ((mem_leftSlots ..).mp hb))))
    exact (eq_of_subset_of_card_le H hc.le).symm

/-- Literal formula-indiscernibility on S over the named point and all
entries of T; each formula has only finitely many parameters. -/
def FormulaSideIndiscernible (G : Subgroup (Equiv.Perm α)) (I : ι → α)
    (S T : Set ι) (y : α) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a = y ∨ a ∈ I '' T) →
    ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ S) → (∀ j, q j ∈ S) →
      SameFormulasOver G D (I ∘ p) (I ∘ q)

private lemma partial_row_match {I : ι → α} {S : Set ι} {D : Finset α}
    (ind : OrbitIndiscernibleOn G I S D) {n : ℕ} (p q : Fin n ↪o ι) (U : Finset (Fin n))
    (hp : ∀ j ∈ U, p j ∈ S) (hq : ∀ j ∈ U, q j ∈ S) :
    ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ ∀ j ∈ U, g (I (p j)) = I (q j) := by
  classical
  let e := U.orderEmbOfFin rfl
  have hm := ind U.card (e.trans p) (e.trans q)
    (fun j => hp (e j) (U.orderEmbOfFin_mem rfl j)) (fun j => hq (e j) (U.orderEmbOfFin_mem rfl j))
  obtain ⟨g,hg,hD,hg'⟩ := hm
  refine ⟨g,hg,hD,?_⟩
  intro j hj
  have Hr : j ∈ Set.range e := by simpa [e,range_orderEmbOfFin] using hj
  obtain ⟨i,rfl⟩ := Hr
  exact hg' i

theorem cutProfile_of_mutual_formula_indiscernibility (I : ι → α) (y : α) (L R : Set ι)
    (lower : IsLowerSet L) (left : FormulaSideIndiscernible G I L R y)
    (right : FormulaSideIndiscernible G I R L y) :
    CutProfileInvariant G I y (L ∪ R) L := by
  classical
  intro n p q hp hq counts
  let A := leftSlots L p
  let B := univ \ A
  have HA := equal_leftSlots lower p q counts
  have haP (j : Fin n) : j ∈ A ↔ p j ∈ L := mem_leftSlots ..
  have haQ (j : Fin n) : j ∈ A ↔ q j ∈ L := by rw [show A=leftSlots L q from HA]; exact mem_leftSlots ..
  have hb (j : Fin n) : j ∈ B ↔ j ∉ A := by simp [B]
  have hbP (j : Fin n) (hj : j ∈ B) : p j ∈ R := (hp j).resolve_left (fun H => (hb j).mp hj ((haP j).mpr H))
  have hbQ (j : Fin n) (hj : j ∈ B) : q j ∈ R := (hq j).resolve_left (fun H => (hb j).mp hj ((haQ j).mpr H))
  let D := insert y (B.image (I ∘ p))
  have hD : ∀ a ∈ D, a=y ∨ a∈I '' R := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨p j,hbP j hj,rfl⟩
  let E := insert y (A.image (I ∘ q))
  have hE : ∀ a ∈ E, a=y ∨ a∈I '' L := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨q j,(haQ j).mp hj,rfl⟩
  obtain ⟨g,hg,hfix,hmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I L D).mpr (left D hD)) p q A
    (fun j => (haP j).mp) (fun j => (haQ j).mp)
  obtain ⟨f,hf,ffix,fmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I R E).mpr (right E hE)) p q B hbP hbQ
  refine ⟨f*g,G.mul_mem hf hg,?_,?_⟩
  · intro a ha
    have e : a=y := Finset.mem_singleton.mp ha
    subst a
    change f (g y)=y
    rw [hfix y (mem_insert_self ..),ffix y (mem_insert_self ..)]
  · intro j
    change f (g (I (p j)))=I (q j)
    by_cases hj : j ∈ A
    · rw [hmove j hj]
      exact ffix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ q) hj))
    · have hB := (hb j).mpr hj
      have hgfix : g (I (p j)) = I (p j) := hfix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ p) hB))
      rw [hgfix]
      exact fmove j hB

#print axioms cutProfile_of_mutual_formula_indiscernibility
end KiwiLean.R418
