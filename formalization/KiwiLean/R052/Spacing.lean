module

public import KiwiLean.R052.Order
import Mathlib.Data.Finset.Sort

@[expose] public section

open Finset
namespace KiwiLean.R052

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Lift the increasing enumeration of the values of f to points of U. -/
private theorem enumerate_by (f : α → ℕ) {U : Finset α}
    (inj : Set.InjOn f (↑U : Set α)) :
    ∃ w : Fin U.card → α, (∀ i, w i ∈ U) ∧ StrictMono (f ∘ w) := by
  have hc := card_image_of_injOn inj
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun i =>
    mem_image.mp (orderEmbOfFin_mem (U.image f) hc i)
  refine ⟨w, fun i => (hw i).1, ?_⟩
  have eq : f ∘ w = (U.image f).orderEmbOfFin hc := funext fun i => (hw i).2
  rw [eq]
  exact ((U.image f).orderEmbOfFin hc).strictMono

private theorem select_indices {n k : ℕ} {U : Finset α} {w : Fin n → α}
    (hw : ∀ i, w i ∈ U) (hinj : Function.Injective w)
    (idx : Fin k → Fin n) (hidx : StrictMono idx) :
    univ.image (w ∘ idx) ⊆ U ∧ (univ.image (w ∘ idx)).card = k := by
  refine ⟨image_subset_iff.mpr (fun i _ => hw (idx i)), ?_⟩
  rw [card_image_of_injective _ (hinj.comp hidx.injective), card_univ, Fintype.card_fin]

theorem split_before (f : α → ℕ) {U : Finset α} (inj : Set.InjOn f (↑U : Set α))
    (a b : ℕ) (size : a+b ≤ U.card) :
    ∃ A B : Finset α, A ∪ B ⊆ U ∧ A.card = a ∧ B.card = b ∧ Before f A B := by
  obtain ⟨w, hw, hmono⟩ := enumerate_by f inj
  let l (i : Fin a) : Fin U.card := ⟨i, by omega⟩
  let r (i : Fin b) : Fin U.card := ⟨a + i, by omega⟩
  obtain ⟨hl, cl⟩ := select_indices hw hmono.injective.of_comp l (by
    intro i j h; simp only [Fin.lt_def, l]; omega)
  obtain ⟨hr, cr⟩ := select_indices hw hmono.injective.of_comp r (by
    intro i j h; simp only [Fin.lt_def, r]; omega)
  refine ⟨_, _, union_subset hl hr, cl, cr, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  exact hmono (show l i < r j by simp only [Fin.lt_def, l, r]; omega)

/-- Take alternate points of the middle interval, leaving a separator after each. -/
theorem spaced_subset (f : α → ℕ) {U : Finset α} (inj : Set.InjOn f (↑U : Set α))
    (q t : ℕ) (size : 2*q+2*t+1 ≤ U.card) :
    ∃ L X Z R : Finset α, L ∪ X ∪ Z ∪ R ⊆ U ∧
      L.card = q ∧ R.card = q ∧ X.card = t ∧
      Before f L (X ∪ Z) ∧ Before f (X ∪ Z) R ∧ Disjoint X Z ∧
      (∀ x ∈ X, ∀ y ∈ X, f x < f y → ∃ z ∈ Z, f x < f z ∧ f z < f y) := by
  obtain ⟨w, hw, hmono⟩ := enumerate_by f inj
  let l (i : Fin q) : Fin U.card := ⟨i, by omega⟩
  let x (i : Fin t) : Fin U.card := ⟨q + 2*i, by omega⟩
  let z (i : Fin t) : Fin U.card := ⟨q + 2*i + 1, by omega⟩
  let r (i : Fin q) : Fin U.card := ⟨q + 2*t + i, by omega⟩
  have winj := hmono.injective.of_comp
  obtain ⟨hl, cl⟩ := select_indices hw winj l (by
    intro i j h; simp only [Fin.lt_def, l]; omega)
  obtain ⟨hx, cx⟩ := select_indices hw winj x (by
    intro i j h; simp only [Fin.lt_def, x]; omega)
  obtain ⟨hz, _⟩ := select_indices hw winj z (by
    intro i j h; simp only [Fin.lt_def, z]; omega)
  obtain ⟨hr, cr⟩ := select_indices hw winj r (by
    intro i j h; simp only [Fin.lt_def, r]; omega)
  refine ⟨_, _, _, _, union_subset (union_subset (union_subset hl hx) hz) hr,
    cl, cr, cx, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    rcases mem_union.mp hb with h | h
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hmono (show l i < x j by simp only [Fin.lt_def, l, x]; omega)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hmono (show l i < z j by simp only [Fin.lt_def, l, z]; omega)
  · intro a ha b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rcases mem_union.mp ha with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hmono (show x i < r j by simp only [Fin.lt_def, x, r]; omega)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact hmono (show z i < r j by simp only [Fin.lt_def, z, r]; omega)
  · refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, eq⟩ := mem_image.mp hb
    have h : z j = x i := winj eq
    simp only [z, x, Fin.mk.injEq] at h
    omega
  · intro a ha b hb h
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    have hij : x i < x j := hmono.lt_iff_lt.mp h
    refine ⟨_, mem_image_of_mem (w ∘ z) (mem_univ i), hmono ?_, hmono ?_⟩
    · simp only [Fin.lt_def, x, z]; omega
    · simp only [Fin.lt_def, x, z] at hij ⊢; omega

/-- Cut the first q*m elements into m consecutive blocks of size q. -/
theorem many_blocks (f : α → ℕ) {U : Finset α} (inj : Set.InjOn f (↑U : Set α))
    (q m : ℕ) (size : q*m ≤ U.card) :
    ∃ W : Fin m → Finset α, (∀ i, W i ⊆ U ∧ (W i).card = q) ∧
      (∀ i j, i < j → Before f (W i) (W j)) := by
  obtain ⟨w, hw, hmono⟩ := enumerate_by f inj
  let idx (i : Fin m) (k : Fin q) : Fin U.card := ⟨q*i.val + k, by
    have hi := Nat.mul_le_mul_left q i.isLt
    rw [Nat.mul_succ] at hi
    omega⟩
  refine ⟨fun i => univ.image (w ∘ idx i), fun i =>
    select_indices hw hmono.injective.of_comp (idx i) ?_, ?_⟩
  · intro a b hab
    simp only [Fin.lt_def, idx]
    omega
  · intro i j hij a ha b hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp ha
    obtain ⟨l, _, rfl⟩ := mem_image.mp hb
    have h := Nat.mul_le_mul_left q (show i.val.succ ≤ j.val from hij)
    rw [Nat.mul_succ] at h
    exact hmono (show idx i k < idx j l by simp only [Fin.lt_def, idx]; omega)

end KiwiLean.R052
