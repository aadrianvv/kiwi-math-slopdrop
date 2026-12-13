import KiwiLean.P6c.LocalBalance
import Mathlib.Data.Fin.Tuple.Sort

/-! Relabeling the finite center set does not affect the nested extension
objective. Thus a labeled maximizer yields a sorted maximizer, even in the
presence of repeated degrees. -/
noncomputable section
namespace KiwiLean.P6c.Global
open Finset

variable {A B : Type} [DecidableEq A] [DecidableEq B]

private theorem sizes_relabel (e : A ≃ B) (d : B → ℕ) (L : List A) : ∀ M : List A,
    Local.sizes d (M.map e) (L.map e) = Local.sizes (d ∘ e) M L := by
  have H (S : List A) : (S.map e).toFinset.sup d = S.toFinset.sup (d ∘ e) := by
    induction S with
    | nil => simp
    | cons a S ih =>
      simp only [List.map_cons, List.toFinset_cons, Finset.sup_insert, ih, Function.comp_apply]
  induction L with
  | nil => simp [Local.sizes]
  | cons a L ih =>
    intro M
    rw [List.map_cons, Local.sizes, Local.sizes, ← List.map_cons, H, List.length_map, ih]

variable [Fintype A] [Fintype B] {r m N : ℕ}

theorem W_relabel (e : A ≃ B) (d : B → ℕ) : Local.W (d ∘ e) = Local.W d := by
  let E : CenterPermutation A ≃ CenterPermutation B :=
    Equiv.equivCongr (finCongr (Fintype.card_congr e)) e
  have H (σ : CenterPermutation A) :
      List.ofFn (E σ) = (List.ofFn σ).map e := by
    rw [List.map_ofFn]
    exact (List.ofFn_congr (Fintype.card_congr e) (e ∘ σ)).symm
  unfold Local.W
  rw [← Equiv.sum_comp E (fun σ ↦ ((Local.sizes d [] (List.ofFn σ)).prod : ℝ)⁻¹)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [H]
  have hs := sizes_relabel e d (List.ofFn σ) []
  rw [List.map_nil] at hs
  rw [hs]

theorem sorted_relabel (hr : Fintype.card A = r) (d : A → ℕ) :
    ∃ e : Fin r ≃ A, Antitone (d ∘ e) ∧ (∑ i, d (e i)) = ∑ a, d a ∧
      Local.W (d ∘ e) = Local.W d := by
  let base : Fin r ≃ A := (Fintype.equivFinOfCardEq hr).symm
  let f : Fin r → ℕᵒᵈ := fun i ↦ OrderDual.toDual (d (base i))
  let e := (Tuple.sort f).trans base
  refine ⟨e, ?_, Equiv.sum_comp e d, W_relabel e d⟩
  intro i j hij
  exact Tuple.monotone_sort f hij

def LabeledMax (N m : ℕ) (d : A → ℕ) : Prop :=
  (∀ a, d a ≤ N) ∧ (∑ a, d a) = m ∧
  ∀ u : A → ℕ, (∀ a, u a ≤ N) → (∑ a, u a) = m → Local.W u ≤ Local.W d

/-- The final conjunction is definitionally SortedMax N m (d ∘ e).
Spelling it out avoids importing the optimizer classification. -/
theorem sortedMax_of_labeled (hr : Fintype.card A = r) {d : A → ℕ}
    (hd : LabeledMax N m d) :
    ∃ e : Fin r ≃ A, Local.W (d ∘ e) = Local.W d ∧
      Antitone (d ∘ e) ∧ (∀ i, (d ∘ e) i ≤ N) ∧ (∑ i, (d ∘ e) i) = m ∧
      ∀ u : Fin r → ℕ, Antitone u → (∀ i, u i ≤ N) → (∑ i, u i) = m →
        Local.W u ≤ Local.W (d ∘ e) := by
  obtain ⟨e, he, hs, hw⟩ := sorted_relabel hr d
  refine ⟨e, hw, he, fun i ↦ hd.1 (e i), hs.trans hd.2.1, ?_⟩
  intro u _ hu hsum
  rw [hw, ← W_relabel e.symm u]
  exact hd.2.2 (u ∘ e.symm) (fun a ↦ hu _) ((Equiv.sum_comp e.symm u).trans hsum)

/-- Conversely, sorted optimality already dominates every labeled competitor. -/
theorem labeled_of_sortedMax (e : Fin r ≃ A) {d : A → ℕ}
    (hd : Antitone (d ∘ e) ∧ (∀ i, (d ∘ e) i ≤ N) ∧ (∑ i, (d ∘ e) i) = m ∧
      ∀ u : Fin r → ℕ, Antitone u → (∀ i, u i ≤ N) → (∑ i, u i) = m →
        Local.W u ≤ Local.W (d ∘ e)) :
    LabeledMax N m d := by
  refine ⟨?_, (Equiv.sum_comp e d).symm.trans hd.2.2.1, ?_⟩
  · intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    exact hd.2.1 i
  · intro u hu hsum
    have hr : Fintype.card A = r := (Fintype.card_congr e.symm).trans (Fintype.card_fin r)
    obtain ⟨f, hf, hs, hw⟩ := sorted_relabel hr u
    rw [← hw, ← W_relabel e d]
    exact hd.2.2.2 (u ∘ f) hf (fun i ↦ hu _) (hs.trans hsum)

#print axioms W_relabel
#print axioms sorted_relabel
#print axioms sortedMax_of_labeled
#print axioms labeled_of_sortedMax
end KiwiLean.P6c.Global
end
