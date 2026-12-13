module

public import KiwiLean.P16a.SharpPermutationEvent
public import KiwiLean.P16a.SharpSum

/-! Four independent permutation columns give many rows with no small
overfull support. Enlarging rows to size four preserves this property. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset
noncomputable section

namespace Sharp
variable {α : Type} [Fintype α] [DecidableEq α]

def row (σ : Fin 4 → Equiv.Perm α) (x : α) : Finset α :=
  univ.image (fun i => σ i x)

omit [Fintype α] in
private lemma supported_le (σ : Fin 4 → Equiv.Perm α) (I S : Finset α) :
    #{x ∈ I | row σ x ⊆ S} ≤ S.card := by
  refine card_le_card_of_injOn (σ 0) ?_ (σ 0).injective.injOn
  intro x hx
  exact (mem_filter.mp hx).2 (mem_image_of_mem (fun i => σ i x) (mem_univ 0))

private lemma hit_of_rows {σ : Fin 4 → Equiv.Perm α} {D I S : Finset α}
    (h : D ⊆ I.filter (fun x => row σ x ⊆ S)) (i : Fin 4) : σ i ∈ hit D S := by
  refine mem_filter.mpr ⟨mem_univ _, fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (h hx)).2 (mem_image_of_mem (fun j => σ j x) (mem_univ i))

private lemma good_rows (Q : Finset α) (L : ℕ) (hn : 0 < Fintype.card α)
    (hsum : (∑ s ∈ range (L+1), ∑ e ∈ Icc 1 (min s Q.card),
      cost (Fintype.card α) Q.card s e) < 1) :
    ∃ B : α ⊕ ↥Q → Finset α, (∀ i, (B i).card ≤ 4) ∧
      ∀ S : Finset α, S.card ≤ L → #{i | B i ⊆ S} ≤ S.card := by
  obtain ⟨T,hT⟩ := avoid Q L hn hsum
  let σ (i : Fin 4) := (T i).1
  let τ (i : Fin 4) := (T i).2
  let B : α ⊕ ↥Q → Finset α := Sum.elim (row σ) (fun x => row τ x.val)
  refine ⟨B, ?_, ?_⟩
  · have hb (f : Fin 4 → Equiv.Perm α) (x : α) : (row f x).card ≤ 4 :=
      card_image_le.trans (by simp)
    exact fun i => Sum.rec (hb σ) (fun x => hb τ x.val) i
  · intro S hS
    let D := univ.filter (fun x => row σ x ⊆ S)
    let E := Q.filter (fun x => row τ x ⊆ S)
    have he : #{i | B i ⊆ S} = D.card + E.card := by
      unfold D E
      rw [card_filter, Fintype.sum_sum_type,card_filter,card_filter]
      exact congrArg (_ + ·) (sum_coe_sort Q (fun x => if row τ x ⊆ S then 1 else 0))
    rw [he]
    by_contra! h
    have hd : D.card ≤ S.card := supported_le σ _ _
    have he₁ : E.card ≤ S.card := supported_le τ _ _
    have he₂ : E.card ≤ Q.card := card_filter_le _ _
    have he₃ : E.card ∈ Icc 1 (min S.card Q.card) := mem_Icc.mpr
      ⟨by omega,le_min he₁ he₂⟩
    obtain ⟨D',hd',hdc⟩ := exists_subset_card_eq
      (show S.card+1-E.card ≤ D.card by omega)
    apply hT S.card (mem_range.mpr (by omega)) E.card he₃
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    refine mem_biUnion.mpr ⟨D',mem_powersetCard.mpr ⟨subset_univ _,hdc⟩,?_⟩
    refine mem_biUnion.mpr ⟨E,mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨hit_of_rows hd' i,hit_of_rows (σ := τ) (I := Q) Subset.rfl i⟩

end Sharp

/-- The extra rows use a second independent permutation in each column,
restricted to a set of size `t`. Repetitions within a row are removed
before padding to a four-element subset of the pool. -/
theorem exists_sharp_permutation {N t L : ℕ} {P : Finset ℕ}
    (hP : P.card = N) (hn : 4 ≤ N) (ht : t ≤ N)
    (hsum : (∑ s ∈ range (L+1), ∑ e ∈ Icc 1 (min s t),
      let d := s+1-e
      (N.choose s : ℝ) * N.choose d * t.choose e *
        (((s.choose d : ℝ) / N.choose d) * ((s:ℝ)/N)^e)^4) < 1) :
    ∃ A : Fin (N+t) → Finset ℕ, (∀ i, A i ⊆ P) ∧ (∀ i, (A i).card = 4) ∧
      ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card := by
  have hp : Fintype.card ↥P = N := (Fintype.card_coe _).trans hP
  obtain ⟨Q,_,hq⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset ↥P).card by rw [card_univ,hp]; exact ht)
  obtain ⟨B,hb,hgood⟩ := Sharp.good_rows Q L (by omega) (by rw [hp,hq]; exact hsum)
  let e : Fin (N+t) ≃ ↥P ⊕ ↥Q := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_sum,hp,Fintype.card_coe,hq])
  let D (i : Fin (N+t)) := (B (e i)).image Subtype.val
  have hd (i : Fin (N+t)) : ∃ U, D i ⊆ U ∧ U ⊆ P ∧ U.card = 4 := by
    refine exists_subsuperset_card_eq ?_ (card_image_le.trans (hb _)) (hn.trans_eq hP.symm)
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  let A (i : Fin (N+t)) := (hd i).choose
  refine ⟨A, fun i => (hd i).choose_spec.2.1,fun i => (hd i).choose_spec.2.2,?_⟩
  intro S _ hs
  let S' := (univ : Finset ↥P).filter (fun x => x.val ∈ S)
  have hc : S'.card ≤ S.card :=
    card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn
  refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) ((hgood S' (hc.trans hs)).trans hc)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact (mem_filter.mp hi).2 ((hd i).choose_spec.1 (mem_image_of_mem Subtype.val hx))

/-- The numerical union bound yields four-element rows all the way up
to supports whose size is within `64*t` of the pool size. -/
theorem exists_sharp_rows {N t L : ℕ} {P : Finset ℕ}
    (hP : P.card = N) (ht : 1 ≤ t) (hN : 1024*t ≤ N) (hL : L+64*t ≤ N) :
    ∃ A : Fin (N+t) → Finset ℕ, (∀ i, A i ⊆ P) ∧ (∀ i, (A i).card = 4) ∧
      ∀ S ⊆ P, S.card ≤ L → #{i | A i ⊆ S} ≤ S.card :=
  exists_sharp_permutation hP (by omega) (by omega) (sharp_sum ht hN hL)

end
end KiwiLean.P16a
