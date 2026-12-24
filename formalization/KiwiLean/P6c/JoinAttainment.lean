import KiwiLean.P6c.JoinAffine
import KiwiLean.P6c.JoinCounts
import KiwiLean.P6c.StructureMaximal

/-! Exact leaf-star attainment and complete-join maximality iff. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a KiwiLean.P6c.Structure
open scoped Classical
noncomputable section

/-- All leaves below all centers; T is the set of leaves below the pivot.
This supplies the sharp lower bound for every n > r+c. -/
theorem exact_candidate (V : Type) [Fintype V] [DecidableEq V] (r c : ℕ)
    (hn : r+c < Fintype.card V) :
    ∃ O : PartialOrder V, @comparisonCount V _ O = r*(Fintype.card V-r)+c ∧
      @extensions V _ _ O * (c+1) = r.factorial*(Fintype.card V-r).factorial := by
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq (show r ≤ (univ : Finset V).card by
    rw [card_univ]; omega)
  have hl : (Cᶜ).card = Fintype.card V-r := by rw [card_compl,hc]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Cᶜ).card by omega)
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (show c ≤ (Cᶜ.erase p).card by
    rw [card_erase_of_mem hp,hl]; omega)
  have tL {x : V} (hx : x ∈ T) : x ∈ Cᶜ := (mem_erase.mp (ht hx)).2
  have tP : p ∉ T := fun h ↦ (mem_erase.mp (ht h)).1 rfl
  let R (x y : V) := (x ∈ Cᶜ ∧ y ∈ C) ∨ (x ∈ T ∧ y = p)
  have left {x y : V} (h : R x y) : x ∈ Cᶜ := h.elim And.left (fun h ↦ tL h.1)
  have irr (x : V) : ¬R x x := by
    rintro (⟨hx,h⟩ | ⟨hx,rfl⟩)
    · exact mem_compl.mp hx h
    · exact tP hx
  have tr {x y z : V} (h : R x y) (k : R y z) : R x z := by
    rcases h with ⟨_,hy⟩|⟨hx,rfl⟩
    · exact False.elim (mem_compl.mp (left k) hy)
    rcases k with ⟨_,hz⟩|⟨hy,_⟩
    · exact Or.inl ⟨tL hx,hz⟩
    · exact False.elim (tP hy)
  let O : PartialOrder V :=
    { le := fun x y ↦ x=y ∨ R x y
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        intro x y z h k
        rcases h with rfl|h
        · exact k
        rcases k with rfl|k
        · exact Or.inr h
        exact Or.inr (tr h k)
      le_antisymm := by
        intro x y h k
        exact h.elim id (fun h ↦ k.elim Eq.symm (fun k ↦ False.elim (irr x (tr h k)))) }
  let : PartialOrder V := O
  have lt (x y : V) : x < y ↔ R x y := by
    change ((x=y ∨ R x y) ∧ ¬(y=x ∨ R y x)) ↔ _
    constructor
    · exact fun h ↦ h.1.resolve_left (fun e ↦ h.2 (Or.inl e.symm))
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl|k)
      · exact irr _ h
      · exact irr x (tr h k)
  have bottom (i : ↥C) (j : ↥(Cᶜ)) : j.val < i.val :=
    (lt _ _).mpr (Or.inl ⟨j.property,i.property⟩)
  have full : Full C := fun i j ↦ Or.inr (bottom i j)
  have al : Aligned C (fun _ ↦ True) :=
    fun i j ↦ ⟨fun h ↦ False.elim (lt_asymm h (bottom i j)),fun _ ↦ trivial⟩
  have cv : Covers C ∅ := fun i j _ ↦ full i j
  have noC (x y : ↥C) : ¬ x < y := fun h ↦
    mem_compl.mp (left ((lt _ _).mp h)) x.property
  have hC : comparisonCount ↥C = 0 := by
    rw [← edges_card C]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp h
    exact noC ⟨x,hx⟩ ⟨y,hy⟩ hxy
  have eL : edges Cᶜ = T ×ˢ ({p} : Finset V) := by
    ext ⟨x,y⟩
    rw [mem_edges,mem_product,mem_singleton,lt]
    constructor
    · rintro ⟨_,hy,h⟩
      exact h.resolve_left (fun k ↦ mem_compl.mp hy k.2)
    · rintro ⟨hx,rfl⟩
      exact ⟨tL hx,hp,Or.inr ⟨hx,rfl⟩⟩
  have hL : comparisonCount ↥(Cᶜ) = c := by
    rw [← edges_card (Cᶜ),eL,card_product,htc,card_singleton,mul_one]
  have sL : starComparisons ↥(Cᶜ) := by
    refine Or.inr ⟨⟨p,hp⟩,Or.inr ?_⟩
    intro x y h
    have H := (lt x.val y.val).mp h
    exact Subtype.ext (H.resolve_left (fun k ↦ mem_compl.mp y.property k.2)).2
  have sx : Fintype.card {u : ↥C × ↥(Cᶜ) // u.1.val < u.2.val ∨ u.2.val < u.1.val} =
      C.card*(Cᶜ).card := by
    rw [Fintype.card_subtype (fun u : ↥C × ↥(Cᶜ) ↦ u.1.val < u.2.val ∨ u.2.val < u.1.val),
      filter_true_of_mem (fun u _ ↦ full u.1 u.2),card_univ,Fintype.card_prod,
      Fintype.card_coe,Fintype.card_coe]
  refine ⟨O,?_,?_⟩
  · change comparisonCount V = _
    rw [comparison_decomposition C,hC,hL,sx,hc,hl,zero_add,add_comm]
  · have eq := attains (c := c) al cv (by rw [card_empty,Fintype.card_coe,hl]; omega) full
      (by rw [hC,hL,zero_add]) (by rw [hC,zero_mul]) (Or.inl noC) sL
    rwa [hc,hl] at eq

theorem complete_join (r c : ℕ) (hr : 0 < r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      n₀ ≤ Fintype.card V → comparisonCount V = r*(Fintype.card V-r)+c →
      (MaximalAtCount V ↔ ∃ C : Finset V, C.card = r ∧ Pattern C c) ∧
      (MaximalAtCount V ↔ extensions V*(c+1) = r.factorial*(Fintype.card V-r).factorial) := by
  obtain ⟨n₀,h₀⟩ := affine_join r c hr
  refine ⟨max n₀ (r+c+1),?_⟩
  intro V _ _ _ hn hm
  obtain ⟨hn₀,hlarge⟩ := max_le_iff.mp hn
  obtain ⟨ub,iffpat⟩ := h₀ V hn₀ hm
  have iffcount : MaximalAtCount V ↔
      extensions V*(c+1) = r.factorial*(Fintype.card V-r).factorial := by
    constructor
    · intro hmax
      obtain ⟨O,hc,he⟩ := exact_candidate V r c hlarge
      have hh := @hmax V _ _ O rfl (hc.trans hm.symm)
      exact le_antisymm ub (he.symm.le.trans (Nat.mul_le_mul_right _ hh))
    · intro eq W _ _ _ hw hc
      have bw := (h₀ W (by rw [hw]; exact hn₀)
        (by rw [hc,hw,hm])).1
      rw [hw,← eq] at bw
      exact le_of_mul_le_mul_right bw (Nat.succ_pos c)
  exact ⟨iffcount.trans iffpat,iffcount⟩

#print axioms exact_candidate
#print axioms complete_join

end
end KiwiLean.P6c.Join
