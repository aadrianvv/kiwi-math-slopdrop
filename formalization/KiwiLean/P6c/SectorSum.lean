import KiwiLean.P6c.NestedMax
import KiwiLean.P6c.SparseSwap
import KiwiLean.P6c.TwoLayerCount
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators

/-! Sum the exact finite sector products by partitioning all compatible
orders according to the order in which the centers appear. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

abbrev CenterPermutation (A : Type) [Fintype A] := Fin (Fintype.card A) ≃ A

def incidentRanks (N : A → Finset B) :=
  {e : RankOrder (A ⊕ B) // ∀ a z, z ∈ N a → e (.inr z) ≤ e (.inl a)}

omit [DecidableEq A] in
private theorem mem_ofFn_center (σ : CenterPermutation A) (a : A) : a ∈ List.ofFn σ := by
  rw [List.mem_ofFn]
  exact ⟨σ.symm a,σ.apply_symm_apply a⟩

private def centerOrder (e : RankOrder (A ⊕ B)) : CenterPermutation A :=
  letI : LinearOrder A := LinearOrder.lift' (fun a ↦ e (.inl a))
    (e.injective.comp Sum.inl_injective)
  (Fintype.orderIsoFinOfCardEq A rfl).toEquiv

omit [DecidableEq A] [DecidableEq B] in
private theorem centerOrder_pairwise (e : RankOrder (A ⊕ B)) :
    (List.ofFn (centerOrder e)).Pairwise (fun a b ↦ e (.inl a) < e (.inl b)) := by
  apply List.pairwise_ofFn.mpr
  let _ : LinearOrder A := LinearOrder.lift' (fun a ↦ e (.inl a))
    (e.injective.comp Sum.inl_injective)
  let H : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  intro i j hij
  exact H.strictMono hij

omit [DecidableEq A] [DecidableEq B] in
private theorem centerOrder_unique (e : RankOrder (A ⊕ B)) (σ : CenterPermutation A)
    (hσ : (List.ofFn σ).Pairwise (fun a b ↦ e (.inl a) < e (.inl b))) :
    centerOrder e = σ := by
  let _ : LinearOrder A := LinearOrder.lift' (fun a ↦ e (.inl a))
    (e.injective.comp Sum.inl_injective)
  have H := List.Pairwise.eq_of_mem_iff (r := (· < ·)) (centerOrder_pairwise e) hσ
    (fun a ↦ iff_of_true (mem_ofFn_center _ a) (mem_ofFn_center _ a))
  ext i
  exact congrFun (List.ofFn_injective H) i

omit [DecidableEq A] [DecidableEq B] in
private theorem sectorHEq (N : A → Finset B) {σ τ : CenterPermutation A}
    (h : σ = τ) {e : centerSector N (List.ofFn σ)} {g : centerSector N (List.ofFn τ)}
    (he : e.val = g.val) : HEq e g := by
  subst τ
  exact heq_of_eq (Subtype.ext he)

/-- All rankings satisfying the incident constraints partition into the
center-order sectors. -/
def incidentRanks_partition (N : A → Finset B) :
    incidentRanks N ≃ (Σ σ : CenterPermutation A, centerSector N (List.ofFn σ)) where
  toFun e := ⟨centerOrder e.val,⟨e.val,centerOrder_pairwise e.val,fun a _ z hz ↦ e.property a z hz⟩⟩
  invFun x := ⟨x.2.val,fun a z hz ↦ x.2.property.2 a (mem_ofFn_center x.1 a) z hz⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨σ,e⟩
    have H := centerOrder_unique e.val σ e.property.1
    apply Sigma.ext H
    exact sectorHEq N H rfl

/-- The extension fraction is exactly the sum of the reciprocal prefix
products. This is the ordered-sector formula with no limiting argument. -/
theorem nested_incidentRanks_fraction (N : A → Finset B)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) :
    (Nat.card (incidentRanks N):ℚ)/(Fintype.card (A ⊕ B)).factorial =
      ∑ σ : CenterPermutation A, ((prefixDegreeSizes N [] (List.ofFn σ)).prod:ℚ)⁻¹ := by
  classical
  let C (σ : CenterPermutation A) := centerSector N (List.ofFn σ)
  let _ (σ : CenterPermutation A) : Fintype (C σ) := by
    unfold C centerSector
    exact Fintype.ofFinite _
  have H := Nat.card_congr (incidentRanks_partition N)
  have HH : Nat.card (incidentRanks N) = ∑ σ : CenterPermutation A, Fintype.card (C σ) := by
    rw [H]
    rw [Nat.card_eq_fintype_card (α := Σ σ, C σ), Fintype.card_sigma]
  have hnF : ((Fintype.card (A ⊕ B)).factorial : ℚ) ≠ 0 := by positivity
  rw [HH,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  have h := nested_centerSector_count N (List.ofFn σ) (List.nodup_ofFn_ofInjective σ.injective) hn
  change _ * Nat.card (C σ) = _ at h
  rw [Nat.card_eq_fintype_card] at h
  let D := (prefixDegreeSizes N [] (List.ofFn σ)).prod
  have hD : D ≠ 0 := fun h0 ↦ (Nat.factorial_ne_zero _) (by simpa [D,h0] using h.symm)
  rw [← one_div]
  apply (div_eq_div_iff hnF (by exact_mod_cast hD)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast h

#print axioms nested_incidentRanks_fraction

/-- The incident rank count is the actual P6a extension count of the
two-layer poset, with leaves below centers. -/
theorem incidentRanks_eq_layerExtensionCount (N : A → Finset B) :
    Nat.card (incidentRanks N) = layerExtensionCount N := by
  classical
  let _ : PartialOrder (B ⊕ A) := layerOrder N
  let dom : (A ⊕ B) ≃ (B ⊕ A) := Equiv.sumComm A B
  let fin : Fin (Fintype.card (A ⊕ B)) ≃ Fin (Fintype.card (B ⊕ A)) :=
    finCongr (Fintype.card_congr dom)
  let eq : RankOrder (A ⊕ B) ≃ RankOrder (B ⊕ A) := Equiv.equivCongr dom fin
  have H (e : RankOrder (A ⊕ B)) :
      (∀ a z, z ∈ N a → e (.inr z) ≤ e (.inl a)) ↔ StrictMono (eq e) := by
    constructor
    · intro he x y hxy
      have hle : x ≤ y := hxy.le
      cases x with
      | inl z =>
        cases y with
        | inl z' =>
          change z=z' at hle
          subst z'
          exact False.elim (lt_irrefl _ hxy)
        | inr a =>
          change z ∈ N a at hle
          change (e (.inr z)).val < (e (.inl a)).val
          exact lt_of_le_of_ne (he a z hle) (fun hh ↦ Sum.inr_ne_inl (e.injective (Fin.ext hh)))
      | inr a =>
        cases y with
        | inl z => exact False.elim (show False from hle)
        | inr a' =>
          change a=a' at hle
          subst a'
          exact False.elim (lt_irrefl _ hxy)
    · intro he a z hz
      have hl : (Sum.inl z : B ⊕ A) < Sum.inr a := by
        apply lt_of_le_of_ne
        · exact hz
        · exact Sum.inl_ne_inr
      exact (show (e (.inr z)).val < (e (.inl a)).val from he hl).le
  let E : incidentRanks N ≃ {e : RankOrder (B ⊕ A) // StrictMono e} := eq.subtypeEquiv H
  rw [Nat.card_congr E]
  exact rankExtension_card

/-- The manuscript's ordered-sector product formula for the actual
linear-extension probability of the two-layer poset. -/
theorem nested_layerExtension_fraction (N : A → Finset B)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a) :
    (layerExtensionCount N:ℚ)/(Fintype.card (A ⊕ B)).factorial =
      ∑ σ : CenterPermutation A, ((prefixDegreeSizes N [] (List.ofFn σ)).prod:ℚ)⁻¹ := by
  rw [← incidentRanks_eq_layerExtensionCount]
  exact nested_incidentRanks_fraction N hn

#print axioms nested_layerExtension_fraction
end
end KiwiLean.P6c
