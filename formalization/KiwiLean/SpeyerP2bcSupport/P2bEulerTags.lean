module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerTropicalFubini

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

theorem euler_tag_scores {n : ℕ} {I U : Type*} [Fintype I] [DecidableEq U] (P : I→EulerChart n)
    (hne : ∀ i,(P i).carrier.Nonempty) (tag : I→Finset U) (F : Finset U)
    (S : Set (XSpace n)) (hk : IsCompact S) (ht : TropicalClosed S)
    (h : ∀ x, ∑ i,(if F⊆tag i then (1:ℚ) else 0)*indicator (P i).carrier x = indicator S x) :
    ∑ i,(if F⊆tag i then (1:ℚ) else 0)*(-1:ℚ)^(P i).dim = if S.Nonempty then 1 else 0 := by
  by_cases hn : S.Nonempty
  · rw [ite_eq_left hn]
    exact tropical_compact_euler_one n P hne _ hk ht hn h
  · rw [ite_eq_right hn]
    apply open_chart_euler_relation n P hne
    intro x
    rw [h,indicator,ite_eq_right]
    exact fun hx=>hn ⟨x,hx⟩

theorem sum_powerset_subset_sign {U : Type*} (A B : Finset U) :
    (∑ S∈A.powerset, (if S⊆B then (1:ℚ) else 0)*(-1:ℚ)^S.card)
      = if Disjoint A B then 1 else 0 := by
  have K : (A.powerset.filter (fun S=>S⊆B))=(A∩B).powerset := by
    ext S
    simp [Finset.subset_inter_iff]
  have E : (∑ S∈A.powerset,(if S⊆B then (1:ℚ) else 0)*(-1:ℚ)^S.card) = ∑ S ∈ A.powerset.filter (fun S=>S⊆B),(-1:ℚ)^S.card := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : S⊆B <;> simp [h]
  rw [E,K]
  have H := (Finset.prod_one_add (f:=fun _ : U=>(-1:ℚ)) (A∩B))
  simp only [Finset.prod_const,add_neg_cancel] at H
  rw [←H]
  by_cases h : Disjoint A B
  · rw [Finset.disjoint_iff_inter_eq_empty.mp h]
    simp [h]
  · have K₀ := Finset.nonempty_iff_ne_empty.mpr (fun k=>h (Finset.disjoint_iff_inter_eq_empty.mpr k))
    simp [h,zero_pow K₀.card_pos.ne']

theorem euler_tag_avoidance {I U : Type*} [Fintype I]
    (tag : I→Finset U) (c : I→ℚ) (A : Finset U) :
    (∑ i, (if Disjoint A (tag i) then (1:ℚ) else 0)*c i)
      = ∑ F∈A.powerset,(-1:ℚ)^F.card * (∑ i,(if F⊆tag i then (1:ℚ) else 0)*c i) := by
  calc
    _ = ∑ i, (∑ F∈A.powerset,(if F⊆tag i then (1:ℚ) else 0)*(-1:ℚ)^F.card)*c i := by
      simp only [sum_powerset_subset_sign]
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      ring

#print axioms euler_tag_scores
#print axioms euler_tag_avoidance
end KiwiLean.Speyer.Structure.Cells
