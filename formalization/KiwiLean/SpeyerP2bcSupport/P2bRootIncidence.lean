module

public import KiwiLean.SpeyerP2bcSupport.P2bForestLattice

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

structure RootArrow (V : Type*) where
  head : V
  tail : V
  distinct : head ≠ tail

def RootArrow.coords (e : RootArrow V) (v : V) : ℤ :=
  if v=e.head then 1 else if v=e.tail then -1 else 0

def RootArrow.support (e : RootArrow V) : Finset V := {e.head,e.tail}

theorem RootArrow.on_support (e : RootArrow V) (v : V) :
    v ∈ e.support ↔ e.coords v ≠ 0 := by
  by_cases h : v=e.head <;> by_cases k : v=e.tail <;>
    simp [RootArrow.support,RootArrow.coords,h,k,Ne.symm e.distinct]

theorem RootArrow.val_is_sign_of_mem (e : RootArrow V) {v : V} (hv : v ∈ e.support) :
    e.coords v = 1 ∨ e.coords v = -1 := by
  have H := (e.on_support v).mp hv
  unfold RootArrow.coords at *
  split <;> simp_all

theorem RootArrow.support_card (e : RootArrow V) : e.support.card = 2 := by
  simp [RootArrow.support,e.distinct]

omit [DecidableEq I] in
/-- Restricting the roots in S to their incident vertices minus any one
preserves linear independence: all roots sum to zero. -/
theorem incident_card_gt_edge_card (a : I → RootArrow V)
    (li : LinearIndependent ℚ (fun i v => ((a i).coords v : ℚ)))
    (S : Finset I) (hn : S.Nonempty) :
    S.card < (S.biUnion fun i => (a i).support).card := by
  let U := S.biUnion fun i => (a i).support
  obtain ⟨i,hi⟩ := hn
  let v₀ := (a i).head
  have hv : v₀ ∈ U := Finset.mem_biUnion.mpr ⟨i,hi,by simp [v₀,RootArrow.support]⟩
  let W := U.erase v₀
  let f (i : S) (v : W) : ℚ := (a i).coords v
  have li' : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let x (v : V) : ℚ := ∑ j : S, c j * ((a j).coords v : ℚ)
    have hW (v : V) (h : v∈W) : x v=0 := by
      have K := congrFun hc (⟨v,h⟩ : W)
      simpa only [f,x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using K
    have hz (v : V) (h : v∉U) : x v=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hvj : v ∉ (a j).support := fun m=>h (Finset.mem_biUnion.mpr ⟨j,j.property,m⟩)
      have V₀ : (a j).coords v = 0 := by
        by_contra hn
        exact hvj (((a j).on_support v).mpr hn)
      rw [V₀,Int.cast_zero,mul_zero]
    have hsum : ∑ v ∈ U, x v = 0 := by
      unfold x
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.mul_sum]
      have inc : (a j).support ⊆ U :=
        fun v hv => Finset.mem_biUnion.mpr ⟨j,j.property,hv⟩
      have H : (∑ v ∈ (a j).support, ((a j).coords v : ℚ)) =
          ∑ v ∈ U, ((a j).coords v : ℚ) := by
        apply Finset.sum_subset inc
        intro v _ hv
        have K : (a j).coords v = 0 := by
          by_contra hn
          exact hv (((a j).on_support v).mpr hn)
        rw [K,Int.cast_zero]
      rw [← H]
      simp [RootArrow.support,RootArrow.coords, (a j).distinct,Ne.symm (a j).distinct]
    have hxv : x v₀=0 := by
      rw [← Finset.sum_erase_add _ _ hv] at hsum
      have H : ∑ v ∈ W, x v=0 := Finset.sum_eq_zero hW
      change (∑ v ∈ W,x v)+x v₀=0 at hsum
      rwa [H,zero_add] at hsum
    have hzero : (∑ j : S, c j • (fun v => ((a j).coords v : ℚ))) = 0 := by
      funext v
      change (∑ j : S, c j • (fun v => ((a j).coords v : ℚ))) v = 0
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change x v=0
      by_cases h : v∈U
      · by_cases eq : v=v₀
        · rwa [eq]
        · exact hW _ (Finset.mem_erase.mpr ⟨eq,h⟩)
      · exact hz _ h
    exact Fintype.linearIndependent_iff.mp
      (li.comp (fun i : S => i.val) Subtype.val_injective) c hzero
  have H := li'.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Fintype.card_coe] at H
  have hw : W.card = U.card-1 := Finset.card_erase_of_mem hv
  have hp := Finset.card_pos.mpr (show U.Nonempty from ⟨_,hv⟩)
  change S.card < U.card
  omega

theorem rootFamily_leaf_pivot (a : I → RootArrow V)
    (li : LinearIndependent ℚ (fun i v => ((a i).coords v : ℚ))) :
    LeafPivot (fun i => (a i).coords) := by
  intro S hn
  classical
  by_contra no
  let U := S.biUnion fun i => (a i).support
  let IAt (v : V) := S.filter fun i => v ∈ (a i).support
  have deg (v : V) (hv : v ∈ U) : 2 ≤ (IAt v).card := by
    obtain ⟨i,hi,hv'⟩ := Finset.mem_biUnion.mp hv
    have hi' : i ∈ IAt v := Finset.mem_filter.mpr ⟨hi,hv'⟩
    by_contra h
    apply no
    refine ⟨i,hi,v,(a i).val_is_sign_of_mem hv',?_⟩
    intro j hj
    by_contra hnot
    have hj' : j ∈ IAt v :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj,((a j).on_support v).mpr hnot⟩
    have inc : {i,j} ⊆ IAt v := Finset.insert_subset_iff.mpr ⟨hi',Finset.singleton_subset_iff.mpr hj'⟩
    have H := Finset.card_le_card inc
    have hne := (Finset.ne_of_mem_erase hj).symm
    rw [Finset.card_pair hne] at H
    exact h H
  have sumdeg : (∑ v ∈ U,(IAt v).card) = 2*S.card := by
    unfold IAt
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have H (i : I) (hi : i ∈ S) :
        (∑ v ∈ U, if v ∈ (a i).support then (1:ℕ) else 0) = 2 := by
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (fun _ hv => Finset.mem_biUnion.mpr ⟨i,hi,hv⟩),
        RootArrow.support_card]
      rfl
    rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have K : 2*U.card ≤ ∑ v ∈ U,(IAt v).card := by
    simpa [mul_comm] using Finset.sum_le_sum (s:=U) (f:=fun _ => 2) (fun v hv=>deg v hv)
  have impossible := incident_card_gt_edge_card a li S hn
  change S.card < U.card at impossible
  omega

#print axioms incident_card_gt_edge_card
#print axioms rootFamily_leaf_pivot
end KiwiLean.Speyer.Structure.Cells
