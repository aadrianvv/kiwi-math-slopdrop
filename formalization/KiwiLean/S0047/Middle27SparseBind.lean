import KiwiLean.S0047.Middle27CatalogueRead
import KiwiLean.S0047.Middle27SparseReads
import KiwiLean.S0047.Middle27SparseChargeTotal
import KiwiLean.S0047.Middle27SparseDistribution
import KiwiLean.S0047.SparseFibreSpecht
import KiwiLean.S0047.OneFibreOrdered

/-! Original side, coordinate, and class list of the true 336-value witness.
Class filters and cancelled fibres are identified before doing any arithmetic. -/
namespace KiwiLean.S0047.Middle27Sparse
open Finset OAI.Saxl Middle27Genuine TargetSquareFibers
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def kept : Finset (Multiset ℕ) := (reducedCycleTypes 27).filter fun u => active u

theorem selected_rows : selected=(quickPartitionRows 27 27).filter (active ∘ rowCutType) := by
  rw [actual_rows]
  exact selected_exact.symm

theorem kept_array : kept = (selected.map rowCutType).toFinset := by
  rw [selected_rows,←List.filter_map,List.toFinset_filter]
  exact congrArg (fun s : Finset (Multiset ℕ) => s.filter fun u => active u) (quickClassCatalogue_eq 27).symm

theorem selected_unique : (selected.map rowCutType).Nodup := by
  rw [selected_rows,←List.filter_map]
  exact (quickCut_nodup 27).filter _

theorem original_of_selected {r : List ℕ} (hr : r∈ selected) : r ∈ quickPartitionRows 27 27 := by
  rw [selected_rows] at hr
  exact (List.mem_filter.mp hr).1

theorem kept_sum {A : Type*} [AddCommMonoid A] (f : Multiset ℕ→A) :
    ∑ i ∈ kept, f i = (selected.map fun r => f (rowCutType r)).sum := by
  rw [kept_array,List.sum_toFinset _ selected_unique,List.map_map]
  rfl

theorem paid_row : ∀ i∈kept, y i=toy i := by
  intro i hi
  rw [kept_array,List.mem_toFinset,List.mem_map] at hi
  obtain ⟨r,hr,rfl⟩:=hi
  have H := of_decide_eq_true (List.all_eq_true.mp all_true_reads r hr)
  have Hv := original_of_selected hr
  exact (valued r Hv).trans (H.trans (toy_at Hv).symm)

theorem lower_test : ∀ i ∈ reducedCycleTypes 27, i≠0 →
    classSign i = -1 ∨ (i∈kept ∧ -25194≤toy i) ∨ centralizerFloor 27 i ≤ 25194 := by
  intro i hi _
  by_cases inside : i ∈ kept
  · have eq := inside
    rw [kept_array,List.mem_toFinset,List.mem_map] at eq
    obtain ⟨r,hr,rfl⟩:=eq
    have H := of_decide_eq_true (List.all_eq_true.mp lower_paid r hr)
    change Middle27True.eps (Middle27True.cutType r) = -1 ∨ -25194 ≤ Middle27Single.edgeRow r at H
    rcases H with neg|pos
    · exact Or.inl neg
    · exact Or.inr (Or.inl ⟨inside,(toy_at (original_of_selected hr)).symm ▸ pos⟩)
  · by_cases odd : classSign i = -1
    · exact Or.inl odd
    · have off : active i ≠ true := fun act => inside (Finset.mem_filter.mpr ⟨hi,act⟩)
      have small : cap i ≤ 25194 := by
        by_contra! h
        exact off (decide_eq_true (Or.inl ⟨h,odd⟩))
      exact Or.inr (Or.inr (show (cap i:ℤ) ≤ 25194 by exact_mod_cast small))

theorem true_paid_energy : TargetSquareFibers.norm kept (classSize 27) toy = 13730289044810384093126400 := by
  unfold TargetSquareFibers.norm
  rw [kept_sum]
  refine Eq.trans ?_ known_energy
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  rw [toy_at (original_of_selected hr)]
  rfl

private theorem castSum {α : Type*} (r : List α) (f : α→ℕ) :
    (r.map (fun x => (f x:ℤ))).sum = ((r.map f).sum : ℕ) := by
  induction r with
  | nil => rfl
  | cons _ s h => simp [h]

theorem true_unpaid : unpaid 27 kept = 2189511335484075233533856620498403337 := by
  have eq : reducedCycleTypes 27 \ kept = (reducedCycleTypes 27).filter (fun i => active i ≠ true) := by
    ext i
    by_cases h : active i = true <;> simp [kept,h]
  unfold unpaid
  rw [eq,Finset.sum_filter,ordered_class_sum]
  calc
    _ = ((quickPartitionRows 27 27).map fun r => (unseenTerm r:ℤ)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      by_cases h : want r = true
      · change (if ¬want r=true then _ else 0) = ((if want r then 0 else _:ℕ):ℤ)
        simp only [h,not_true_eq_false,ite_false,ite_true,Nat.cast_zero]
      · change (if ¬want r=true then _ else 0) = ((if want r then 0 else _:ℕ):ℤ)
        simp only [h]
        rfl
    _ = _ := by
      rw [castSum,actual_rows,unpaid_energy]
      norm_num

theorem true_fibre (q : Multiset ℕ) :
    (∑ i ∈ kept with squareClass i=q, (classSize 27 i:ℤ)*toy i) = signedCharge q := by
  rw [Finset.sum_filter,kept_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  rw [toy_at (original_of_selected hr)]
  rfl

theorem true_charge_le : sparseCharge kept (classSize 27) squareClass toy (centralizerFloor 27)
    ≤ 9792669058287848556542080211520 := by
  let f (q : Multiset ℕ) := (cap q:ℤ)*|signedCharge q|
  have inc : kept.image squareClass ⊆ tags.toFinset := by
    intro q hq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    rw [kept_array,List.mem_toFinset,List.mem_map] at hi
    obtain ⟨r,hr,rfl⟩:=hi
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp tags_cover r hr))
  calc
    _ = ∑ q ∈ kept.image squareClass, f q := by
      unfold sparseCharge
      exact Finset.sum_congr rfl fun q _ => by rw [true_fibre];rfl
    _ ≤ ∑ q ∈ tags.toFinset, f q := Finset.sum_le_sum_of_subset_of_nonneg inc fun q _ _ => by dsimp [f];positivity
    _ = (fibres.map priceTerm).sum := by
      rw [List.sum_toFinset _ tags_distinct]
      unfold tags
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      have E : signedCharge (v.1:Multiset ℕ)=v.2 := of_decide_eq_true (List.all_eq_true.mp all_charges v hv)
      change (cap (v.1:Multiset ℕ):ℤ)*|signedCharge (v.1:Multiset ℕ)|=(cap (v.1:Multiset ℕ):ℤ)*|v.2|
      rw [E]
    _ = _ := charge_total

#print axioms true_charge_le
end
end KiwiLean.S0047.Middle27Sparse
