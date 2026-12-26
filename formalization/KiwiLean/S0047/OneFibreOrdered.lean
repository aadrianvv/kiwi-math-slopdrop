import KiwiLean.S0047.OneFibreSpecht
import KiwiLean.S0047.FiniteClassListEnergy

/-! Bring a single exact test on the ordered original class list all the way to
both true signed multiplicities. Only the identity source dimension is read. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset OAI.Saxl
noncomputable section

def classTriple (n : ℕ) (L : ℤ) (y : Multiset ℕ→ℤ) (u : Multiset ℕ) : ℤ × ℤ × ℤ :=
  (if classSign u ≠ -1 ∧ y u < L then 1 else 0,
   if squareClass u=0 then (classSize n u:ℤ)*y u else 0,
   if squareClass u=0 then 0 else (classSize n u:ℤ) * |y u| * centralizerFloor n (squareClass u))

private theorem threeSums {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι→ℤ×ℤ×ℤ) :
  (∑ i ∈ s, f i) = (∑ i ∈ s, (f i).1,∑ i ∈ s, (f i).2.1,∑ i ∈ s, (f i).2.2) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j u hu ih => simp only [Finset.sum_insert hu,ih];rfl

theorem ordered_class_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Multiset ℕ→A) :
    ∑ i ∈ reducedCycleTypes n, f i = ((quickPartitionRows n n).map (fun r => f (rowCutType r))).sum := by
  rw [←quickClassCatalogue_eq n]
  unfold quickClassCatalogue
  rw [List.sum_toFinset _ (quickCut_nodup n),List.map_map]
  rfl

theorem honest_ordered_fibre {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (sc : α.transpose = α) (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (L F R : ℤ)
    (checked : ((quickPartitionRows n n).map (fun r => classTriple n L y (rowCutType r))).sum = (0,F,R))
    (gap : |x 0| * |F| + R < (x 0)^2*(y 0 - L) + L*(n.factorial:ℤ)) :
    ∀ p : Bool, 0 < signedMultiplicity a t p := by
  have H := (ordered_class_sum n (classTriple n L y)).trans checked
  rw [threeSums] at H
  have H0 := congrArg Prod.fst H
  have HF := congrArg (fun v : ℤ×ℤ×ℤ => v.2.1) H
  have HR := congrArg (fun v : ℤ×ℤ×ℤ => v.2.2) H
  change (∑ i ∈ reducedCycleTypes n, if classSign i ≠ -1 ∧ y i<L then (1:ℤ) else 0) = 0 at H0
  change (∑ i ∈ reducedCycleTypes n, if squareClass i=0 then (classSize n i:ℤ)*y i else 0) = F at HF
  change (∑ i ∈ reducedCycleTypes n, if squareClass i=0 then 0 else (classSize n i:ℤ) * |y i| * centralizerFloor n (squareClass i)) = R at HR
  apply actual_one_fibre a t sc x y hx hy L
  · intro j hj _
    by_contra! h
    have b : ∀ i ∈ reducedCycleTypes n, (0:ℤ) ≤ if classSign i ≠ -1 ∧ y i<L then 1 else 0 := by
      intro i _;split <;> decide
    have z := Finset.single_le_sum (f:=fun i => if classSign i ≠ -1 ∧ y i<L then (1:ℤ) else 0) b hj
    rw [H0,ite_eq_left h] at z
    omega
  · have F' : invCharge n y = F := by simpa only [invCharge,Finset.sum_filter] using HF
    have E : reducedCycleTypes n \ (reducedCycleTypes n).filter (fun i => squareClass i=0) =
        (reducedCycleTypes n).filter (fun i => squareClass i≠0) := by
      ext i
      by_cases h : squareClass i=0 <;> simp [h]
    have R' : otherCharge n y = R := by
      unfold otherCharge
      rw [E,Finset.sum_filter]
      simpa only [ite_not] using HR
    simpa only [F',R'] using gap

#print axioms honest_ordered_fibre
end
end KiwiLean.S0047.TargetSquareFibers
