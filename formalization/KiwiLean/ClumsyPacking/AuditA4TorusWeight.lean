import KiwiLean.ClumsyPacking.AuditA4Normalize
import KiwiLean.ClumsyPacking.AuditA4RunCharge

namespace KiwiLean.AuditA4
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {k N : ℕ} [NeZero N]
variable (C : ι → Shape k) (F : Finset (ι×Torus N))

def placementWeight (F : Finset (ι×Torus N)) (i : ι) : ℝ := by
  classical
  exact
  (F.filter (fun a : ι×Torus N => a.1=i)).card/(Fintype.card (Torus N):ℝ)

def torusSurplus (c : ι) : ℝ :=
  (∑ x : Torus N, ((blockers (fun i => reducedCells N (C i)) F c x).card-1):ℕ)/
    (Fintype.card (Torus N):ℝ)

def shapeDeficit (i c : ι) : ℕ :=
  (C i).cells.card*(C c).cells.card-hCount (C i)*hCount (C c)-vCount (C i)*vCount (C c)-
    (diff (reducedCells N (C i)) (reducedCells N (C c))).card

theorem weighted_type_sum (f : ι → ℕ) :
    weighted (placementWeight F) (fun i => f i)=
      (∑ a∈F,f a.1 : ℕ)/(Fintype.card (Torus N):ℝ) := by
  classical
  have E : (∑ a∈F,f a.1)=∑ i : ι,(F.filter (fun a : ι×Torus N => a.1=i)).card*f i := by
    rw [←Finset.sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=Finset.univ) (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ _ ∈ F.filter (fun a : ι×Torus N => a.1=i),f i := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp
  unfold weighted placementWeight
  rw [E,Nat.cast_sum,Finset.sum_div]
  simp only [Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem torus_incidence (c : ι) (hMax : maximalAt (fun i => reducedCells N (C i)) F c) :
    1+torusSurplus C F c=weighted (placementWeight F)
      (fun i => (diff (reducedCells N (C i)) (reducedCells N (C c))).card) := by
  rw [weighted_type_sum]
  have H := surplus_double_count (fun i => reducedCells N (C i)) F c hMax
  have HD : (Fintype.card (Torus N):ℝ)≠0 := by positivity
  unfold torusSurplus
  rw [←H,Nat.cast_add,add_div,div_self HD]

theorem torus_deficit_budget (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (c : ι) (hMax : maximalAt (fun i => reducedCells N (C i)) F c) :
    1+torusSurplus C F c+weighted (placementWeight F) (fun i => shapeDeficit (N:=N) C i c) =
      weighted (placementWeight F) (fun i => (C i).cells.card) * (C c).cells.card -
      weighted (placementWeight F) (fun i => hCount (C i)) * hCount (C c) -
      weighted (placementWeight F) (fun i => vCount (C i)) * vCount (C c) := by
  rw [torus_incidence C F c hMax,←weighted_add]
  have E (i : ι) :
      ((diff (reducedCells N (C i)) (reducedCells N (C c))).card:ℝ)+shapeDeficit (N:=N) C i c =
      ((C i).cells.card:ℝ)*(C c).cells.card - (hCount (C i):ℝ)*hCount (C c) -
        (vCount (C i):ℝ)*vCount (C c) := by
    have H := shape_forest_difference (C i) (C c) hN hBox
    unfold shapeDeficit
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  simp_rw [E,weighted_sub]
  rw [show (fun i => ((C i).cells.card:ℝ) * (C c).cells.card) =
      fun i => ((C c).cells.card:ℝ) * (C i).cells.card by ext i; ring,
    show (fun i => (hCount (C i):ℝ) * hCount (C c)) =
      fun i => (hCount (C c):ℝ) * hCount (C i) by ext i; ring,
    show (fun i => (vCount (C i):ℝ) * vCount (C c)) =
      fun i => (vCount (C c):ℝ) * vCount (C i) by ext i; ring]
  simp only [weighted_const_mul]
  ring

#print axioms torus_deficit_budget
end
end KiwiLean.AuditA4
