module

public import KiwiLean.SpeyerP2bcSupport.P2bTightTerminalSum
public import KiwiLean.SpeyerP2bcSupport.P2bPackedWeights

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

noncomputable def tightReceiverWeight (M : Matroid E) (B H R : Set E) : ℝ :=
  (rankDeficit M H : ℝ)*tightOccupation M B H ∅ +
    ∑ a ∈ (Set.toFinite (R∩H)).toFinset,tightOccupation M B H {a}

theorem tightReceiverWeight_nonneg_of_basis_pair (M : Matroid E) {I J B H : Set E}
    (hi : M.IsBase I) (hj : M.IsBase J) (hd : Disjoint I J) (hH : H⊆M.E) :
    0≤tightReceiverWeight M B H (M.E\(I∪J)) := by
  classical
  let R := M.E\(I∪J)
  let A := (Set.toFinite (R∩H)).toFinset
  change 0 ≤ (rankDeficit M H : ℝ)*tightOccupation M B H ∅ +
    ∑ a∈A,tightOccupation M B H {a}
  by_cases he : ∀ X, TightFullLoss M B H X → H⊆X
  · have H0 : tightOccupation M B H ∅=1 := by
      exact ite_eq_left (fun X h _=>he X h)
    have H1 (a : E) : tightOccupation M B H {a}=1 := by
      exact ite_eq_left (fun X h _=>he X h)
    rw [H0,mul_one,Finset.sum_congr rfl (fun a _=>H1 a),Finset.sum_const,nsmul_eq_mul,mul_one]
    have K := packedCutWeight_deficit_and_residual M hd H hH
    change packedCutWeight M I J H = rankDeficit M H+zCard (R∩H) at K
    have nonnegative := packedCutWeight_nonnegative M hi hj H
    rw [K] at nonnegative
    have Hc : (0:ℝ)≤(rankDeficit M H:ℝ)+(zCard (R∩H):ℝ) := by exact_mod_cast nonnegative
    have E : zCard (R∩H) = A.card := by
      rw [zCard_ncard]
      exact_mod_cast (Set.ncard_eq_toFinset_card (R∩H) (Set.toFinite _))
    simpa only [E,Int.cast_natCast] using Hc
  · have H0 : tightOccupation M B H ∅=0 := by
      apply ite_eq_right
      exact fun q=>he (fun X h=>q X h (empty_subset _))
    rw [H0,mul_zero,zero_add]
    apply Finset.sum_nonneg
    intro a _
    unfold tightOccupation
    split <;> norm_num

#print axioms tightReceiverWeight_nonneg_of_basis_pair
end KiwiLean.Speyer.Structure.Cells
