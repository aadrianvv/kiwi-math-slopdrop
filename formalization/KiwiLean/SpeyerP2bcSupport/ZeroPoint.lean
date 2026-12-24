module

public import KiwiLean.SpeyerP2bcSupport.QuotientDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid
open scoped BigOperators Classical

/-- The fully tied quotient chamber cannot contribute to the penultimate
coefficient. The cancellation applies to the actual omitted-last numerator. -/
theorem penultimate_zero_at_origin {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    (∑ s, if refinesPoint s (0 : RealZeroSum (n+1)) then
      penultimateQWeight M s z / tiedDen s 0 z else 0) = 0 := by
  have H (s : FinOrder (n+2)) : refinesPoint s (0 : RealZeroSum (n+1)) := by
    intro i j _
    rfl
  have D (s : FinOrder (n+2)) : tiedDen s 0 z = orderD z s := by
    have T : tiedIndices (orderRow s) 0 = Finset.univ := by ext i; simp [tiedIndices]
    unfold tiedDen orderD
    exact (Finset.prod_subtype (tiedIndices (orderRow s) 0) (fun _ => Iff.rfl)
      (fun i => z (s i.succ) - z (s i.castSucc))).symm.trans (by rw [T])
  simpa only [H,ite_true,D] using penultimate_full_chamber_Q_zero M hG hC hr z hz

#print axioms penultimate_zero_at_origin
end KiwiLean.Speyer.Structure.Cells
