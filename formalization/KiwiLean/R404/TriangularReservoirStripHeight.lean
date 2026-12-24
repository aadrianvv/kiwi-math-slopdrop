import KiwiLean.R404.TriangularAnnularCandidate
import KiwiLean.R404.ReservoirLaplaceTrials

/-! A vertical integer column below the first positive-height boundary
vertex belongs to the strict inside. This supplies literal fresh small
boxes for the per-column characteristic estimates of §7(iii). -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace LatticeCycle

theorem vertical_inside_below_first (C : LatticeCycle) (center : Site)
    (col : ℤ) {top : ℤ} (h0 : (col,0) ∈ C.inside center)
    (hNo : ∀ y : ℤ, 0 < y → y < top → (col,y) ∉ C.vertices) :
    ∀ y : ℤ, 0 ≤ y → y < top → (col,y) ∈ C.inside center := by
  have H (j : ℕ) : (j:ℤ) < top → (col,(j:ℤ)) ∈ C.inside center := by
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro h
      have h' : (j:ℤ) < top := by omega
      by_contra hn
      have hd : adjacent (col,(j:ℤ)) (col,(j.succ:ℤ)) := by
        simp [adjacent]
      exact hNo _ (by positivity) h (C.adjacent_leave_inside (ih h') hd hn)
  intro y hy ht
  simpa only [Int.toNat_of_nonneg hy] using H y.toNat (by simpa only [Int.toNat_of_nonneg hy] using ht)

theorem inside_box_under_column_minimum (C : LatticeCycle) (center : Site)
    {t : ℕ} (col top : ℤ) (hTop : 4*(t:ℤ) ≤ top) (ht : 0 < t)
    (hAxis : ∀ x : ℤ, |x-col| ≤ 2*(t:ℤ) → (x,0) ∈ C.inside center)
    (hMin : ∀ x y : ℤ, |x-col| ≤ 2*(t:ℤ) → 0 < y → y < top → (x,y) ∉ C.vertices) :
    boxAround (col,top-3*(t:ℤ)) t ⊆ C.inside center := by
  rw [boxAround_eq_prod]
  rintro ⟨x,y⟩ ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  have hx : |x-col| ≤ 2*(t:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  exact C.vertical_inside_below_first center x (hAxis x hx) (fun u hu hu' => hMin x u hx hu hu')
    y (by omega) (by omega)

#print axioms vertical_inside_below_first
#print axioms inside_box_under_column_minimum

end LatticeCycle
end KiwiLean.R404.Triangular
