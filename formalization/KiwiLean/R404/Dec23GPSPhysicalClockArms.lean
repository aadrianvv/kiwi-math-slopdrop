import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
import KiwiLean.R404.Dec23GPSPhysicalPivotExtraction

noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSQuad Metric

theorem true_guarded_alternating {R r : ℝ} (rp : 0<R) (pos : 0<r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {t : ℕ} (pt : 2≤t) (fine : (4/3 + 2*((t+1:ℕ):ℝ))/R < r/2)
    (a b : Config) (crossA : crossed (region R a) Q) (noB : ¬almostCrossed (region R b) r Q) :
    ∃ i∈around rp Q, a i≠b i ∧ ∃ w : Config, (∀j,w j=a j ∨ w j=b j) ∧ physicalArms i t w := by
  have small : (4/3:ℝ)/R<r := by
    refine lt_trans (lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ rp.le) fine) (half_lt_self pos)
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨i,ii,uncollared,ne,w,hw,p⟩ := protected_event_flip rp pos Q sep (tubeEvent R r Q)
    (discrete_of_crossed rp small Q) (tube_of_discrete rp Q) a b crossA noB
  obtain ⟨lo,hi⟩ := protected_box rp ii uncollared fine
  obtain ⟨yes,no⟩ := oriented_pivot p
  exact ⟨i,ii,ne,w,hw,physical_pivot pt lo hi yes no⟩

#print axioms true_guarded_alternating
end KiwiLean.R404.Triangular.GPSPlane
