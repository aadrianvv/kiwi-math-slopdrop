import KiwiLean.R404.RingRoughBarEquivalent
import KiwiLean.R404.RingRoughBarLinked

/-! Common shifts of each domain and both its marks
remove coincidences of walls without changing the probe lengths
relative to one another. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query
variable {ι : Type} [Fintype ι] {F : ι → Query} {R h : ℕ}

theorem approximate (F : ι → Query)
    (test : ∀ δ : ℝ, 0 < δ → ∃ (K : ℕ) (G : ι → Query), 0 < K ∧
      (∃ v, Tendsto (fun n => mass (panel G n)) atTop (𝓝 v)) ∧
      ∀ᶠ n in atTop, ∀ i, mass (errors ((F i).vote (K*n)) ((G i).vote n)) ≤ δ) : Approx F := by
  intro ε ep
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨K,G,kp,⟨v,t⟩,ok⟩ := test δ dp
  exact ⟨K,_,v,kp,t,ok.mono fun _ e => (sum_cost F G _ _ e).trans sm⟩

theorem LinkedAverages.free (pay : LinkedAverages R)
    (a : ∀ i, Aligned R h (F i)) (d : Free F) :
    ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) := by
  have ok := pay.one a d
  apply (panel_steady F ok).slow.sparse
  apply approximate
  intro δ dp
  let j := fun i => (Fintype.equivFin ι i).val
  have inj : Function.Injective j :=
    fun _ _ e => (Fintype.equivFin ι).injective (Fin.ext e)
  have slide := eventually_all.mpr fun i => (F i).slide (ok i) (j i) dp
  obtain ⟨K,step,big⟩ := (slide.and (eventually_gt_atTop (2*Fintype.card ι))).exists
  have kp : 0 < K := by omega
  have sm (i) : 2*j i < K := by have l : j i < Fintype.card ι := (Fintype.equivFin ι i).isLt; omega
  refine ⟨K,fun i => (F i).relocate kp (j i),kp,?_,eventually_all.mpr fun i => step i kp⟩
  exact pay.split (fun i => (a i).relocate kp (by have := sm i;omega)) (Query.separate d kp sm inj)

#print axioms LinkedAverages.free

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
