import KiwiLean.R404.Dec23FixedGPSAreaCells
import KiwiLean.R404.Dec24GPSDeterministicFootprint

/-! Exact identification of the existing axial GPS observation window
with an eight-face half-open polygon, including all boundary conventions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R404.GPSDeterministicCell
open scoped ENNReal NNReal Topology

theorem fixedGpsTile_eq_axialFootprint {m : ℕ} (β : ℝ) {h : ℝ} (hp : 0<h) (j : CartesianDeck m) :
    fixedGpsTile β h j = axialFootprint (β/20) h (j 0:ℝ) (j 1:ℝ) := by
  ext z
  have pos : 0<2*h := by positivity
  have p0 : patchCoordinate z 0 = z.1+z.2/2 := rfl
  have p1 : patchCoordinate z 1 = Real.sqrt 3*z.2/2 := rfl
  have c0 : lin 1 0 z = z.1 := by simp [lin]
  have c1 : lin 0 1 z = z.2 := by simp [lin]
  have c2 : lin 1 (1/2) z = patchCoordinate z 0 := by rw [p0,lin];ring
  have c3 : lin 0 (Real.sqrt 3/2) z = patchCoordinate z 1 := by rw [p1,lin];ring
  change (‖z‖ ≤ β/20 ∧ ∀ i:Fin 2, (j i:ℝ) ≤ patchCoordinate z i/(2*h) ∧
        patchCoordinate z i/(2*h)<(j i:ℝ)+1) ↔ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  change _ ↔ ((((-(β/20)≤lin 1 0 z ∧ lin 1 0 z≤β/20) ∧
      (-(β/20)≤lin 0 1 z ∧ lin 0 1 z≤β/20)) ∧
      ((j 0:ℝ)*(2*h)≤lin 1 (1/2) z ∧ lin 1 (1/2) z<((j 0:ℝ)+1)*(2*h))) ∧
      ((j 1:ℝ)*(2*h)≤lin 0 (Real.sqrt 3/2) z ∧ lin 0 (Real.sqrt 3/2) z<((j 1:ℝ)+1)*(2*h)))
  rw [c0,c1,c2,c3]
  constructor
  · rintro ⟨dist,slots⟩
    exact ⟨⟨dist,⟨(le_div_iff₀ pos).mp (slots 0).1,(div_lt_iff₀ pos).mp (slots 0).2⟩⟩,
      ⟨(le_div_iff₀ pos).mp (slots 1).1,(div_lt_iff₀ pos).mp (slots 1).2⟩⟩
  · rintro ⟨⟨dist,p⟩,q⟩
    refine ⟨dist,?_⟩
    intro i
    fin_cases i
    · exact ⟨(le_div_iff₀ pos).mpr p.1,(div_lt_iff₀ pos).mpr p.2⟩
    · exact ⟨(le_div_iff₀ pos).mpr q.1,(div_lt_iff₀ pos).mpr q.2⟩

theorem fixedGpsTile_frontier_ordinary {m : ℕ} (β : ℝ) {h : ℝ} (hp : 0<h) (j : CartesianDeck m) :
    IsCompact (frontier (fixedGpsTile β h j)) ∧ (volume : Measure (ℝ×ℝ)) (frontier (fixedGpsTile β h j))=0 := by
  rw [fixedGpsTile_eq_axialFootprint β hp j]
  exact ⟨footprint_frontier_compact _ _ _ _,footprint_null _ _ _ _⟩

#print axioms fixedGpsTile_frontier_ordinary
end KiwiLean.R404.Triangular.RecordCross
end
