import KiwiLean.R398.GraphArmDistance

/-!
# A twelve-direction description of graph balls

The six odd directions are normals to the actual facets of the
graph ball. The six even ones are redundant supporting lines, so
the common angular-net theorem applies without a change of basis.
-/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

def graphThreshold (i : Dir 6) : ℝ := if i.val % 2 = 0 then 1 else √3/2

theorem graphThreshold_range (i : Dir 6) :
    1/((2:ℕ):ℝ) ≤ graphThreshold i ∧ graphThreshold i ≤ 1 := by
  have a : 1 ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  have b : √3 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  unfold graphThreshold
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem graphRange_euclidean (x : Site) : ‖equilateral x‖ ≤ (graphRange x:ℝ) := by
  obtain ⟨⟨u,h₀,h₁,h⟩⟩ := graphRange_path x
  have cmp (i : Fin (graphRange x+1)) : euclideanRadius (u i) ≤ (i.val:ℝ) := by
    induction i using Fin.induction with
    | zero => simp [h₀,euclideanRadius_zero]
    | succ i ih =>
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      exact (adjacent_euclideanRadius_le (h i)).trans (add_le_add_left ih _)
  simpa only [h₁,Fin.val_last,euclideanRadius] using cmp (Fin.last (graphRange x))

theorem graphRange_real (x : Site) :
    (graphRange x:ℝ) = max (max |(x.1:ℝ)| |(x.2:ℝ)|) |(x.1:ℝ)+(x.2:ℝ)| := by
  rw [graphRange,Nat.cast_max,Nat.cast_max]
  simp

def graphAxis (x : Site) : Dir 6 → ℝ :=
  ![0,(x.1:ℝ)+x.2,0,x.2,0,-(x.1:ℝ),0,-((x.1:ℝ)+x.2),0,-(x.2:ℝ),0,x.1]

theorem graphProjection (x : Site) (i : Dir 6) (odd : i.val%2 ≠ 0) :
    project (angle 6 i) (equilateral x) = √3/2 * graphAxis x i := by
  have a : project (angle 6 1) (equilateral x) = √3/2 * ((x.1:ℝ)+x.2) := by
    rw [project_coords,show angle 6 1 = π/6 by norm_num [angle],
      cos_pi_div_six,sin_pi_div_six]
    simp [equilateral];ring
  have b : project (angle 6 3) (equilateral x) = √3/2 * x.2 := by
    rw [project_coords,show angle 6 3 = π/2 by norm_num [angle];ring,
      cos_pi_div_two,sin_pi_div_two]
    simp [equilateral];ring
  have c : project (angle 6 5) (equilateral x) = √3/2 * -(x.1:ℝ) := by
    rw [project_coords,show angle 6 5 = π - π/6 by norm_num [angle];ring,
      cos_pi_sub,sin_pi_sub,cos_pi_div_six,sin_pi_div_six]
    simp [equilateral];ring
  fin_cases i <;> try first | exact (odd rfl).elim | exact a | exact b | exact c
  · change project (angle 6 (opposite 6 1)) (equilateral x) = _
    rw [project_opposite,a]
    change _ = √3/2 * -((x.1:ℝ)+x.2)
    ring
  · change project (angle 6 (opposite 6 3)) (equilateral x) = _
    rw [project_opposite,b]
    change _ = √3/2 * -(x.2:ℝ)
    ring
  change project (angle 6 (opposite 6 5)) (equilateral x) = _
  rw [project_opposite,c]
  change _ = √3/2 * (x.1:ℝ)
  ring

theorem graphCut_iff (x : Site) (r : ℝ) :
    (∀ i, project (angle 6 i) (equilateral x) ≤ r * graphThreshold i) ↔
      (graphRange x:ℝ) ≤ r := by
  constructor
  · intro h
    have le (i : Dir 6) (odd : i.val%2 ≠ 0) : graphAxis x i ≤ r := by
      have hi := h i
      rw [graphProjection x i odd,graphThreshold,ite_eq_right odd,mul_comm r] at hi
      exact le_of_mul_le_mul_left hi (by positivity)
    rw [graphRange_real,max_le_iff,max_le_iff,abs_le,abs_le,abs_le]
    exact ⟨⟨⟨neg_le.mp (le 5 (by decide)),le 11 (by decide)⟩,
      ⟨neg_le.mp (le 9 (by decide)),le 3 (by decide)⟩⟩,
      ⟨neg_le.mp (le 7 (by decide)),le 1 (by decide)⟩⟩
  intro h i
  rw [graphThreshold]
  split_ifs with even
  · rw [mul_one]
    exact (project_le_norm _ _).trans ((graphRange_euclidean x).trans h)
  rw [graphProjection x i even,mul_comm r]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [graphRange_real,max_le_iff,max_le_iff,abs_le,abs_le,abs_le] at h
  rcases h with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e,f⟩
  fin_cases i <;> norm_num [graphAxis] <;> linarith

end
end KiwiLean.R398
