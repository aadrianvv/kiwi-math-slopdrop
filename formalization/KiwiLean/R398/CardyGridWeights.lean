import KiwiLean.R398.CardyGridFaces

/-!
# Barycentric weights as global hat functions

On a closed face only its three vertices can have a nonzero weight.
The same formulas work on shared edges and at grid vertices.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Face

variable {f : Face} {z : ℂ}

theorem weight₀ (h : f.Closed z) : hat f.p z = 1-f.u z-f.v z := by
  rw [f.hat_eq]
  have x : f.dx f.p = 0 := by simp [dx]
  have y : f.dy f.p = 0 := by simp [dy]
  rw [x,y,Int.cast_zero,sub_zero,sub_zero,shape,abs_of_nonneg h.1,abs_of_nonneg h.2.1,
    abs_of_nonneg (add_nonneg h.1 h.2.1),max_eq_right (by linarith [h.1] : f.v z ≤ f.u z+f.v z),
    max_eq_right (by linarith [h.2.1] : f.u z ≤ f.u z+f.v z),max_eq_right (sub_nonneg.mpr h.2.2)]
  ring

theorem weight₁ (h : f.Closed z) : hat f.eastEnd z = f.u z := by
  have x : f.dx f.eastEnd = 1 := by unfold dx eastEnd;split <;> simp [east]
  have y : f.dy f.eastEnd = 0 := by unfold dy eastEnd;split <;> simp [east]
  have a := h.1
  have b := h.2.1
  have c := h.2.2
  rw [f.hat_eq,x,y,Int.cast_zero,Int.cast_one,sub_zero,shape,
    abs_of_nonpos (by linarith : f.u z-1 ≤ 0),abs_of_nonneg b,
    abs_of_nonpos (by linarith : f.u z-1+f.v z ≤ 0),
    max_eq_left (max_le (by linarith) (by linarith)),
    max_eq_right (by linarith : (0:ℝ) ≤ 1 - -(f.u z-1))]
  ring

theorem weight₂ (h : f.Closed z) : hat f.northEnd z = f.v z := by
  have x : f.dx f.northEnd = 0 := by unfold dx northEnd;split <;> simp [north]
  have y : f.dy f.northEnd = 1 := by unfold dy northEnd;split <;> simp [north]
  have a := h.1
  have b := h.2.1
  have c := h.2.2
  rw [f.hat_eq,x,y,Int.cast_zero,Int.cast_one,sub_zero,shape,
    abs_of_nonpos (by linarith : f.v z-1 ≤ 0),abs_of_nonneg a,
    abs_of_nonpos (by linarith : f.u z+(f.v z-1) ≤ 0),
    max_eq_left (by linarith : -(f.u z+(f.v z-1)) ≤ -(f.v z-1)),
    max_eq_right (by linarith : f.u z ≤ -(f.v z-1)),
    max_eq_right (by linarith : (0:ℝ) ≤ 1 - -(f.v z-1))]
  ring

theorem of_weight (h : f.Closed z) {q : Site} (ne : hat q z ≠ 0) :
    q = f.p ∨ q = f.eastEnd ∨ q = f.northEnd := by
  rw [f.hat_eq] at ne
  have lt : shape (f.u z - f.dx q) (f.v z - f.dy q) < 1 := by
    exact sub_pos.mp (lt_of_not_ge (fun bad => ne (max_eq_left bad)))
  rw [shape,max_lt_iff,max_lt_iff,abs_lt,abs_lt,abs_lt] at lt
  obtain ⟨⟨a,b⟩,⟨c,d⟩,l,u⟩ := lt
  have s := h.1
  have t := h.2.1
  have e := h.2.2
  have x : -1 < f.dx q := by exact_mod_cast (show (-1:ℝ) < f.dx q by linarith)
  have y : -1 < f.dy q := by exact_mod_cast (show (-1:ℝ) < f.dy q by linarith)
  have sum : f.dx q + f.dy q < 2 := by
    exact_mod_cast (show (f.dx q:ℝ)+f.dy q < 2 by linarith)
  unfold dx at x sum
  unfold dy at y sum
  unfold eastEnd northEnd
  split <;> simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    east,north] <;> split_ifs at * <;> omega

theorem distinct (f : Face) :
    f.p ≠ f.eastEnd ∧ f.p ≠ f.northEnd ∧ f.eastEnd ≠ f.northEnd := by
  unfold eastEnd northEnd
  split <;> simp [east,north,Prod.ext_iff]
  omega

end Face
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
