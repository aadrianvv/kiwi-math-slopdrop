import KiwiLean.R033.JumpKernel

/-! An exact representation of the lattice cosine symbol by averaging the two endpoint tests of each density cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpSymbol (h s : ℝ) :=
  ∑' i : ℤ, jumpWeight h i.natAbs * cos ((i:ℝ)*h*s)

def jumpAverage (h s : ℝ) (i : ℤ) :=
  (cos ((i:ℝ)*h*s) + cos (((i:ℝ)+1)*h*s))/2

theorem jumpSymbol_cells {h : ℝ} (hp : 0 < h) (s : ℝ) :
    HasSum (fun i : ℤ => jumpCell h i * jumpAverage h s i) (jumpSymbol h s) := by
  let c := fun i : ℤ => cos ((i:ℝ)*h*s)
  let f := fun i : ℤ => jumpCell h i * c i
  let g := fun i : ℤ => jumpCell h i * c (i+1)
  have summable (v : ℤ → ℤ) : Summable (fun i => jumpCell h i * c (v i)) := by
    refine Summable.of_norm_bounded (jumpCell_sum hp).summable fun i => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpCell_pos hp _)]
    exact mul_le_of_le_one_right (jumpCell_pos hp _).le (abs_cos_le_one _)
  have sf : HasSum f (∑' i, f i) := (summable id).hasSum
  have sg : HasSum g (∑' i, g i) := (summable (· + 1)).hasSum
  have sh : HasSum (fun i : ℤ => g (i-1)) (∑' i, g i) :=
    (Equiv.subRight (1:ℤ)).hasSum_iff.mpr sg
  have eq : jumpSymbol h s = ((∑' i, f i) + (∑' i, g i))/2 := by
    unfold jumpSymbol
    refine HasSum.tsum_eq ?_
    refine ((sf.add sh).div_const 2).congr_fun fun i => ?_
    simp only [f,g,c,sub_add_cancel,jumpWeight_int hp.le]
    ring
  rw [eq]
  refine ((sf.add sg).div_const 2).congr_fun fun i => ?_
  simp only [f,g,c,jumpAverage,Int.cast_add,Int.cast_one]
  ring

#print axioms jumpSymbol_cells
end KiwiLean.R033
