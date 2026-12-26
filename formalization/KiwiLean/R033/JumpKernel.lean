import KiwiLean.R033.JumpWeight

/-! The two adjacent cells describe a symmetric probability distribution on the integer lattice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sechDensity_mass : (∫ x : ℝ, sechDensity x) = 1 := by
  simpa using sech_cosine 0

theorem sechDensity_int : Integrable sechDensity := by
  by_contra fail
  exact one_ne_zero (sechDensity_mass.symm.trans (integral_undef fail))

def jumpBin (h : ℝ) (i : ℤ) := Ioc ((i:ℝ)*h) ((i+1)*h)

theorem jumpBin_mass {h : ℝ} (hp : 0 < h) {f : ℝ → ℝ} (int : Integrable f) :
    HasSum (fun i : ℤ => ∫ x in jumpBin h i, f x) (∫ x, f x) := by
  have full : (⋃ i : ℤ, jumpBin h i) = univ := by
    simpa [jumpBin,zsmul_eq_mul] using iUnion_Ioc_zsmul hp
  have dis : Pairwise (fun i j => Disjoint (jumpBin h i) (jumpBin h j)) := by
    apply Pairwise.of_lt
    intro i j ij
    have le : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [Set.disjoint_left]
    intro x xi xj
    exact (not_lt_of_ge (xi.2.trans (mul_le_mul_of_nonneg_right le hp.le))) xj.1
  have hs := hasSum_integral_iUnion (s:=jumpBin h) (fun _ => measurableSet_Ioc) dis
    int.integrableOn
  rw [full,setIntegral_univ] at hs
  exact hs

theorem jumpCell_eq {h : ℝ} (hp : 0 < h) (i : ℤ) :
    jumpCell h i = ∫ x in jumpBin h i, sechDensity x :=
  intervalIntegral.integral_of_le (by linarith : (i:ℝ)*h ≤ (i+1)*h)

theorem jumpCell_sum {h : ℝ} (hp : 0 < h) : HasSum (jumpCell h) 1 := by
  have H := jumpBin_mass hp sechDensity_int
  rw [sechDensity_mass] at H
  exact H.congr_fun (fun i => jumpCell_eq hp i)

theorem jumpWeight_sum {h : ℝ} (hp : 0 < h) :
    HasSum (fun i : ℤ => jumpWeight h i.natAbs) 1 := by
  have H := jumpCell_sum hp
  have shift : HasSum (fun i : ℤ => jumpCell h (i-1)) 1 :=
    by simpa only [Function.comp_def,Equiv.subRight_apply] using ((Equiv.subRight (1:ℤ)).hasSum_iff.mpr H)
  have S := (shift.add H).div_const 2
  rw [show ((1:ℝ)+1)/2=1 by norm_num] at S
  exact S.congr_fun (fun i => jumpWeight_int hp.le i)

#print axioms jumpWeight_sum
end KiwiLean.R033
