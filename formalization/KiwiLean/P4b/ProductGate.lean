import KiwiLean.P4b.LogisticGate
import KiwiLean.P4b.Orthant

/-! Smooth approximations whose mixed second derivatives are nonnegative. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

def entire (n : ℕ) (x : ι → ℝ) : ℝ := ∏ i, gate n (x i)

def first (n : ℕ) (i : ι) (x : ι → ℝ) : ℝ := slope n (x i) * entire n x

lemma entire_pos (n : ℕ) (x : ι → ℝ) : 0 < entire n x :=
  Finset.prod_pos fun i _ ↦ gate_pos n (x i)

lemma entire_le (n : ℕ) (x : ι → ℝ) : entire n x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ (gate_pos n (x i)).le) (fun i _ ↦ gate_le n (x i))

lemma first_bound (n : ℕ) (i : ι) (x : ι → ℝ) : |first n i x| ≤ (n:ℝ)^2 := by
  rw [first,abs_mul,abs_of_pos (entire_pos n x)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (entire_le _ _)).trans (slope_bound _ _)

lemma entire_cont (n : ℕ) : Continuous (entire (ι := ι) n) :=
  continuous_finsetProd _ fun i _ ↦ (gate_cont n).comp (continuous_apply i)

lemma first_cont (n : ℕ) (i : ι) : Continuous (first n i) :=
  ((slope_cont n).comp (continuous_apply i)).mul (entire_cont n)

lemma entire_smooth (n : ℕ) : Smooth (entire (ι := ι) n) (first n) (1+(n:ℝ)^2) := by
  classical
  refine ⟨entire_cont n,first_cont n,fun x ↦ ?_,fun i x ↦ ?_,?_⟩
  · rw [abs_of_pos (entire_pos n x)]
    exact (entire_le _ _).trans (le_add_of_nonneg_right (by positivity))
  · exact (first_bound n i x).trans (le_add_of_nonneg_left zero_le_one)
  intro u v t hu
  have hd (i : ι) : HasDerivAt (fun s ↦ gate n (u s i))
      ((slope n (u t i) * gate n (u t i)) * v i) t :=
    (gate_deriv _ _).comp t (hu i)
  have he := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ hd i)
  convert! he using 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [first,entire,← Finset.mul_prod_erase _ _ hi,smul_eq_mul]
  ring

variable [DecidableEq ι]

def second (n : ℕ) (i j : ι) (x : ι → ℝ) : ℝ :=
  slope n (x i) * first n j x +
    if j = i then (n:ℝ)^2 * gate n (x i) * first n i x else 0

lemma second_nonneg (n : ℕ) {i j : ι} (h : i ≠ j) (x : ι → ℝ) : 0 ≤ second n i j x := by
  rw [second,ite_eq_right h.symm,add_zero,first]
  exact mul_nonneg_of_nonpos_of_nonpos (slope_nonpos _ _)
    (mul_nonpos_of_nonpos_of_nonneg (slope_nonpos _ _) (entire_pos n x).le)

lemma second_bound (n : ℕ) (i j : ι) (x : ι → ℝ) : |second n i j x| ≤ 2*(n:ℝ)^4 := by
  have hb : (n:ℝ)^2 * (n:ℝ)^2 + (n:ℝ)^2 * (n:ℝ)^2 = 2*(n:ℝ)^4 := by ring
  rw [second,← hb]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (slope_bound n _) (first_bound n j x) (abs_nonneg _) (sq_nonneg _)
  split_ifs
  · rw [abs_mul,abs_mul,abs_of_pos (gate_pos _ _),abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (gate_le _ _))
      (first_bound n i x) (abs_nonneg _) (sq_nonneg _)
  · rw [abs_zero]
    positivity

lemma first_smooth (n : ℕ) (i : ι) :
    Smooth (first n i) (second n i) ((n:ℝ)^2 + 2*(n:ℝ)^4) := by
  refine ⟨first_cont n i,?_,fun x ↦ (first_bound n i x).trans (le_add_of_nonneg_right
    (by positivity)),fun j x ↦ (second_bound n i j x).trans (le_add_of_nonneg_left (sq_nonneg _)),?_⟩
  · intro j
    have hs := slope_cont n
    have hg := gate_cont n
    have hf := first_cont n (ι := ι)
    unfold second
    split_ifs <;> fun_prop
  intro u v t hu
  have hd : HasDerivAt (fun s ↦ slope n (u s i))
      ((n:ℝ)^2 * ((slope n (u t i) * gate n (u t i)) * v i)) t :=
    (((gate_deriv n _).comp t (hu i)).sub_const 1).const_mul _
  have he := hd.mul ((entire_smooth n).diff u v t hu)
  convert! he using 1
  simp only [second,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [add_comm]
  congr 1
  · rw [first]; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

#print axioms entire_smooth
#print axioms first_smooth
#print axioms second_nonneg
end
end KiwiLean.P4b.Gauss
