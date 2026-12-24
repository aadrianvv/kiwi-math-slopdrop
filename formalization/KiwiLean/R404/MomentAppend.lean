import KiwiLean.R404.MomentNetPrice

/-! # Appending a center, with coincidences allowed -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real ArmMenger

def step (t : ℕ) (A : Finset Site) (i : Site) :=
  (t:ℝ)^(-(5/4:ℝ)) + ∑ j ∈ A, kernel i j

def price (K : ℝ) (t : ℕ) (rank : Site → ℕ) (A : Finset Site) :=
  budget K ^ A.card * ∏ i ∈ A, cost t rank A i

def extend (rank : Site → ℕ) (i : Site) (m : ℕ) (j : Site) := if j = i then m else rank j

theorem step_nn (t : ℕ) (A : Finset Site) (i : Site) :
    0 ≤ step t A i := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => kernel_nn ..)

theorem price_nn {K : ℝ} (k1 : 1 ≤ K) (t : ℕ) (rank : Site → ℕ) (A : Finset Site) :
    0 ≤ price K t rank A := mul_nonneg (pow_nonneg (zero_le_one.trans (budget_one k1)) _)
      (Finset.prod_nonneg fun _ _ => cost_nn ..)

theorem append_price {K : ℝ} (k1 : 1 ≤ K) (t : ℕ) (rank : Site → ℕ) (A : Finset Site)
    (inj : InjOn rank A) (i : Site) :
    ∃ r : Site → ℕ, InjOn r (insert i A : Finset Site) ∧
      price K t r (insert i A) ≤ price K t rank A * (budget K * step t A i) := by
  by_cases mem : i ∈ A
  · have one : 1 ≤ step t A i := by
      have self : kernel i i = 1 := by simp [kernel,shellDistance,latticeDist_self]
      exact ((self.symm.le.trans (Finset.single_le_sum (f:=kernel i)
        (fun _ _ => kernel_nn ..) mem))).trans (le_add_of_nonneg_left (by positivity))
    rw [Finset.insert_eq_of_mem mem]
    exact ⟨rank,inj,le_mul_of_one_le_right (price_nn k1 ..)
      (one_le_mul_of_one_le_of_one_le (budget_one k1) one)⟩
  let m := A.sup rank + 1
  let r := extend rank i m
  have high (j : Site) (hj : j ∈ A) : rank j < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=rank) hj)
  have old (j : Site) (hj : j ∈ A) : r j = rank j := by
    exact ite_eq_right (by rintro rfl;contradiction : j ≠ i)
  have top : r i = m := ite_eq_left rfl
  have embed : InjOn r (insert i A : Finset Site) := by
    intro x hx y hy eq
    rcases Finset.mem_insert.mp hx with rfl|a <;> rcases Finset.mem_insert.mp hy with rfl|b
    · rfl
    · exact ((high y b).ne ((old _ b).symm.trans (eq.symm.trans top))).elim
    · exact ((high x a).ne ((old _ a).symm.trans (eq.trans top))).elim
    exact inj a b ((old _ a).symm.trans (eq.trans (old _ b)))
  have orig (j : Site) (hj : j ∈ A) : cost t r (insert i A) j = cost t rank A j := by
    rw [cost,cost,Finset.sum_insert mem,top,old j hj,ite_eq_right (not_lt.mpr (high j hj).le),
      zero_add]
    exact congrArg (_+·) (Finset.sum_congr rfl fun k hk => by rw [old k hk])
  have last : cost t r (insert i A) i = step t A i := by
    rw [cost,step,Finset.sum_insert mem,top,ite_eq_right (lt_irrefl _),zero_add]
    exact congrArg (_+·) (Finset.sum_congr rfl fun j hj => by rw [old j hj,ite_eq_left (high j hj)])
  refine ⟨r,embed,le_of_eq ?_⟩
  rw [price,price,Finset.card_insert_of_notMem mem,pow_succ,Finset.prod_insert mem,
    last,Finset.prod_congr (s₁:=A) rfl orig]
  ring

def radial := radialBudget (5/4)

theorem radial_pos : 0 < radial := by
  have pos := dyadicCountConstant_pos (by norm_num : (5/4:ℝ) < 2)
  unfold radial radialBudget
  positivity

theorem sum_kernel {W : Finset Site} {i : Site} {T : ℕ} (tp : 1 ≤ T)
    (sub : ∀ j ∈ W, latticeDist i j ≤ T) :
    (∑ j ∈ W, kernel j i) ≤ radial * (T:ℝ)^(3/4:ℝ) := by
  have h := radial_weight_sum W i tp (fun _ m => sub _ m) (e:=5/4) (by norm_num) (by norm_num)
  rw [show (2-5/4:ℝ) = 3/4 by norm_num] at h
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
    rw [kernel,shellDistance,shellDistance,latticeDist_comm])) h

#print axioms append_price
#print axioms sum_kernel
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
