import KiwiLean.R404.MomentWeight

/-! # Charging the nearby survivors to the removed centers -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real

def total (K : ℝ) (t : ℕ) (rank : Site → ℕ) (A : Finset Site) (h : Site → ℕ) :=
  budget K ^ A.card * ∏ i ∈ A, allowance t rank A h i

theorem total_nn {K : ℝ} (k1 : 1 ≤ K) (t : ℕ) (rank : Site → ℕ) (A : Finset Site)
    (h : Site → ℕ) : 0 ≤ total K t rank A h :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (budget_one k1)) _)
    (Finset.prod_nonneg fun _ _ => allowance_nn ..)

theorem subprod {X A : Finset Site} (sub : X ⊆ A) (f : Site → ℝ) :
    (∏ i ∈ A, if i ∈ X then f i else 1) = ∏ i ∈ X, f i := by
  rw [← Finset.prod_filter,show A.filter (· ∈ X) = X by
    ext i;exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => sub h)]

theorem charge_step {K : ℝ} (k1 : 1 ≤ K) {d : ℕ} (dp : 1 ≤ d) (t : ℕ)
    (rank : Site → ℕ) {A B : Finset Site} (sp : Spaced A d) (sub : B ⊆ A)
    (close : ∀ i ∈ A \ B, ∃ j ∈ B, rank j < rank i ∧ latticeDist i j ≤ 2*d)
    (h : Site → ℕ) :
    (∏ i ∈ Near A B d, charge K d h i) * total K t rank B (update A B d h) ≤
      total K t rank A h := by
  let X := Near A B d
  let f := charge K d h
  let g := allowance t rank B (update A B d h)
  let a := allowance t rank A h
  have xa : X ⊆ A := Finset.filter_subset _ _
  have pt (i : Site) (hi : i ∈ A) :
      (if i ∈ X then f i else 1) * (if i ∈ B then g i else 1) ≤
        (if i ∈ X then overhead K else 1) * a i := by
    by_cases x : i ∈ X
    · rw [ite_eq_left x,ite_eq_left x]
      by_cases b : i ∈ B
      · rw [ite_eq_left b]
        exact keep_charge k1 dp t rank sub h x
      rw [ite_eq_right b,mul_one]
      obtain ⟨j,hj,lt,small⟩ := close i (Finset.mem_sdiff.mpr ⟨hi,b⟩)
      exact remove_charge k1 h (covers_dist dp ⟨j,sub hj,lt,small⟩)
    have b : i ∈ B := by
      by_contra no
      exact x (near_removed d (Finset.mem_sdiff.mpr ⟨hi,no⟩))
    rw [ite_eq_right x,ite_eq_right x,ite_eq_left b,one_mul,one_mul]
    unfold g a allowance
    rw [update,ite_eq_right (show i ∉ Near A B d from x)]
    exact mul_le_mul_of_nonneg_left (cost_mono t rank sub i) (by positivity)
  have non (i) : 0 ≤ (if i ∈ X then f i else 1) * (if i ∈ B then g i else 1) :=
    mul_nonneg (ite_nonneg (charge_nn k1 ..) zero_le_one)
      (ite_nonneg (allowance_nn ..) zero_le_one)
  have prod := Finset.prod_le_prod₀ (fun i _ => non i) pt
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,subprod xa,subprod sub,subprod xa,
    Finset.prod_const] at prod
  have raised : budget K ^ B.card * overhead K ^ X.card ≤ budget K ^ A.card := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (overhead_one k1)
      (near_count dp sp B)) (pow_nonneg (zero_le_one.trans (budget_one k1)) B.card)).trans_eq
    rw [pow_mul]
    change budget K ^ B.card * budget K ^ (A \ B).card = _
    rw [← pow_add,Nat.add_comm,Finset.card_sdiff_add_card_eq_card sub]
  change (∏ i ∈ X, f i) * (budget K ^ B.card * ∏ i ∈ B, g i) ≤
    budget K ^ A.card * ∏ i ∈ A, a i
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left prod (pow_nonneg (zero_le_one.trans (budget_one k1)) _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right raised (Finset.prod_nonneg fun _ _ => allowance_nn ..)

theorem charge_finish {K : ℝ} (k1 : 1 ≤ K) {t d : ℕ} (tp : 1 ≤ t) (td : t ≤ d) (rank : Site → ℕ)
    (A : Finset Site) (h : Site → ℕ) :
    (∏ i ∈ A, charge K d h i) ≤ total K t rank A h := by
  unfold total
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => charge_nn k1 ..)
  intro i _
  refine (remove_charge (t:=t) (rank:=rank) (A:=A) (i:=i) k1 h ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (allowance_nn ..))
  · have one : (1:ℝ) ≤ 19^(5/4:ℝ) := one_le_rpow (by norm_num) (by norm_num)
    have small : (d:ℝ)^(-(5/4:ℝ)) ≤ (t:ℝ)^(-(5/4:ℝ)) := rpow_le_rpow_of_nonpos
      (by exact_mod_cast tp) (by exact_mod_cast td) (by norm_num)
    exact small.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      ite_nonneg (kernel_nn i j) le_rfl)).trans (le_mul_of_one_le_left (cost_nn ..) one))
  exact le_self_pow₀ (overhead_one k1) (by norm_num)

#print axioms charge_step
#print axioms charge_finish
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
