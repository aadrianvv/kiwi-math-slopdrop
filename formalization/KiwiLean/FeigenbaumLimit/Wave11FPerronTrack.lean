import KiwiLean.FeigenbaumLimit.Wave11FPerronState
import KiwiLean.FeigenbaumLimit.Wave11FPerronError

namespace KiwiLean.Wave11F
open KiwiLean.Feigenbaum
open scoped BigOperators
noncomputable section

def py (x : ℝ) (i : ℕ) := (state x i).1
def pd (x : ℝ) (i : ℕ) := (state x i).2

theorem py_succ (x : ℝ) (i : ℕ) : py x (i+1)=py x i-2*(pd x i)^2/py x i := rfl
theorem pd_succ (x : ℝ) (i : ℕ) : pd x (i+1)=1+(pd x i)^2/py x i := rfl

variable {n : ℕ} (x : ℝ) (hp : ∀ i<n,0<py x i)

include hp in
theorem pd_at_least_one {i : ℕ} (hi : i≤n) : 1≤pd x i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [pd_succ]
    have H := div_nonneg (sq_nonneg (pd x i)) (hp i (by omega)).le
    linarith

include hp in
theorem py_decreasing {i : ℕ} (hi : i<n) : py x (i+1)≤py x i := by
  rw [py_succ]
  exact sub_le_self _ (div_nonneg (by positivity) (hp i hi).le)

include hp in
theorem py_sq_drop {i : ℕ} (hi : i<n) (hnext : 0<py x (i+1)) :
    2≤(py x i)^2-(py x (i+1))^2 := by
  let a := py x i
  let b := py x (i+1)
  let d := pd x i
  have ha := hp i hi
  have hd : 1≤d := pd_at_least_one x hp (by omega)
  have he : a-b=2*d^2/a := by dsimp [a,b,d]; rw [py_succ]; ring
  have H := mul_le_mul_of_nonneg_left (show a≤a+b by linarith) (show 0≤a-b by
    exact sub_nonneg.mpr (py_decreasing x hp hi))
  have HE : (a-b)*a=2*d^2 := by rw [he]; field_simp [show a≠0 from ha.ne']
  have HD : 1≤d^2 := by nlinarith [mul_nonneg (show 0≤d-1 by linarith) (show 0≤d+1 by linarith)]
  change 2≤a^2-b^2
  nlinarith

include hp in
theorem py_sq_budget (j k : ℕ) (h : j≤k) (hk : k<n) :
    2*((k:ℝ)-(j:ℝ))+(py x k)^2≤(py x j)^2 := by
  induction k,h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have H := py_sq_drop x hp (show k<n by omega) (hp (k+1) hk)
    have HI := ih (by omega)
    simp only [Nat.cast_succ]
    linarith

theorem topEigen_gt_eight (n : ℕ) (hn : 34≤n) : 8<topEigen n := by
  have h := (topEigen_positive_pivots n).1
  have H := py_sq_budget (topEigen n) h 0 (n-1) (by omega) (by omega)
  have HX : 0<topEigen n := h 0 (by omega)
  have HC : (33:ℝ)≤(n-1:ℕ) := by exact_mod_cast (show 33≤n-1 by omega)
  rw [show py (topEigen n) 0=topEigen n from rfl,Nat.cast_zero] at H
  by_contra! hTop
  have HM := mul_nonneg (show 0≤8-topEigen n by linarith) (show 0≤8+topEigen n by linarith)
  nlinarith [sq_nonneg (py (topEigen n) (n-1))]

include hp in
theorem pd_small_before (i : ℕ) (hi : i≤n) (h : ∀ j < i,4≤py x j) : pd x i≤2 := by
  induction i with
  | zero => change (1:ℝ)≤2; norm_num
  | succ i ih =>
    have hY := h i (by omega)
    have hD := ih (by omega) (fun j hj => h j (by omega))
    have hD₁ := pd_at_least_one x hp (show i≤n by omega)
    have HS : (pd x i)^2≤4 := by
      nlinarith [mul_nonneg (show 0≤2-pd x i by linarith) (show 0≤2+pd x i by linarith)]
    rw [pd_succ]
    have HH : (pd x i)^2/py x i≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

include hp in
theorem high_step_gap {i : ℕ} (hi : i<n) (h : ∀ j ≤ i,4≤py x j) :
    0≤py x i-py x (i+1) ∧ py x i-py x (i+1)≤8/py x i := by
  have hd := pd_small_before x hp i (by omega) (fun j hj => h j hj.le)
  have hd₁ := pd_at_least_one x hp (show i≤n by omega)
  have HS : (pd x i)^2≤4 := by
    nlinarith [mul_nonneg (show 0≤2-pd x i by linarith) (show 0≤2+pd x i by linarith)]
  refine ⟨sub_nonneg.mpr (py_decreasing x hp hi),?_⟩
  rw [py_succ,sub_sub_cancel]
  exact div_le_div_of_nonneg_right (by linarith) (hp i hi).le

theorem threshold_exists (hn : 34≤n) :
    ∃ T : ℕ, 0<T ∧ T<n ∧ 2≤py (topEigen n) T ∧ py (topEigen n) T<4 ∧
      (∀ j<T,4≤py (topEigen n) j) ∧ n-T≤9 := by
  let x := topEigen n
  have hh := topEigen_positive_pivots n
  have hp : ∀ j<n,0<py x j := hh.1
  have HX : 8<x := topEigen_gt_eight n hn
  have hE : ∃ T, T≤n ∧ py x T<4 := by
    by_contra! h
    have H := pd_small_before x hp n le_rfl (fun j hj => h j hj.le)
    have ht := h n le_rfl
    have E := hh.2.2
    change (py x n+x)/2=pd x n at E
    linarith
  let T := Nat.find hE
  have hT : T≤n ∧ py x T<4 := Nat.find_spec hE
  have hs (j : ℕ) (hj : j<T) : 4≤py x j := by
    by_contra! h
    have H := Nat.find_min' hE (show j≤n ∧ py x j<4 from ⟨by omega,h⟩)
    exact (not_le_of_gt hj) H
  have hT0 : 0<T := by
    by_contra! ho
    have H : T=0 := by omega
    have Hlt := hT.2
    rw [H] at Hlt
    change x<4 at Hlt
    linarith
  have H := high_step_gap x hp (i:=T-1) (by omega) (fun j hj => hs j (by omega))
  have hTy : 2≤py x T := by
    have hx := hs (T-1) (by omega)
    rw [show T-1+1=T by omega] at H
    have hr : 8/py x (T-1)≤2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hTn : T<n := by
    by_contra! h
    have HE : T=n := by omega
    have hD := pd_small_before x hp n le_rfl (fun j hj => hs j (by omega))
    have E := hh.2.2
    change (py x n+x)/2=pd x n at E
    rw [HE] at hTy
    linarith
  have hTail := py_sq_budget x hp T (n-1) (by omega) (by omega)
  have Hsq : (py x T)^2≤16 := by
    nlinarith [mul_nonneg (show 0≤4-py x T by linarith [hT.2]) (show 0≤4+py x T by linarith)]
  have he : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by exact_mod_cast (Nat.cast_sub (show 1≤n by omega) : ((n-1:ℕ):ℝ)=(n:ℝ)-(1:ℕ))
  rw [he] at hTail
  refine ⟨T,hT0,hTn,hTy,hT.2,hs,?_⟩
  have H : (n:ℝ)-(T:ℝ)≤9 := by linarith [sq_nonneg (py x (n-1))]
  have H' : (n:ℝ)≤(T:ℝ)+9 := by linarith
  have H'' : n≤T+9 := by exact_mod_cast H'
  omega

#print axioms threshold_exists
end
end KiwiLean.Wave11F
