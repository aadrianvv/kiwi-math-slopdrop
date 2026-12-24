import KiwiLean.R404.HalfExpectation

/-! A scale-uniform upper bound of order h/r for a mixed pair of
half-plane arms. Neither arm needs to start on the boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

private theorem linear_anchor :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : Site) (h r : ℕ), N ≤ h →
      (r:ℝ) * (siteLaw critical).real (both c h r true) ≤ B*h := by
  obtain ⟨C,cp,N,np,price⟩ := boundary_tail
  refine ⟨12*(C+1),by linarith,N,np,?_⟩
  intro c h r hp
  let M := (r-1)/(12*h)
  have bound : (M:ℝ) * (siteLaw critical).real (both c h r true) ≤ C := by
    by_cases mp : 1 ≤ M
    · have valid : M*(12*h) ≤ r-1 := (Nat.div_mul_le_self (r-1) (12*h))
      have rp : 1 ≤ r := by
        have := Nat.mul_pos mp (by omega : 0 < 12*h)
        omega
      exact price c h M r hp mp (by rw [show 12*(M*h) = M*(12*h) by ring]; omega)
    simp only [show M = 0 from Nat.eq_zero_of_not_pos mp,Nat.cast_zero,zero_mul,cp.le]
  have size : (r:ℝ) ≤ 12*((M:ℝ)+1)*h := by
    have big : r-1 < (M+1)*(12*h) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 12*h)).mp (Nat.lt_succ_self M)
    exact_mod_cast (show r ≤ 12*(M+1)*h by rw [show 12*(M+1)*h = (M+1)*(12*h) by ring]; omega)
  let p := (siteLaw critical).real (both c h r true)
  have total : ((M:ℝ)+1)*p ≤ C+1 := by rw [add_mul,one_mul]; exact add_le_add bound measureReal_le_one
  apply (mul_le_mul_of_nonneg_right size measureReal_nonneg).trans
  calc
    _ = 12*(((M:ℝ)+1)*p)*h := by unfold p; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (by norm_num)) (by positivity)

theorem mixed_halfplane_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : Site) (h r : ℕ), N ≤ h →
      (r:ℝ) * (siteLaw critical).real (both c h r) ≤ B*h := by
  obtain ⟨C,cp,N,np,anchor⟩ := linear_anchor
  obtain ⟨K,kp,small⟩ := reach_small (ε:=1/4) (by norm_num)
  let D := 2*(K:ℝ)+2
  have dp : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨2*C*D+1,by nlinarith,N+20,by omega,?_⟩
  intro c h r hp
  let H := K*(h+1)+1
  have low := Nat.le_mul_of_pos_left (h+1) kp
  have high : ((H+1:ℕ):ℝ) ≤ D*h := by
    have big := Nat.mul_le_mul_left K (show h+1 ≤ 2*h by omega)
    have nat : H+1 ≤ (2*K+2)*h := by
      unfold H
      rw [add_mul]
      rw [← mul_assoc,mul_comm K 2] at big
      omega
    unfold D
    exact_mod_cast nat
  have add : ((H+1:ℕ):ℝ) ≤ 2*C*D*h := high.trans (by
    rw [mul_assoc (2*C)]
    exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by positivity)) (by linarith))
  rw [add_mul,one_mul]
  by_cases size : H+2 ≤ r
  case neg =>
    exact (mul_le_of_le_one_right (Nat.cast_nonneg r) measureReal_le_one).trans
      ((le_trans (by exact_mod_cast (show r ≤ H+1 by omega)) add).trans
        (le_add_of_nonneg_right (by positivity)))
  have shift : (r:ℝ) = ((r-1:ℕ):ℝ)+1 := by exact_mod_cast (show r = r-1+1 by omega)
  have pass := anchored_price (h:=h) (H:=H) (by unfold H; omega) size
    (small c (h+1) H (by omega) (by unfold H; omega))
  have base := anchor c (H+1) (r-1) (by unfold H; omega)
  rw [shift,add_mul,one_mul]
  refine add_le_add ?_ (measureReal_le_one.trans (by exact_mod_cast (show 1 ≤ h by omega)))
  apply (mul_le_mul_of_nonneg_left pass (by positivity)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left base (by norm_num)).trans (by
    rw [←mul_assoc,mul_assoc (2*C)]
    exact mul_le_mul_of_nonneg_left high (by linarith))

#print axioms mixed_halfplane_bound
end KiwiLean.R404.Triangular.Shore
