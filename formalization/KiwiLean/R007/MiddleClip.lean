import KiwiLean.R007.MiddleGeometry

/-! # Clipping the linear cut formula at the smaller Durfee side -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset YoungDiagram
open scoped ENNReal NNReal Classical Topology

variable {m w d e k n : ℕ} {M Q : ℝ}

def between (x : Fin d → ℕ) (k p : ℕ) :=
  min k d*d+cappedMass k x ≤ p ∧ p ≤ k*d+cappedMass k x

theorem clip {A : YoungDiagram} {x : Fin d → ℕ} (h : side A = d)
    (hu : ∀ k ≤ d, rowPrefix A k = k*d+cappedMass k x) (k : ℕ) :
    between x k (rowPrefix A k) := by
  induction k with
  | zero => rw [hu _ (Nat.zero_le _)]; simp [between]
  | succ k ih =>
    by_cases hk : k+1 ≤ d
    · rw [hu _ hk]
      simp [between,min_eq_left hk]
    have hd : d ≤ k := by omega
    have hc : cappedMass (k+1) x = cappedMass k x := by
      apply sum_congr rfl
      intro i _
      rw [min_eq_right (by omega : i.val+1 ≤ k+1),min_eq_right (i.isLt.trans_le hd)]
    have hr := nextRow_small A k (h.trans_le hd)
    have he : rowPrefix A (k+1) = rowPrefix A k + A.rowLen k := sum_range_succ _ _
    rw [between,min_eq_right hd] at ih
    rw [between,min_eq_right (by omega),hc,he,Nat.succ_mul]
    omega

theorem clip_row (x : ArrayPair d) (k : ℕ) :
    between x.1 k (DurfeeCode.rowTest ⟨d,x⟩ k) := by
  rw [rowTest_reads]
  exact clip (x:=x.1) (code_side ⟨d,x⟩) (fun j hk => array_prefix_rows d x j hk) k

theorem clip_col (x : ArrayPair d) (k : ℕ) :
    between x.2 k (DurfeeCode.colTest ⟨d,x⟩ k) := by
  rw [colTest_reads,←prefix_transpose]
  refine clip (x:=x.2) ((side_transpose _).trans (code_side ⟨d,x⟩)) (fun k hk => ?_) k
  rw [prefix_transpose]
  exact array_prefix_columns d x _ hk

theorem side_error (hM : 0 < M) (hm : 0 < m) (hm' : (m:ℝ) ≤ M) (hd : m ≤ d)
    (hk : k ≤ max d e) (hq : 1 ≤ Q) (h1 : (d:ℝ) ≤ Q*M) (h2 : (e:ℝ) ≤ Q*M) :
    ((k*e:ℕ):ℝ)/M - ((min k d*d:ℕ):ℝ)/M ≤
      factor m k * (2*Q*|(d:ℝ)-e|) := by
  have hp := zero_le_one.trans hq
  have hx : (k:ℝ) ≤ Q*M := (Nat.cast_le.mpr hk).trans (by rw [Nat.cast_max]; exact max_le h1 h2)
  have he : (e:ℝ)-d ≤ |(d:ℝ)-e| := by rw [abs_sub_comm]; exact le_abs_self _
  rw [←sub_div,div_le_iff₀ hM]
  by_cases hu : k ≤ d
  · rw [min_eq_left hu,Nat.cast_mul,Nat.cast_mul,←mul_sub]
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)).trans
    have hh : (k:ℝ) ≤ factor m k * (2*Q*M) := by
      rcases le_total m k with hl|hl
      · rw [factor,min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hl)),one_mul]
        nlinarith
      rw [factor,min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hl)),
        div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by ring)
  have hl : k ≤ e := by omega
  rw [min_eq_right (by omega),Nat.cast_mul,Nat.cast_mul,factor,
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast hd.trans (le_of_not_ge hu))),
    one_mul]
  have hv := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ e by exact_mod_cast hl)
    (Nat.cast_nonneg (α:=ℝ) e)
  nlinarith only [hv,mul_le_mul he (show (e:ℝ)+d ≤ 2*Q*M by linarith)
    (by positivity) (abs_nonneg _)]

theorem beats_cut (hM : 0 < M) (hm : 0 < m) (hm' : (m:ℝ) ≤ M) (hd : m ≤ d) (he : m ≤ e)
    (hk : k ≤ max d e) (hq : 1 ≤ Q) (h1 : (d:ℝ) ≤ Q*M) (h2 : (e:ℝ) ≤ Q*M)
    {x : Fin d → ℕ} {y : Fin e → ℕ} {p q : ℕ} (hx : between x k p) (hy : between y k q)
    (h : factor m k * ((2*Q+1)*|(d:ℝ)-e|) ≤ effect M 0 x k - effect M 0 y k) :
    q ≤ p := by
  apply hy.2.trans
  apply le_trans _ hx.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (div_le_div_iff_of_pos_right hM).mp
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div,centered_cap hM,centered_cap hM]
  have hb := base_diff hM hm he hd k
  rw [abs_sub_comm] at hb
  linarith only [hb,h,side_error hM hm hm' hd hk hq h1 h2]

#print axioms beats_cut
end KiwiLean.R007.Switch.Low.Middle
