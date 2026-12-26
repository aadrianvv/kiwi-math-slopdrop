import KiwiLean.R033.SpliceInteriorRead
import KiwiLean.R033.RowResamplingBudget

/-! A single small row budget bounds both the removed old prefixes
and the untouched central polynomial against the replacement margin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem row_bill_parts (J N : ℕ) {v : ℕ → ℝ} (p : ∀ i, 0 ≤ v i) :
    (∑ i ∈ range J, v i) / (2:ℝ)^J ≤ resampleRowBill J N v ∧
    (∑ i ∈ Finset.Ico J N, v i / (2:ℝ)^i) ≤ resampleRowBill J N v ∧
    (∑ i ∈ range N, v i) / (2:ℝ)^N ≤ resampleRowBill J N v := by
  have a (k : ℕ) : 0 ≤ (∑ i ∈ range k, v i) / (2:ℝ)^k :=
    div_nonneg (sum_nonneg (fun i _ => p i)) (by positivity)
  have b : 0 ≤ (∑ i ∈ Finset.Ico J N, v i / (2:ℝ)^i) :=
    sum_nonneg fun i _ => div_nonneg (p i) (by positivity)
  unfold resampleRowBill
  exact ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right b) (a N),
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (a J)) (a N),
    le_add_of_nonneg_left (add_nonneg (a J) b)⟩

def spliceTolerance (κ : ℝ) := min (κ/64) (κ * exp (-1) / (4 * exp 1))

theorem spliceTolerance_pos {κ : ℝ} (kp : 0 < κ) : 0 < spliceTolerance κ := by
  unfold spliceTolerance; positivity

theorem splice_prefix_cost {J N L : ℕ} (lp : 0 < L) (size : firstDyadSite J = 2*L)
    {s : ℝ} (sg : s^2=1) (u : ℕ → ℝ) {κ : ℝ}
    (small : resampleRowBill J N (cutRun s u) < spliceTolerance κ) :
    2*exp 1*runAbs (fun j => s^j*u j) (2*L) ≤ κ*((L:ℝ)*exp (-1)) := by
  have b := (row_bill_parts J N (v:=cutRun s u) (fun _ => runAbs_nonneg ..)).1
  have lim : (2:ℝ)^J ≤ 2*(L:ℝ) := by
    have q := dyad_start_offset J
    exact_mod_cast (show (2:ℕ)^J ≤ 2*L by omega)
  have a : runAbs (fun j => s^j*u j) (2*L) ≤ spliceTolerance κ * (2:ℝ)^J := by
    rw [←size]
    exact (dyad_run_cost u sg J).trans ((div_le_iff₀ (by positivity)).mp (b.trans small.le))
  have sp := (rowBill_nonneg J N (v:=cutRun s u) (fun _ => runAbs_nonneg ..)).trans small.le
  have top := (le_div_iff₀ (by positivity : 0 < 4*exp 1)).mp
    (show spliceTolerance κ ≤ κ * exp (-1) / (4*exp 1) from min_le_right ..)
  apply (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left lim sp))
    (by positivity : 0 ≤ 2*exp 1)).trans
  linarith only [mul_le_mul_of_nonneg_right top (Nat.cast_nonneg (α:=ℝ) L)]

theorem splice_interior_cost {n J L : ℕ} (even : Even n) (lp : 0 < L)
    (size : firstDyadSite J = 2*L) (jh : firstDyadSite J ≤ 2*(n/4))
    {s : ℝ} (sg : s^2=1) (u v m : ℕ → ℝ) {κ x : ℝ} (xp : 0 ≤ x)
    (xu : x ≤ exp (-1/((2*L:ℕ):ℝ))) (kp : 0 < κ)
    (small : let h := 2*(n/4)
      let N := prefixCover h
      resampleRowBill J N (cutRun s u) + resampleRowBill J N (cutRun s v) +
        middleMark n (((h:ℝ)+1)^2) m < spliceTolerance κ) :
    |interiorRead n (2*L) (threePiece n (2*(n/4)) u v m) (s*x)| <
      κ * evenMass L (s*x) / 2 := by
  let h := 2*(n/4)
  let N := prefixCover h
  have jn : J ≤ N := firstDyad_strict.le_iff_le.mp (jh.trans (prefixCover_large h))
  have cut : 2*h ≤ n := by unfold h; omega
  have xu' : x ≤ 1 := xu.trans (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have cap := exp_implies_half_cut (by omega : 0<2*L) xp xu
  have absx : |s*x| = x := by
    rw [abs_mul,abs_of_nonneg xp,show |s|=1 from by rw [←sqrt_sq_eq_abs,sg,sqrt_one],one_mul]
  have mass : evenMass L (s*x) = evenMass L x := by simp [evenMass,mul_pow,sg]
  have ep : 0 < evenMass L x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lp.ne'
    exact zero_lt_one.trans_le (evenMass_first k x)
  let A := resampleRowBill J N (cutRun s u)
  let B := resampleRowBill J N (cutRun s v)
  let M := middleMark n (((h:ℝ)+1)^2) m
  have an : 0 ≤ A := rowBill_nonneg J N (fun _ => runAbs_nonneg ..)
  have mn : 0 ≤ M := div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (sqrt_nonneg _)
  have d := (splice_direct_cost jh jn sg u xp xu' cap).trans
    (mul_le_mul_of_nonneg_left
      (row_bill_parts J N (v:=cutRun s u) (fun _ => runAbs_nonneg ..)).2.1 (by positivity))
  have o := (splice_opposite_cost even cut jh jn sg v xp xu' cap).trans
    (mul_le_mul_of_nonneg_left
      (row_bill_parts J N (v:=cutRun s v) (fun _ => runAbs_nonneg ..)).2.2 (by positivity))
  have mid := splice_middle_cost n L m (absx.trans_le xu') (by rw [absx]; exact cap)
  rw [absx] at mid
  have price : A + B + M < κ/64 := small.trans_le (min_le_left ..)
  rw [mass,←size,interior_three_piece cut jh]
  apply (abs_add_le ..).trans_lt
  apply (add_le_add ((abs_add_le ..).trans (add_le_add d mid)) o).trans_lt
  change 4*evenMass L x*A + 4*evenMass L x*M + 16*evenMass L x*B < _
  apply lt_of_le_of_lt _ (show 16*evenMass L x*(κ/64) < κ*evenMass L x/2 by
    linarith only [mul_pos kp ep])
  linarith only [mul_le_mul_of_nonneg_left price.le ep.le,mul_nonneg ep.le an,mul_nonneg ep.le mn]

#print axioms splice_prefix_cost
#print axioms splice_interior_cost
end KiwiLean.R033
