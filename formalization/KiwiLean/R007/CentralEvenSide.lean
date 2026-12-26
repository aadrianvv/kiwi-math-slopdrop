import KiwiLean.R007.ModeAreaSpacing
/-! An actual even side for every target size, not only along a chosen
subsequence. Its modal mean is at most O(side) away from that size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter
open scoped Topology

theorem modal_area_window (d:ℕ) :
    (d:ℝ)^2≤modalArea d ∧ modalArea d≤(1+2/Real.log 2)*(d:ℝ)^2 := by
  have P:0<Real.log 2:=Real.log_pos (by norm_num)
  have L:0≤∑i:Fin d,modalTerm d (i.val+1):=sum_nonneg fun i _=>(modalTerm_bounds (Nat.succ_pos _) i.isLt).1
  have U:(∑i:Fin d,modalTerm d (i.val+1))≤∑_i:Fin d,(d:ℝ)/Real.log 2 :=
    sum_le_sum fun i _=>(modalTerm_bounds (Nat.succ_pos _) i.isLt).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at U
  unfold modalArea
  refine ⟨by linarith only [L],?_⟩
  calc _≤(d:ℝ)^2+2*((d:ℝ)*(d:ℝ)/Real.log 2):=by
         rw [mul_div_assoc];linarith only [U]
       _=_:=by ring

theorem higher_modal_area (n:ℕ):∃j:ℕ,(n:ℝ)<modalArea (2*(j+1)) := by
  refine ⟨n,lt_of_lt_of_le ?_ (modal_area_window _).1⟩
  push_cast
  nlinarith only [sq_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n]

def centralHalf (n:ℕ):ℕ:=Nat.find (higher_modal_area n)
theorem central_bracket (n:ℕ):
    modalArea (2*centralHalf n)≤n ∧ (n:ℝ)<modalArea (2*(centralHalf n+1)) := by
  refine ⟨?_,Nat.find_spec (higher_modal_area n)⟩
  generalize he:centralHalf n=i
  cases i with
  | zero => simp [modalArea]
  | succ i =>
    have H:=Nat.find_min (higher_modal_area n) (show i<centralHalf n by omega)
    simpa only [not_lt] using H

theorem centralHalf_tendsto : Tendsto centralHalf atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let c:ℝ:=1+2/Real.log 2
  have cp:0≤c:=by dsimp [c];positivity
  filter_upwards [eventually_ge_atTop ⌈c*(2*((b:ℝ)+1))^2⌉₊] with n hn
  have U: c*(2*((b:ℝ)+1))^2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  by_contra hb
  have less:(centralHalf n:ℝ)≤b:=by exact_mod_cast (show centralHalf n≤b by omega)
  have E:(2*(centralHalf n+1):ℕ)≤2*(b+1):=by omega
  have pow:(↑(2*(centralHalf n+1):ℕ):ℝ)^2≤(2*((b:ℝ)+1))^2:=by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast E
  have Q:=((central_bracket n).2.trans_le (modal_area_window _).2).trans_le (mul_le_mul_of_nonneg_left pow cp)
  exact (not_lt_of_ge U) Q

theorem central_mean_error (n:ℕ) :
    let d:=2*centralHalf n
    0≤(n:ℝ)-modalArea d ∧
    (n:ℝ)-modalArea d≤(2*(d:ℝ)+1)*(4+4/Real.log 2)+6 := by
  intro d
  have H:=central_bracket n
  have E:2*(centralHalf n+1)=d+1+1:=by dsimp [d];omega
  rw [E] at H
  have U:=@modalArea_increment d
  have V:=@modalArea_increment (d+1)
  push_cast at V
  exact ⟨sub_nonneg.mpr H.1,by nlinarith only [H.2,U,V]⟩

#print axioms centralHalf_tendsto
#print axioms central_mean_error
end KiwiLean.R007.Switch
