import KiwiLean.R007.ModalLocalPrice
/-! For every original integer n, use a positive even Durfee side
and the two literal floor/ceiling charges whose sum is the required
residual area. Both prices have the same strict Gaussian local limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory Filter Real BlockFourier
open scoped Topology

def liveHalf (n:ℕ):ℕ:=max 1 (centralHalf n)
theorem liveHalf_pos (n:ℕ):0<liveHalf n:=lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
theorem liveHalf_tendsto:Tendsto liveHalf atTop atTop:=
  tendsto_atTop_mono (fun _=>le_max_right _ _) centralHalf_tendsto

def remainingArea (n:ℕ):ℕ:=n-(2*liveHalf n)^2
def lowerCharge (n:ℕ):ℕ:=remainingArea n/2
def upperCharge (n:ℕ):ℕ:=remainingArea n-lowerCharge n
def cutBudget :ℝ:=10*(4+4/Real.log 2)+10

theorem charges_at_mode (n:ℕ) (H:1≤centralHalf n) :
    (2*liveHalf n)^2+lowerCharge n+upperCharge n=n ∧
    |chargeMean 1 (modalSuccess (liveHalf n) (liveHalf_pos n))-(lowerCharge n:ℝ)|≤cutBudget*(liveHalf n:ℝ) ∧
    |chargeMean 1 (modalSuccess (liveHalf n) (liveHalf_pos n))-(upperCharge n:ℝ)|≤cutBudget*(liveHalf n:ℝ) := by
  let N:=liveHalf n
  let d:=2*N
  have E:centralHalf n=N:=(max_eq_right H).symm
  have D:0<N:=liveHalf_pos n
  have R:=central_mean_error n
  change 0≤(n:ℝ)-modalArea (2*centralHalf n) ∧ _ at R
  rw [E] at R
  have A:((d^2:ℕ):ℝ)≤n:=by
    simp only [Nat.cast_pow]
    exact (modal_area_window d).1.trans (sub_nonneg.mp R.1)
  have dn:d^2≤n:=by exact_mod_cast A
  have mass: d^2+remainingArea n=n:=Nat.add_sub_of_le dn
  have T:lowerCharge n+upperCharge n=remainingArea n:=by
    unfold upperCharge lowerCharge
    omega
  have B:2*lowerCharge n≤remainingArea n ∧ remainingArea n≤2*lowerCharge n+1:=by unfold lowerCharge;omega
  have U:remainingArea n≤2*upperCharge n ∧ 2*upperCharge n≤remainingArea n+1:=by omega
  refine ⟨by change d^2+_+_=n;omega,?_⟩
  have X:=modal_mean_sum N D
  have S:(d:ℝ)^2+(remainingArea n:ℝ)=(n:ℝ):=by exact_mod_cast mass
  have L0:(2:ℝ)*(lowerCharge n:ℝ)≤remainingArea n:=by exact_mod_cast B.1
  have L1:(remainingArea n:ℝ)≤2*(lowerCharge n:ℝ)+1:=by exact_mod_cast B.2
  have U0:(remainingArea n:ℝ)≤2*(upperCharge n:ℝ):=by exact_mod_cast U.1
  have U1:(2:ℝ)*(upperCharge n:ℝ)≤remainingArea n+1:=by exact_mod_cast U.2
  have Lp:0<Real.log 2:=Real.log_pos (by norm_num)
  let C:ℝ:=4+4/Real.log 2
  have Cp:0<C:=by dsimp [C];positivity
  have Np:(1:ℝ)≤N:=by exact_mod_cast (show 1≤N from D)
  have dc:(d:ℝ)=2*(N:ℝ):=by dsimp [d];push_cast;rfl
  change modalArea d=(d:ℝ)^2+2*chargeMean 1 (modalSuccess N D) at X
  change 0≤(n:ℝ)-modalArea d ∧ (n:ℝ)-modalArea d≤(2*(d:ℝ)+1)*C+6 at R
  change |chargeMean 1 (modalSuccess N D)-(lowerCharge n:ℝ)|≤(10*C+10)*(N:ℝ) ∧
         |chargeMean 1 (modalSuccess N D)-(upperCharge n:ℝ)|≤(10*C+10)*(N:ℝ)
  rw [dc] at R
  have CN: C≤C*(N:ℝ):=by simpa only [mul_one] using mul_le_mul_of_nonneg_left Np Cp.le
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [X,S,R.1,R.2,L0,L1,U0,U1,CN,Cp,Np]

theorem actual_two_wing_limits :
    let a:=fun n (z:ℕ)=>modalStd (liveHalf n) (liveHalf_pos n)*
      (chargeLaw 1 (modalSuccess (liveHalf n) (liveHalf_pos n))).real {z}
    Tendsto (fun n=>a n (lowerCharge n)) atTop (𝓝 (sqrt (2*Real.pi)/(2*Real.pi))) ∧
    Tendsto (fun n=>a n (upperCharge n)) atTop (𝓝 (sqrt (2*Real.pi)/(2*Real.pi))) := by
  intro a
  refine ⟨modal_local_price liveHalf lowerCharge liveHalf_pos liveHalf_tendsto (A:=cutBudget) ?_,
          modal_local_price liveHalf upperCharge liveHalf_pos liveHalf_tendsto (A:=cutBudget) ?_⟩ <;>
    filter_upwards [centralHalf_tendsto.eventually_ge_atTop 1] with n hn
  · exact (charges_at_mode n hn).2.1
  · exact (charges_at_mode n hn).2.2

#print axioms actual_two_wing_limits
end KiwiLean.R007.Switch
