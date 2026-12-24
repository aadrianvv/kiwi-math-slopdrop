import KiwiLean.R007.ActualSideTarget
import KiwiLean.R007.PaddedPhysicalIdentity
/-! Center the true integer target at any moving central Durfee side,
without a parity subsequence. Omitting its optional last cell from the
center costs at most 2M, hence o(M^(3/2)). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

theorem addition_mean (q:Tilt)(k a r:ℕ):
    chargeMean (k+1) (fun i:Fin (a+r)=>geomSuccess q (k+i.val))=
    chargeMean (k+1) (fun i:Fin a=>geomSuccess q (k+i.val))+
    chargeMean (k+a+1) (fun i:Fin r=>geomSuccess q (k+a+i.val)):=by
  unfold chargeMean;rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.cast_add,Nat.cast_one,Nat.add_assoc]
  congr 1;apply sum_congr rfl;intro i _
  congr 1;ring

theorem paired_pad_center (M:ℝ)(P:0<M)(a r:ℕ):
    let q:=boltzTilt M P
    let κ:=doubleChargeLaw (packetLaw q a r)
    targetArea M (a+r)=((a+r:ℕ):ℝ)^2+
      2*chargeMean 1 (fun i:Fin a=>geomSuccess q i.val)+(∫n,(n:ℝ) ∂κ):=by
  intro q κ
  have E:=packet_mean q a r
  have F:=double_mean _ E.1
  rw [F.2,E.2,target_true M P (a+r)]
  have C:=addition_mean q 0 a r
  simp only [Nat.zero_add] at C
  rw [C];ring

theorem paired_side_forgetting_last (M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (N r:ℕ→ℕ)(short:∀n,r n≤1){u:ℝ}
    (U:Tendsto (fun n=>loc (M n) (2*N n+r n)) atTop (𝓝 u)):
    Tendsto (fun n=>((2*N n:ℕ):ℝ)/M n) atTop (𝓝 b):=by
  have D:=macroscopic_side_of_loc M P large _ U
  have R:Tendsto (fun n=>(r n:ℝ)/M n) atTop (𝓝 0):=by
    apply squeeze_zero (fun n=>div_nonneg (Nat.cast_nonneg _) (P n).le) (fun n=>?_ )
      (tendsto_const_nhds.div_atTop large : Tendsto (fun n=>(1:ℝ)/M n) atTop (𝓝 0))
    exact div_le_div_of_nonneg_right (by exact_mod_cast short n) (P n).le
  have C:=D.sub R;rw [sub_zero] at C
  apply C.congr';filter_upwards with n
  push_cast;ring

theorem optional_cell_center (N r:ℕ→ℕ)(hN:∀n,0<N n)(short:∀n,r n≤1){u:ℝ}
    (U:Tendsto (fun n=>loc (temperature n) (2*N n+r n)) atTop (𝓝 u)):
    let M:=temperature
    let d:=fun n=>2*N n+r n
    let s:=fun n=>originalWingSd (M n) (temperature_pos n) (N n)
    let q:=fun n=>boltzTilt (M n) (temperature_pos n)
    let κ:=fun n=>doubleChargeLaw (packetLaw (q n) (2*N n) (r n))
    let diff:=fun n=>2*chargeMean 1 (fun i:Fin (2*N n)=>geomSuccess (q n) i.val)-(integerSurplus n (d n):ℝ)
    Tendsto (fun n=>(∫j,(j:ℝ) ∂κ n)/s n) atTop (𝓝 0) ∧
    Tendsto (fun n=>diff n/s n) atTop (𝓝 ((4*b)*u/sqrt (clock b))):=by
  intro M d s q κ diff
  let S:=fun n=>M n*sqrt (M n)
  let A:=fun n=>∫j,(j:ℝ) ∂κ n
  have C:=positive_wing_scale M temperature_pos temperature_large N hN (Real.log_pos (by norm_num : (1:ℝ)<2))
    (paired_side_forgetting_last M temperature_pos temperature_large N r short U)
  have f(n):A n≤2*M n:=(leftover_mean_price (M n) (temperature_pos n) _ _ (short n)).2
  have s0(n):0<S n:=mul_pos (temperature_pos n) (sqrt_pos.mpr (temperature_pos n))
  have small:Tendsto (fun n=>A n/S n) atTop (𝓝 0):=by
    refine squeeze_zero (fun n=>div_nonneg (integral_nonneg (fun _=>Nat.cast_nonneg _)) (s0 n).le) (fun n=>?_)
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp temperature_large):Tendsto (fun n=>(2:ℝ)/sqrt (M n)) atTop (𝓝 0))
    exact (div_le_div_of_nonneg_right (f n) (s0 n).le).trans_eq (by dsimp only [S];have q0 : M n ≠ 0 := (temperature_pos n).ne';field_simp [q0])
  have Z:=(actual_integer_saddle d U).neg.sub small
  rw [neg_mul,neg_neg,sub_zero] at Z
  have Y:=Z.div C.2 C.1.ne'
  have X:=small.div C.2 C.1.ne'
  rw [zero_div] at X
  constructor
  · apply X.congr';filter_upwards with n
    change A n/S n/(s n/S n)=A n/s n
    rw [div_div_div_cancel_right₀ (s0 n).ne']
  · apply Y.congr'
    filter_upwards [actual_side_feasible d U] with n feas
    have H:=paired_pad_center (M n) (temperature_pos n) (2*N n) (r n)
    change targetArea (M n) (d n)=(d n:ℝ)^2+2*chargeMean 1 (fun i:Fin (2*N n)=>geomSuccess (q n) i.val)+A n at H
    change (-(((n:ℝ)-targetArea (M n) (d n))/S n)-A n/S n)/(s n/S n)=diff n/s n
    rw [←neg_div,←sub_div,div_div_div_cancel_right₀ (s0 n).ne',H]
    unfold diff integerSurplus;rw [Nat.cast_sub feas,Nat.cast_pow];ring

#print axioms optional_cell_center
end KiwiLean.R007.SideCLT
