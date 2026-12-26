import KiwiLean.R404.Dec26PhysicalArmFees
import KiwiLean.R404.Dec26PhysicalBoundedEditCharge
import KiwiLean.R404.Dec26TrueParentPortPrice
import KiwiLean.R404.Dec26TrueMixedRecovery
/-! Genuine ordinary critical coupling to a finite white raw-lattice
simulator for the entire original signed panel, from one balanced
four-arm upper bound. No assumption of any crossing probability limit,
a conditional law, or separate point/port/rail prices. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory ArmMenger Filter GPSPlane.Cutoff.Moment.Seam KiwiLean.R398.Arm
open scoped Classical Topology
noncomputable section

theorem genuine_moving_corner_price (c:ℕ→Site):
    Tendsto (fun n=>(siteLaw critical).real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0):=by
  obtain ⟨ξ,C,xp,_,arm⟩:=critical_boxArm_power
  have high:Tendsto (fun n:ℕ=>n-1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (N+1)] with n large
    omega
  have div:Tendsto (fun n:ℕ=>(20:ℝ)/(n-1:ℕ)) atTop (𝓝 0):=by
    have inverse:=tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp high)
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using inverse.const_mul (20:ℝ)
  have cost:Tendsto (fun n:ℕ=>C*((20:ℝ)/(n-1:ℕ))^ξ) atTop (𝓝 0):=by
    simpa only [Real.zero_rpow xp.ne',mul_zero] using (div.rpow_const (p:=ξ) (Or.inr xp.le)).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _=>measureReal_nonneg)) _ cost
  filter_upwards [eventually_ge_atTop (21:ℕ)] with n big
  exact (measureReal_mono (μ:=siteLaw critical)
     (s₂:=BoxArm (c n) 20 (n-1)∪BoxArmBlack (c n) 20 (n-1)) (fun _ a=>Or.inl a)).trans
       (arm _ _ _ (by decide) (by omega))


theorem ordinary_all_white_coupling {I:Type}[Fintype I](U:I→WhitePattern)(b:I→Bool)
    {K:ℝ}(kp:0≤K)(shell:∀c:Site,∀u v:ℕ,1≤u→u≤v→
      (siteLaw critical).real {ω|shellArms 2 ω c u v}≤K*((u:ℝ)/v)^(5/4:ℝ))
    {δ:ℝ}(pos:0<δ):
    Nonempty (WhitePanelSimulator (siteLaw critical) (fun i=>(U i).actual (b i)) δ):=by
  obtain ⟨C,ξ,cp,xp,four,one⟩:=physical_prices_from_balanced_upper shell
  apply actual_mixed_recovery U b (siteLaw critical) genuine_moving_corner_price _ pos
  intro i _
  let T:=U i
  have valid (P:Rect)(hl:fullLine P):validRect P:=by unfold fullLine at hl;unfold validRect;omega
  have vp:=valid _ T.lengths.1
  have vq:=valid _ T.lengths.2
  have aperture:=original_parent_from_port_price vp vq T.inside.1 T.inside.2 T.disjoint
    (fun w _ hp=>uniform_physical_edit_price w hp)
  intro ε ep
  exact original_white_approximation T.proper.1 T.proper.2 vp vq T.inside.1 T.inside.2 T.disjoint
      kp cp xp four one aperture ep

#print axioms genuine_moving_corner_price
#print axioms ordinary_all_white_coupling
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
