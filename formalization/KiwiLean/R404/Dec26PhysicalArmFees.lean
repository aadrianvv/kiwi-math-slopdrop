import KiwiLean.R404.Dec26TrueReadPrices
import KiwiLean.R404.Dec26TrueUniformFamily
import KiwiLean.R404.Dec26RegularOriginalFour
import KiwiLean.R398.CardyBoxPower
/-! Genuine ordinary critical arm prices for the physical perturbation
modulus. Balanced shell arms are the only explicit sharp stochastic
input: ports are treated separately by the native rectangle RSW proof. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory ArmMenger Filter GPSPlane.Cutoff.Moment.Seam KiwiLean.R398.Arm
open scoped Classical Topology
noncomputable section

private theorem charged_scales {n t:ℕ}(np:2≤n)(tp:2≤t):
    n+2≤n*t^8-1 ∧ 20≤n+(n*t^8-1+2) ∧ n+(n*t^8-1+2)≤n*t^9:=by
  have huge:2^8≤t^8:=Nat.pow_le_pow_left tp _
  have mg:=Nat.mul_le_mul np huge
  have tight:=chart_scale_geometry np tp
  dsimp only at tight
  have low:3≤t^8:=by norm_num at huge;omega
  have multiply:=Nat.mul_le_mul_left n low
  obtain ⟨_,_,_,_,_,cover,_⟩:=tight
  norm_num at mg
  omega

theorem physical_prices_from_balanced_upper {K:ℝ}
    (shell:∀c:Site,∀u v:ℕ,1≤u→u≤v→
      (siteLaw critical).real {ω|shellArms 2 ω c u v}≤K*((u:ℝ)/v)^(5/4:ℝ)):
    ∃C ξ:ℝ,0≤C ∧ 0<ξ ∧
    (∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (gateLoss c n (n*t^8-1))≤K*regularRatio n t^(5/4:ℝ)) ∧
    (∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (cornerLoss c (n+(n*t^8-1+2)) (n*t^9))≤C*cornerRatio n t^ξ):=by
  obtain ⟨ξ,C,xp,cp,arm⟩:=critical_boxArm_power
  refine ⟨C,ξ,cp.le,xp,?_,?_⟩
  · intro c n t np tp
    have sc:=(charged_scales np tp).1
    apply (measureReal_mono (μ:=siteLaw critical)
      (s₂:={ω|shellArms 2 ω c (n+2) (n*t^8-1)}) (fun ω ob=>regular_obstruction_four ω c n _ sc ob)).trans
    exact shell _ _ _ (by omega) sc
  intro c n t np tp
  obtain ⟨_,tiny,far⟩:=charged_scales np tp
  apply (measureReal_mono (μ:=siteLaw critical) (s₂:=BoxArm c (n+(n*t^8-1+2)) (n*t^9) ∪
    BoxArmBlack c (n+(n*t^8-1+2)) (n*t^9)) (fun _ a=>Or.inl a)).trans
  exact arm _ _ _ tiny far

#print axioms physical_prices_from_balanced_upper
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
