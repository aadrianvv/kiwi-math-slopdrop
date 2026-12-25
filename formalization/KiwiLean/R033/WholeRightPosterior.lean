import KiwiLean.R033.CoupledWholeRight
import KiwiLean.R033.OrdinaryPhysicalKac
import KiwiLean.R033.PhysicalEventRegular
import KiwiLean.R033.ThreeReplicaPosterior
import KiwiLean.R033.PhysicalMiddleMean
/-! Genuine finite-polynomial compact-right boundary approximation under
all four simultaneous Gaussian sign constraints on the *original* coupling.
Non-Gaussian coefficients, atoms at individual coefficients, the finite
middle word, the reverse polynomial, and frequency zero are all retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem whole_right_posterior (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       (∀ᵐ z ∂Measure.pi (fun _:Fin 3=>W),∀n:ℕ,Even n→∀(K w:ℝ),0≤w→w≤K→∀rev sg:Bool,
          |wholeRightTarget F n z rev sg w|≤wholeRightError F n K z) ∧
       ∀(n:ℕ),Even n→4≤n→∀K:ℝ,0≤K→
       let h:=2*(n/4)
       let R:ℝ:=(h:ℝ)+2
       ∀(S T:Set ℝ),S.Nonempty→T.Nonempty→(∀x∈S,2≤exp x ∧ exp x≤R)→(∀x∈T,2≤exp x ∧ exp x≤R)→
       ∀(l₁ l₂ r₁ r₂:ℝ→ℝ),Continuous l₁→Continuous l₂→Continuous r₁→Continuous r₂→
       (∀x∈S,0≤l₁ x)→(∀x∈S,0≤l₂ x)→(∀x∈T,0≤r₁ x)→(∀x∈T,0≤r₂ x)→
       let E:=endsEvent (physicalSignedEvent F h S l₁ l₂) (physicalSignedEvent F h T r₁ r₂)
       let V:=Measure.pi fun _:Fin 3=>W
       (∫z in E,wholeRightError F n K z ∂V)/V.real E≤
         2*(1+K)*(C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2))+3*(∫x,|x| ∂ν)/sqrt R:=by
  obtain ⟨B,b0,W,wp,blk,raw,ord,no,I,good⟩:=raw_physical_Kac_family F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  obtain ⟨C,c0,_clock,_integrable,path,rate⟩:=coupled_whole_right F ν H W raw blk no good hg b0 I
  exact ⟨C,c0,W,wp,ord,path,rate⟩
#print axioms whole_right_posterior
end KiwiLean.R033
