import KiwiLean.R033.PhysicalBudgetPath
import KiwiLean.R033.PosteriorBudgetSum
import KiwiLean.R033.PhysicalEventRegular
import KiwiLean.R033.ThreeObservationSum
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

theorem coupled_whole_right (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    (good:∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i))
    {γ B:ℝ}(hg:0<γ)(b0:0<B)(I:∀i:ℕ,Integrable (fun z:DyadicWorld F=>physicalMark F (2^i) (z i)^2) W ∧
       (∫z,physicalMark F (2^i) (z i)^2 ∂W)≤B/((i:ℝ)+1)^γ):
    ∃C:ℝ,0<C ∧
       Tendsto (fun n:ℕ=>C/(((prefixCover (2*(n/4))-1:ℕ):ℝ)+1)^(γ/2)) atTop (𝓝 0) ∧
       (∀(n:ℕ)(K:ℝ),Integrable (wholeRightError F n K) (Measure.pi (fun _:Fin 3=>W))) ∧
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
  obtain ⟨D,d0,mi,row⟩:=priced_physical_rows F W blk no b0 I
  obtain ⟨C,c0,Ib,clock,allprice⟩:=aggregate_posterior_budgets F W hg d0 mi
  have price(h:ℕ)(hh:2≤h)(S:Set ℝ)(ne:S.Nonempty)(sb:∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)
       (k l:ℝ→ℝ)(ck:Continuous k)(cl:Continuous l)(pk:∀x∈S,0≤k x)(pl:∀x∈S,0≤l x):=
    allprice h (physicalSignedEvent F h S k l) (fun j=>row h hh j S ne sb k l ck cl pk pl)
  let V:=Measure.pi fun _:Fin 3=>W
  have P(i:Fin 3):MeasurePreserving (fun z:Fin 3→DyadicWorld F=>z i) V W:=measurePreserving_eval _ i
  have full:∀ᵐ z ∂V,∀i:Fin 3,∀j,fullPrimitiveMatch F (2^j) (z i j):=
    ae_all_iff.2 (fun i=>(P i).quasiMeasurePreserving.ae good)
  refine ⟨C,c0,clock,?_,?_,?_⟩
  · intro n K
    let h:=2*(n/4)
    obtain ⟨_,mI,_⟩:=physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n ((h:ℝ)+2)
    exact ((((P 0).hasLaw.integrable_comp (Ib h)).add ((P 1).hasLaw.integrable_comp (Ib h))).const_mul (1+K)).add
       ((P 2).hasLaw.integrable_comp mI)
  · filter_upwards [full] with z gz
    intro n hn K w w0 wK rev sg;exact whole_right_sample_error F hn z gz w0 wK rev sg
  · intro n hn n4 K k0
    dsimp only
    intro S T ne te sb tb l₁ l₂ r₁ r₂ c₁ c₂ d₁ d₂ p₁ p₂ q₁ q₂
    let h:=2*(n/4)
    let R:ℝ:=(h:ℝ)+2
    let L:=physicalSignedEvent F h S l₁ l₂
    let U:=physicalSignedEvent F h T r₁ r₂
    let E:=endsEvent L U
    let f:=normalizedRightBudget F h
    let m:=fun z=>middleMark n R (ordinaryPhysicalStream F z)
    let a:=C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2)
    let b:=3*(∫x,|x| ∂ν)/sqrt R
    have hh:2≤h:=by dsimp only [h];omega
    have am:0≤a:=div_nonneg c0.le (rpow_nonneg (by positivity) _)
    have m1:0≤∫x,|x| ∂ν:=integral_nonneg (fun _=>abs_nonneg _)
    have bm:0≤b:=div_nonneg (mul_nonneg (by norm_num) m1) (sqrt_nonneg _)
    obtain ⟨mm,mI,mE⟩:=physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n R
    have cap:(∫x,m x ∂W)≤b:=by
      rw [mE]
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ m1
      have c:(middleSlots n).card≤3:=by rcases middle_slots_size hn with a|a <;>omega
      exact_mod_cast c
    have hL:=physical_signed_meas F h S ne c₁ c₂
    have hU:=physical_signed_meas F h T te d₁ d₂
    exact (three_observation_sum W f m (Ib h) mI (normalized_budget_meas F h) mm K).2 L U hL hU k0 a b am bm
      (price h hh S ne sb l₁ l₂ c₁ c₂ p₁ p₂) (price h hh T te tb r₁ r₂ d₁ d₂ q₁ q₂) cap
#print axioms coupled_whole_right
end KiwiLean.R033
