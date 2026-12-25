import KiwiLean.R033.OriginalPosteriorRate
import KiwiLean.R033.PosteriorBudgetSum
/-! The normalized uniform error budget on the *true* single-ended original
iid stream tends to zero under both long-time sign constraints. The result
is uniform in all locations of the observed times and all continuous
nonnegative barriers. In particular it applies when the conditioning event
itself has asymptotically vanishing probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem true_right_posterior (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)) ∧
       (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       (∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i)) ∧
       (∀h:ℕ,Integrable (normalizedRightBudget F h) W) ∧
       Tendsto (fun n:ℕ=>C/(((prefixCover (2*(n/4))-1:ℕ):ℝ)+1)^(γ/2)) atTop (𝓝 0) ∧
       ∀h:ℕ,2≤h→∀S:Set ℝ,S.Nonempty→(∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀k l:ℝ→ℝ,Continuous k→Continuous l→(∀x∈S,0≤k x)→(∀x∈S,0≤l x)→
       let A:=physicalSignedEvent F h S k l
       ((∫z in A,normalizedRightBudget F h z ∂W)/W.real A)≤C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2):=by
  obtain ⟨B,b0,W,wp,raw,allord,g,I,J⟩:=original_posterior_rate F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  obtain ⟨C,c0,int,clock,cost⟩:=aggregate_posterior_budgets F W hg b0 I
  exact ⟨C,c0,W,wp,raw,allord,g,int,clock,
    fun h wh S ne band k l ck cl hk hl=>cost h _ (fun j=>J h wh j S ne band k l ck cl hk hl)⟩
#print axioms true_right_posterior
end KiwiLean.R033
