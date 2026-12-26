import KiwiLean.R033.SignedRowPosterior
import KiwiLean.R033.PhysicalDriftSecondSign
import KiwiLean.R033.PhysicalDriftDyadic
/-! True original raw row observations after keeping just one actual
Gaussian reference sign. No assumption of independence after retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_negative_channel_signed_row_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x ∂ν)=0→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀{s:ℝ},s^2=1→∀h:ℕ,2≤h→∀j:Fin (prefixCover h),∀S:Set ℝ,S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a:ℝ→ℝ,Continuous a→(∀t∈S,0≤a t)→
    let A:=physicalSecondSign F h S a
    let f:=fun z:DyadicWorld F=>physicalRowRun F s j.val (z j.val)
    MemLp f 2 W ∧ ((∫z in A,f z ∂W)/W.real A)^2≤C*((2^j.val*2:ℕ):ℝ):=by
  obtain ⟨C,c0,T⟩:=physical_row_posterior F
  refine ⟨C,c0,?_⟩
  intro W wp ν vp V H0 H2 raw blk no s sg h wh j S ne sc band a ca na
  let f:=fun z:DyadicWorld F=>physicalRowRun F s j.val (z j.val)
  have M(n:ℕ):=T W ν V H0 H2 raw blk no (s:=s) sg h wh j S ne band (fun _=>n) a continuous_const ca (fun _ _=>Nat.cast_nonneg n) na
  have L:MemLp f 2 W:=(M 0).1
  have p:=physical_second_square F W h S sc ne ca f (L.integrable (by norm_num))
    (show 0≤C*((2^j.val*2:ℕ):ℝ) by positivity) (fun n=>(M n).2)
  exact ⟨L,p⟩

#print axioms physical_negative_channel_signed_row_posterior
end KiwiLean.R033
