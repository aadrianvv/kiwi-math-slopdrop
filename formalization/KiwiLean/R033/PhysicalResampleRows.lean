import KiwiLean.R033.RowResamplingBudget
import KiwiLean.R033.SignedRowPosterior
/-! Actual centered iid coefficient words, including non-symmetric laws
with atoms, satisfy the row replacement estimate on their own coupled
two-sign Gaussian rare-event probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def physicalResampleBill (F:FBM (1/2))(s:ℝ)(J N:ℕ)(z:DyadicWorld F):ℝ:=
   resampleRowBill J N (fun i=>physicalRowRun F s i (z i))

theorem physicalResampleBill_meas (F:FBM (1/2))(s:ℝ)(J N:ℕ):Measurable (physicalResampleBill F s J N):=
  rowBill_meas _ (fun i=>(physicalRowRun_meas F s i).comp (measurable_pi_apply i)) J N
theorem physicalResampleBill_nonneg (F:FBM (1/2))(s:ℝ)(J N:ℕ)(z:DyadicWorld F):0≤physicalResampleBill F s J N z:=
  rowBill_nonneg _ _ (fun _=>runAbs_nonneg _ _)

theorem physical_resample_row_bill (F:FBM.{0} (1/2)):
    ∃C:ℝ,0≤C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x ∂ν)=0→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀{s:ℝ},s^2=1→∀h:ℕ,2≤h→∀J:ℕ,J≤prefixCover h→∀S:Set ℝ,S.Nonempty→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a b:ℝ→ℝ,Continuous a→Continuous b→(∀t∈S,0≤a t)→(∀t∈S,0≤b t)→
    let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
    let g:=physicalResampleBill F s J (prefixCover h)
    Integrable g W ∧ (∫z in A,g z ∂W)/W.real A≤C*((sqrt 2)⁻¹)^J:=by
  obtain ⟨D,d0,rows⟩:=physical_row_posterior F
  obtain ⟨C,c0,sum⟩:=rowBill_decay d0.le
  refine ⟨C,c0,?_⟩
  intro W _ ν _ H H0 H2 raw ind mp s sg h wh J jn S ne band a b ac bc ap bp
  let f:=fun (i:ℕ)(z:DyadicWorld F)=>physicalRowRun F s i (z i)
  have P(j:ℕ)(hj:j<prefixCover h):=rows W ν H H0 H2 raw ind mp sg h wh ⟨j,hj⟩ S ne band a b ac bc ap bp
  apply sum W _ f J _ jn (fun i hi=>((P i hi).1).integrable (by norm_num))
  intro i hi
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_comm (2:ℝ) ((2:ℝ)^i)] using (P i hi).2
#print axioms physical_resample_row_bill
end KiwiLean.R033
