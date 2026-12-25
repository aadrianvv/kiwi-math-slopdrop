import KiwiLean.R033.PhysicalNegativeResampleRows
import KiwiLean.R033.ThreeObservationSum
import KiwiLean.R033.PhysicalMiddleMean
/-! All old raw prefixes, in either of the two orderings, and the untouched
middle are jointly controlled on the *same* two actual negative Gaussian sign constraints.
The estimate is on the physical finite sample space, not on independent
posteriors chosen for the two polynomial orientations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def negativeWholeResampleBill (F:FBM (1/2))(s:ℝ)(n J:ℕ)(z:Fin 3→DyadicWorld F):ℝ:=
  let h:=2*(n/4)
  physicalResampleBill F s J (prefixCover h) (z 0)+physicalResampleBill F s J (prefixCover h) (z 1)+
    middleMark n (((h:ℝ)+1)^2) (ordinaryPhysicalStream F (z 2))

theorem physical_negative_resample_price (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (ind:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (mp:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)):
    ∃C:ℝ,0≤C ∧ ∀{s:ℝ},s^2=1→∀{n:ℕ},Even n→4≤n→∀J:ℕ,
    let h:=2*(n/4)
    J≤prefixCover h→∀S:Set ℝ,S.Nonempty→IsCompact S→(∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀k:ℝ→ℝ,Continuous k→(∀t∈S,0≤k t)→
    let V:=Measure.pi fun _:Fin 3=>W
    let A:=endsEvent (physicalSecondSign F h S k) (physicalSecondSign F h S k)
    Integrable (negativeWholeResampleBill F s n J) V ∧
     (∫z in A,negativeWholeResampleBill F s n J z ∂V)/V.real A≤
       2*C*((sqrt 2)⁻¹)^J+3*(∫x,|x| ∂ν)/((h:ℝ)+1):=by
  obtain ⟨C,c0,price⟩:=physical_negative_resample_row_bill F
  refine ⟨C,c0,?_⟩
  intro s sg n hn n4 J h jn S ne sc band k ck pk
  let R:ℝ:=(h:ℝ)+1
  let U:=physicalSecondSign F h S k
  let f:=physicalResampleBill F s J (prefixCover h)
  let m:=fun z=>middleMark n (R^2) (ordinaryPhysicalStream F z)
  have hh:2≤h:=by dsimp only [h];omega
  have r0:0<R:=by dsimp only [R];positivity
  have I:=price W ν H H0 H2 raw ind mp sg h hh J jn S ne sc band k ck pk
  obtain ⟨mm,mI,mE⟩:=physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n (R^2)
  have z0:0≤∫x,|x| ∂ν:=integral_nonneg (fun _=>abs_nonneg _)
  let a:=C*((sqrt 2)⁻¹)^J
  let b:=3*(∫x,|x| ∂ν)/R
  have am:0≤a:=by dsimp only [a];positivity
  have bm:0≤b:=div_nonneg (mul_nonneg (by norm_num) z0) r0.le
  have bound:(∫x,m x ∂W)≤b:=by
    rw [mE,Real.sqrt_sq r0.le]
    apply div_le_div_of_nonneg_right _ r0.le
    apply mul_le_mul_of_nonneg_right _ z0
    exact_mod_cast (show (middleSlots n).card≤3 by rcases middle_slots_size hn with c|c <;>omega)
  have Uₘ:=physical_second_sign_meas F h S sc ne ck
  have aggregate:=three_observation_sum W f m I.1 mI (physicalResampleBill_meas ..) mm 0
  have stat:=aggregate.2 U U Uₘ Uₘ le_rfl a b am bm I.2 I.2 bound
  dsimp only
  constructor
  · change Integrable (fun z:Fin 3→DyadicWorld F=>f (z 0)+f (z 1)+m (z 2)) (Measure.pi fun _:Fin 3=>W)
    simpa only [zero_add,add_zero,one_mul] using aggregate.1
  · change (∫z in endsEvent U U,(f (z 0)+f (z 1)+m (z 2)) ∂(Measure.pi fun _:Fin 3=>W))/(Measure.pi fun _:Fin 3=>W).real (endsEvent U U)≤_
    simpa only [add_zero,one_mul,mul_one,a,mul_assoc,b,R] using stat
#print axioms physical_negative_resample_price
end KiwiLean.R033
