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

theorem physical_single_row_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x ∂ν)=0→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀h:ℕ,2≤h→∀j:Fin (prefixCover h),∀S:Set ℝ,S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a:ℝ→ℝ,Continuous a→(∀t∈S,0≤a t)→
    let A:=physicalSecondSign F h S a
    let f:=fun z:DyadicWorld F=>driftRow (ordinaryPhysicalStream F z) j.val
    MemLp f 2 W ∧ ((∫z in A,f z ∂W)/W.real A)^2≤C*((2^j.val*2:ℕ):ℝ):=by
  obtain ⟨C,c0,T⟩:=physical_row_posterior F
  refine ⟨C,c0,?_⟩
  intro W wp ν vp V H0 H2 raw blk no h wh j S ne sc band a ca na
  let f:=fun z:DyadicWorld F=>physicalRowRun F 1 j.val (z j.val)
  have Eq:f=(fun z:DyadicWorld F=>driftRow (ordinaryPhysicalStream F z) j.val):=by
    funext z
    change physicalRowRun F 1 j.val (z j.val)=_
    rw [physicalRowRun_eq]
    unfold signedRowRun driftRow
    simp only [one_pow,one_mul]
  have M(n:ℕ):=T W ν V H0 H2 raw blk no (s:=1) (by norm_num) h wh j S ne band (fun _=>n) a continuous_const ca (fun _ _=>Nat.cast_nonneg n) na
  have L:MemLp f 2 W:=(M 0).1
  have p:=physical_second_square F W h S sc ne ca f (L.integrable (by norm_num))
    (show 0≤C*((2^j.val*2:ℕ):ℝ) by positivity) (fun n=>(M n).2)
  rw [←Eq]
  exact ⟨L,p⟩

theorem physical_one_sign_positive_drift (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x ∂ν)=0→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀h:ℕ,2≤h→∀S:Set ℝ,S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a:ℝ→ℝ,Continuous a→(∀t∈S,0≤a t)→
    ∀J n:ℕ,J≤prefixCover h→2^J≤n→n≤h→∀μ:ℝ,0<μ→
    let A:=physicalSecondSign F h S a
    W.real (A∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
      (kac n (fun j=>μ+ordinaryPhysicalStream F z j)).eval x≤0})/W.real A≤
      C/μ*((sqrt 2)⁻¹)^J:=by
  obtain ⟨D,d0,T⟩:=physical_single_row_posterior F
  let B:=sqrt D*sqrt 2/(sqrt 2-1)+sqrt D*sqrt 2/(1-(sqrt 2)⁻¹)
  have s0:0<sqrt 2-1:=sub_pos.mpr Real.one_lt_sqrt_two
  have t0:0<1-(sqrt 2)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  have Bp:0<B:=by dsimp only [B];positivity
  refine ⟨8*B,by positivity,?_⟩
  intro W wp ν vp V H0 H2 raw blk no h wh S ne sc band a ca na J n Jc Jn nh μ mp
  let A:=physicalSecondSign F h S a
  let u:=ordinaryPhysicalStream F
  have M(i:ℕ)(hi:i<prefixCover h):=T W ν V H0 H2 raw blk no h wh ⟨i,hi⟩ S ne sc band a ca na
  have P:=conditional_positive_drift_dyadic W (physical_second_sign_meas F h S sc ne ca) u J (prefixCover h) n Jc Jn
    (nh.trans (prefixCover_large h)) d0.le mp
    (fun i hi=>(M i hi).1.integrable (by norm_num))
    (fun i hi=>by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (2:ℝ)] using (M i hi).2)
  change _≤(8*B)/μ*((sqrt 2)⁻¹)^J
  exact P.trans_eq (by dsimp only [B];ring)

#print axioms physical_one_sign_positive_drift
end KiwiLean.R033
