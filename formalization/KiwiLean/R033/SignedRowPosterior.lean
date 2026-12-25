import KiwiLean.R033.SignedRowDoob
import KiwiLean.R033.RawPrefixObservables
import KiwiLean.R033.ObservedMarkedMoment
/-! The maximum over every signed raw partial sum on any monitored
dyadic row has conditional mean O(sqrt(row length)), uniformly even
on the genuine two-sign rare event. This uses the iid raw marginal
before conditioning and never assumes independence afterwards. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def physicalRowRun (F:FBM (1/2))(s:ℝ)(i:ℕ)(z:SignBlock F (2^i)):ℝ:=
  runAbs (fun j=>s^j*rawRowObs F i z j) (2^i*2)
theorem physicalRowRun_meas (F:FBM (1/2))(s:ℝ)(i:ℕ):Measurable (physicalRowRun F s i):=
  (runAbs_meas _).comp (Measurable.of_eval (fun j=>measurable_const.mul ((measurable_pi_apply j).comp (rawRowObs_meas F i))))
theorem physicalRowRun_eq (F:FBM (1/2))(s:ℝ)(i:ℕ)(z:DyadicWorld F):
    physicalRowRun F s i (z i)=signedRowRun s (firstDyadSite i) (2^i*2) (ordinaryPhysicalStream F z):=by
  apply runAbs_data;intro j hj
  rw [raw_dyad_site F z i (⟨j,hj⟩:Fin (2^i*2))]
  change s^j*(if h:j<2^i*2 then _ else 0)=_
  rw [dite_eq_left hj]
  rfl
theorem physical_row_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x ∂ν)=0→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀{s:ℝ},s^2=1→∀h:ℕ,2≤h→∀j:Fin (prefixCover h),∀S:Set ℝ,S.Nonempty→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a b:ℝ→ℝ,Continuous a→Continuous b→(∀t∈S,0≤a t)→(∀t∈S,0≤b t)→
    let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
    let f:=fun z:DyadicWorld F=>physicalRowRun F s j.val (z j.val)
    MemLp f 2 W ∧
       ((∫z in A,f z ∂W)/W.real A)^2≤C*((2^j.val*2:ℕ):ℝ):=by
  obtain ⟨D,d0,price⟩:=observed_marked_moment F
  refine ⟨4*D,mul_pos (by norm_num) d0,?_⟩
  intro W wp ν vp H H0 H2 raw blk no s sg h wh j S ne band a b ca cb na nb
  let e:=fun (i:ℕ)(z:DyadicWorld F)=>(z i).1
  let f:=fun (i:ℕ)(z:DyadicWorld F)=>physicalRowRun F s i (z i)
  have mf(i:ℕ):Measurable (f i):=(physicalRowRun_meas F s i).comp (measurable_pi_apply i)
  have ind:iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>(e i z,f i z)) W:=
    blk.comp (fun (i:ℕ)(z:SignBlock F (2^i))=>(z.1,physicalRowRun F s i z))
       (fun i=>measurable_fst.prodMk (physicalRowRun_meas F s i))
  let T:=signedRowRun s (firstDyadSite j.val) (2^j.val*2)
  have eq:f j.val=T∘ordinaryPhysicalStream F:=funext (physicalRowRun_eq F s j.val)
  obtain ⟨mem,M⟩:=iid_signed_row_L2 ν H H0 H2 sg (firstDyadSite j.val) (2^j.val*2)
  have L:MemLp (f j.val) 2 W:=by
    rw [eq];exact mem.comp_measurePreserving raw
  have sq:(∫z,(f j.val z)^2 ∂W)≤4*((2^j.val*2:ℕ):ℝ):=by
    rw [eq]
    exact (raw.hasLaw.integral_comp (f:=fun x=>(T x)^2) ((signedRowRun_meas ..).pow_const 2).aestronglyMeasurable).trans_le M
  have P:=price W e f no mf ind h wh j S ne band a b ca cb na nb
     (fun z=>runAbs_nonneg _ _) L
  dsimp only at P ⊢
  refine ⟨L,P.trans ?_⟩
  exact ((mul_le_mul_of_nonneg_right sq d0.le).trans_eq (by ring))
#print axioms physical_row_posterior
end KiwiLean.R033
