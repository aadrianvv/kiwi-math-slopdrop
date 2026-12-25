import KiwiLean.R033.ObservedMarkedMoment
import KiwiLean.R033.SingleSiteRead
/-! Arbitrary Borel observables of a genuine individual Kac coefficient:
under both rare sign constraints the first moment is dominated uniformly
in its index by its ordinary L² norm. This includes atoms exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem site_observation_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀ψ:ℝ→ℝ,Measurable ψ→(∀x,0≤ψ x)→MemLp ψ 2 ν→
    ∀h:ℕ,2≤h→∀j:ℕ,j<h→∀S:Set ℝ,S.Nonempty→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀a b:ℝ→ℝ,Continuous a→Continuous b→(∀t∈S,0≤a t)→(∀t∈S,0≤b t)→
    let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
    ((∫z in A,ψ (ordinaryPhysicalStream F z j) ∂W)/W.real A)^2≤(∫x,(ψ x)^2 ∂ν)*C:=by
  obtain ⟨D,d0,price⟩:=observed_marked_moment F
  refine ⟨D,d0,?_⟩
  intro W wp ν vp raw indep noise ψ mψ non L h wh j jh S ne band a b ca cb na nb
  let v:=dyadSiteEquiv.symm j
  let i:Fin (prefixCover h):=⟨v.1,site_index_lt (jh.trans_le (prefixCover_large h))⟩
  let e:=fun (i:ℕ)(z:DyadicWorld F)=>(z i).1
  let r:=fun (l:ℕ)(x:SignBlock F (2^l))=>ψ (rawRowObs F l x v.2.val)
  let f:=fun (l:ℕ)(z:DyadicWorld F)=>r l (z l)
  have mr(l:ℕ):Measurable (r l):=mψ.comp ((measurable_pi_apply v.2.val).comp (rawRowObs_meas F l))
  have mf(l:ℕ):Measurable (f l):=(mr l).comp (measurable_pi_apply l)
  have ind:iIndepFun (fun (l:ℕ)(z:DyadicWorld F)=>(e l z,f l z)) W:=
    indep.comp (fun (l:ℕ)(x:SignBlock F (2^l))=>(x.1,r l x)) (fun l=>measurable_fst.prodMk (mr l))
  have eq(y:DyadicWorld F):f i.val y=ψ (ordinaryPhysicalStream F y j):=congrArg ψ (single_site_read F y j)
  have P:MeasurePreserving (fun z=>ordinaryPhysicalStream F z j) W ν:=(measurePreserving_eval_infinitePi (fun _:ℕ=>ν) j).comp raw
  have mem:MemLp (f i.val) 2 W:=by
    rw [show f i.val=(fun z=>ψ (ordinaryPhysicalStream F z j)) from funext eq]
    exact P.hasLaw.memLp_comp L
  have B:=price W e f noise mf ind h wh i S ne band a b ca cb na nb (fun z=>non _) mem
  have mass:(∫z,(f i.val z)^2 ∂W)=∫x,(ψ x)^2 ∂ν:=by
    simp only [eq]
    exact P.hasLaw.integral_comp (f:=fun x:ℝ=>(ψ x)^2) (mψ.pow_const 2).aestronglyMeasurable
  dsimp only at B
  rw [mass] at B
  simpa only [eq] using B
#print axioms site_observation_posterior
end KiwiLean.R033
