import KiwiLean.R033.LocalCoupledContact
import KiwiLean.R033.PhysicalDriftSecondSign
/-! True shifted iid compact-prefix anti-contact under the actual negative
Gaussian sign only. This includes atomic, nonsymmetric original laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem negative_original_prefix_price (F:FBM.{0} (1/2)):
    ∃k:ℕ,∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    Measurable (ordinaryPhysicalStream F)→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
       ∀h:ℕ,2≤h→∀m:ℕ,0<m→m≤h→∀(S:Set ℝ),S.Nonempty→IsCompact S→
       (∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀b:ℝ→ℝ,Continuous b→(∀x∈S,0≤b x)→
       ∀E:Set (Fin m→ℝ),MeasurableSet E→
       let A:=physicalSecondSign F h S b
       let g:=fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val
       (W.real (A∩g ⁻¹' E)/W.real A)^2≤3^k*(m:ℝ)^k*W.real (g ⁻¹' E):=by
  obtain ⟨k,K⟩:=coupled_original_prefix_price F
  refine ⟨k,?_⟩
  intro W wp rawMeas blk no h wh m mp mh S ne sc band b cb hb E me
  let g:=fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val
  let G:=g ⁻¹' E
  have mg:Measurable g:=Measurable.of_eval fun j=>(measurable_pi_apply j.val).comp rawMeas
  have mG:MeasurableSet G:=mg me
  let f:=G.indicator (fun _:DyadicWorld F=>(1:ℝ))
  have I:Integrable f W:=(integrable_const 1).indicator mG
  have V(A:Set (DyadicWorld F)):(∫z in A,f z ∂W)=W.real (A∩G):=by
    rw [setIntegral_indicator mG];simp
  have P(n:ℕ):=((K W blk no h wh m mp mh S ne band (fun _=>n) b continuous_const cb
      (fun _ _=>Nat.cast_nonneg n) hb E me))
  have p:=physical_second_square F W h S sc ne cb f I
      (show 0≤(3:ℝ)^k*(m:ℝ)^k*W.real G by positivity) (fun n=>by rw [V];exact P n)
  rw [V] at p
  exact p

theorem shifted_law_nonconstant (ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)(μ:ℝ):
    ∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν.map (fun x=>μ+x)] fun _=>c):=by
  intro c e
  have me:Measurable (fun x:ℝ=>μ+x):=measurable_const.add measurable_id
  have H:∀ᵐ x ∂ν,μ+x=c:=(ae_map_iff me.aemeasurable (p:=fun x=>x=c) (measurableSet_singleton c)).mp e
  apply unit_centered_nonconstant ν H0 H2 (c-μ)
  filter_upwards [H] with x hx;linarith

theorem shifted_contact_ordinary {Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](X:Y→ℕ→ℝ)
    (raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)(μ:ℝ)
    (I:Set ℝ)(hI:IsCompact I){d r s:ℝ}(d0:0<d)(dr:d≤r)(r1:r<1)
    (rng:∀x∈I,d≤|x| ∧ |x|≤r)(s0:0≤s)(s1:s<1)(c:ℕ):
    Tendsto (fun n:ℕ=>(n:ℝ)^c*W.real ((fun (y:Y)(j:Fin n)=>μ+X y j.val) ⁻¹' kacNear n I (s^n))) atTop (𝓝 0):=by
  let ρ:=ν.map (fun x:ℝ=>μ+x)
  have M:Measurable (fun x:ℝ=>μ+x):=measurable_const.add measurable_id
  let _ :IsProbabilityMeasure ρ:=⟨by dsimp only [ρ];rw [Measure.map_apply M MeasurableSet.univ];simp⟩
  let Z:=fun (y:Y)(i:ℕ)=>μ+X y i
  have ev(i:ℕ):MeasurePreserving (fun y=>X y i) W ν:=
    (measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i).comp raw
  have ind:iIndepFun (fun (i:ℕ)(y:Y)=>X y i) W:=by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i=>(ev i).measurable)).2
    rw [show (fun y i=>X y i)=X by rfl,raw.map_eq]
    congr 1;funext i;exact (ev i).map_eq.symm
  have zind:iIndepFun (fun (i:ℕ)(y:Y)=>Z y i) W:=ind.comp (fun _ x=>μ+x) (fun _=>M)
  have zlaw(i:ℕ):MeasurePreserving (fun y=>Z y i) W ρ:=(show MeasurePreserving (fun x:ℝ=>μ+x) ν ρ from ⟨M,rfl⟩).comp (ev i)
  have zr:MeasurePreserving Z W (Measure.infinitePi (fun _:ℕ=>ρ)):=by
    refine ⟨Measurable.of_eval fun i=>(zlaw i).measurable,?_⟩
    rw [show Z=(fun y i=>Z y i) by rfl,zind.map_fun_eq_infinitePi_map (fun i=>(zlaw i).measurable)]
    congr 1;funext i;exact (zlaw i).map_eq
  exact packed_kac_contact_decay W ρ Z zr (shifted_law_nonconstant ν H0 H2 μ) I hI d0 dr r1 rng s0 s1 c

#print axioms negative_original_prefix_price
#print axioms shifted_contact_ordinary
end KiwiLean.R033
