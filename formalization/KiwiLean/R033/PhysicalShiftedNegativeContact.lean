import KiwiLean.R033.PhysicalShiftedContact
import KiwiLean.R033.OriginAtomMass
/-! Shift the actual original iid prefix, retaining only the genuinely
negative Gaussian reference channel. Both compact anti-contact and the
punctured positive-constant event vanish uniformly, even with atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem shifted_negative_contact (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)) (μ:ℝ):
       ∀(I:Set ℝ),IsCompact I→∀{d r s:ℝ},0<d→d≤r → r < 1 →(∀x∈I,d≤|x| ∧ |x|≤r)→
        0≤s→s<1→∀ε:ℝ,0<ε→∀ᶠ m:ℕ in atTop,∀h:ℕ,2≤h→m≤h→
       ∀S:Set ℝ,S.Nonempty→IsCompact S→(∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
       ∀b:ℝ→ℝ,Continuous b→(∀t∈S,0≤b t)→
       let A:=physicalSecondSign F h S b
       let g:=fun (z:DyadicWorld F)(j:Fin m)=>μ+ordinaryPhysicalStream F z j.val
       W.real (A∩g ⁻¹' kacNear m I (s^m))/W.real A<ε:=by
  obtain ⟨k,U⟩:=negative_original_prefix_price F
  have K:=U W raw.measurable blk no
  intro I hI d r s d0 dr r1 ran s0 s1 ε ep
  have lim:=shifted_contact_ordinary W ν (ordinaryPhysicalStream F) raw H0 H2 μ I hI d0 dr r1 ran s0 s1 k
  have Z: Tendsto (fun m:ℕ=>(3:ℝ)^k*(m:ℝ)^k*W.real ((fun (z:DyadicWorld F)(j:Fin m)=>μ+ordinaryPhysicalStream F z j.val) ⁻¹' kacNear m I (s^m))) atTop (𝓝 0):=by
    simpa only [mul_assoc,mul_zero] using ((tendsto_const_nhds (x:=(3:ℝ)^k)).mul lim)
  filter_upwards [Z.eventually_lt_const (sq_pos_of_pos ep),eventually_gt_atTop 0] with m small mp
  intro h wh mh S ne sc ranS b cb hb
  let shift:=fun (x:Fin m→ℝ)(j:Fin m)=>μ+x j
  have ms:Measurable shift:=Measurable.of_eval fun j=>measurable_const.add (measurable_pi_apply j)
  have P:=K h wh m mp mh S ne sc ranS b cb hb (shift ⁻¹' kacNear m I (s^m))
    (ms (kacNear_closed m I hI _).measurableSet)
  dsimp only [shift] at P ⊢
  change (W.real (physicalSecondSign F h S b ∩ (fun (z:DyadicWorld F)(j:Fin m)=>μ+ordinaryPhysicalStream F z j.val) ⁻¹' kacNear m I (s^m))/W.real (physicalSecondSign F h S b))^2 ≤ _ at P
  change _ ≤ (3:ℝ)^k*(m:ℝ)^k*W.real ((fun (z:DyadicWorld F)(j:Fin m)=>μ+ordinaryPhysicalStream F z j.val) ⁻¹' kacNear m I (s^m)) at P
  nlinarith only [P,small,ep]

theorem shifted_negative_origin_price (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    (μ:ℝ){ε:ℝ}(ep:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀h:ℕ,2≤h→∀(S:Set ℝ),S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀b:ℝ→ℝ,Continuous b→(∀t∈S,0≤b t)→
    let A:=physicalSecondSign F h S b
    W.real (A∩{z|μ+ordinaryPhysicalStream F z 0∈Ioc 0 δ})/W.real A<ε:=by
  obtain ⟨k,K⟩:=negative_original_prefix_price F
  let ρ:=ν.map (fun x:ℝ=>μ+x)
  have M:Measurable (fun x:ℝ=>μ+x):=measurable_const.add measurable_id
  let _ :IsProbabilityMeasure ρ:=⟨by dsimp only [ρ];rw [Measure.map_apply M MeasurableSet.univ];simp⟩
  have g:MeasurePreserving (fun z=>μ+ordinaryPhysicalStream F z 0) W ρ:=
    (show MeasurePreserving (fun x:ℝ=>μ+x) ν ρ from ⟨M,rfl⟩).comp
    ((measurePreserving_eval_infinitePi (fun _:ℕ=>ν) 0).comp raw)
  let d:=fun n:ℕ=>1/((n:ℝ)+1)
  have L:Tendsto (fun n=>(3:ℝ)^k*ρ.real (Ioc 0 (d n))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(3:ℝ)^k)).mul (tiny_positive_atom_free ρ)
  obtain ⟨n,hn⟩:∃n,(3:ℝ)^k*ρ.real (Ioc 0 (d n))<ε^2:=(L.eventually_lt_const (sq_pos_of_pos ep)).exists
  refine ⟨d n,by dsimp only [d];positivity,?_⟩
  intro h wh S ne sc band b cb hb
  let G:=(fun x:Fin 1→ℝ=>μ+x 0) ⁻¹' Ioc 0 (d n)
  have q:MeasurableSet G:=(measurable_const.add (measurable_pi_apply (0:Fin 1))) measurableSet_Ioc
  have T:=K W raw.measurable blk no h wh 1 (by decide) (by omega) S ne sc band b cb hb G q
  have e:W.real {z|μ+ordinaryPhysicalStream F z 0∈Ioc 0 (d n)}=ρ.real (Ioc 0 (d n)):=
    congrArg ENNReal.toReal (g.measure_preimage measurableSet_Ioc.nullMeasurableSet)
  dsimp only [G] at T ⊢
  simp only [Nat.cast_one,one_pow,mul_one] at T
  change _ ≤ (3:ℝ)^k*W.real {z|μ+ordinaryPhysicalStream F z 0∈Ioc 0 (d n)} at T
  rw [e] at T
  exact lt_of_not_ge (fun large=>(not_lt_of_ge (pow_le_pow_left₀ ep.le large 2)) (T.trans_lt hn))

#print axioms shifted_negative_contact
#print axioms shifted_negative_origin_price
end KiwiLean.R033
