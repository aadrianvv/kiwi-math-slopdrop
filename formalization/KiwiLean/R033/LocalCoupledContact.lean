import KiwiLean.R033.PackedKacContact
import KiwiLean.R033.RawWindowPrefixPrice
/-! Uniform minimum anti-contact on any realization carrying the original
coefficient law and the two coupled physical Gaussian sign paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem local_coupled_contact (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)):
       ∀(I:Set ℝ),IsCompact I→∀{d r s:ℝ},0<d→d≤r → r < 1 → (∀x∈I,d≤|x| ∧ |x|≤r)→
        0≤s→s<1→∀ε:ℝ,0<ε→∀ᶠ m:ℕ in atTop,∀h:ℕ,2≤h→m≤h→
       ∀(S:Set ℝ),S.Nonempty→(∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀(a b:ℝ→ℝ),Continuous a→Continuous b→(∀x∈S,0≤a x)→(∀x∈S,0≤b x)→
       let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
       let g:=fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val
       W.real (A∩g ⁻¹' kacNear m I (s^m))/W.real A<ε:=by
  obtain ⟨k,U⟩:=coupled_original_prefix_price F
  have K:=U W blk no
  intro I hI d r s d0 dr r1 ran s0 s1 ε ep
  have lim:=packed_kac_contact_decay W ν (ordinaryPhysicalStream F) raw (unit_centered_nonconstant ν H0 H2) I hI d0 dr r1 ran s0 s1 k
  have Z: Tendsto (fun m:ℕ=>(3:ℝ)^k*(m:ℝ)^k*W.real ((fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val) ⁻¹' kacNear m I (s^m))) atTop (𝓝 0):=by
    simpa only [mul_assoc,mul_zero] using ((tendsto_const_nhds (x:=(3:ℝ)^k)).mul lim)
  filter_upwards [Z.eventually_lt_const (sq_pos_of_pos ep),eventually_gt_atTop 0] with m small mp
  intro h wh mh S ne ranS a b ca cb ha hb
  have B:=K h wh m mp mh S ne ranS a b ca cb ha hb (kacNear m I (s^m)) (kacNear_closed m I hI _).measurableSet
  dsimp only at B ⊢
  nlinarith only [B,small,ep]

#print axioms local_coupled_contact
end KiwiLean.R033
