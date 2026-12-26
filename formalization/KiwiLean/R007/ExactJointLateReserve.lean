import KiwiLean.R007.ExactPairLateBridgePrice
import KiwiLean.R007.TerminalBridgeSplit
/-! An observable of one entire late wing may be charged against
two separate genuine full-area constraints without losing either
M^{-3/2} factor. The opposite wing provides a consecutive reserve
of arbitrary even width; the high wings themselves may have odd,
unequal lengths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

theorem weight_charge {w:ℕ}(L:ℕ)(v:Fin w→ℕ):tailWeight L v=blockCharge (L+1) v:=by
  unfold tailWeight blockCharge
  apply sum_congr rfl;intro i _
  congr 1;omega

theorem late_one_atom (M:ℝ)(mp:0<M)(C:ℝ)(L N w n:ℕ)(Np:1≤N)(endp:((L+2*N:ℕ):ℝ)≤C*M):
    tailWingLaw (boltzTilt M mp) L (2*N+w) {v|tailWeight L v=n}≤atomFee C N:=by
  let q:=boltzTilt M mp
  let μ:=bridgePacket q (L+2*N) w
  let ν:=bridgePacket q L (2*N)
  let T:=@blockCharge w (L+2*N+1)
  let F:=fun z:(Fin w→ℕ)×(Fin (2*N)→ℕ)=>Fin.append z.2 z.1
  have P:MeasurePreserving F (μ.prod ν) (tailWingLaw q L (2*N+w)) :=
    (append_shifted q L (2*N) w).comp Measure.measurePreserving_swap
  let E:Set (Fin (2*N+w)→ℕ):={v|tailWeight L v=n}
  change tailWingLaw q L (2*N+w) E≤_
  rw [←P.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
  have J:F ⁻¹' E={z|z.1∈(Set.univ:Set (Fin w→ℕ)) ∧ T z.1+blockCharge (L+1) z.2=n}:=by
    ext z
    change tailWeight L (Fin.append z.2 z.1)=n ↔ True ∧ T z.1+blockCharge (L+1) z.2=n
    rw [weight_charge,append_charge,true_and,add_comm]
  rw[J]
  simpa only[measure_univ,mul_one] using whole_packet_cap μ T (measurable_of_countable _)
       Set.univ MeasurableSet.univ M mp C N L Np endp n

theorem late_shape_first (M:ℝ)(mp:0<M)(C:ℝ)(L N w n:ℕ)(Np:1≤N)
    (endp:((L+2*N:ℕ):ℝ)≤C*M)(x:ArrayPair L)(E:Set (Fin (2*N+w)→ℕ)):
    tailPairLaw (boltzTilt M mp) L (2*N+w) {v|v.1∈E ∧ v∈lateFiber n x}
      ≤atomFee C N * tailWingLaw (boltzTilt M mp) L (2*N+w) E:=by
  let q:=boltzTilt M mp
  let W:=tailWingLaw q L (2*N+w)
  let g:=@tailWeight (2*N+w) L
  let X:=fun z:Fin (2*N+w)→ℕ=>(L+(2*N+w))^2+(arrayMass x.1+arrayMass x.2)+g z
  let η:=W.map g
  have G:MeasurePreserving g W η:=⟨measurable_of_countable _,rfl⟩
  let :IsProbabilityMeasure η:=by dsimp only [η,W];infer_instance
  let A:Set ((Fin (2*N+w)→ℕ)×ℕ):={z|z.1∈E∧ X z.1+z.2=n}
  let P:=(MeasurePreserving.id W).prod G
  have H:Set.preimage (Prod.map id g) A={v|v.1∈E ∧ v∈lateFiber n x}:=by
    ext v;change (_ ∧ X v.1+g v.2=n) ↔ _ ∧ _
    apply and_congr_right;intro _
    rw [late_charge];dsimp only [X];simp only [g,add_assoc]
  change W.prod W _ ≤_
  rw [←H,P.measure_preimage (Set.to_countable A).measurableSet.nullMeasurableSet]
  apply reserve_atom_bound W η X (measurable_of_countable _) E (Set.to_countable E).measurableSet n
  intro j
  change W.map g {j} ≤_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  exact late_one_atom M mp C L N w j Np endp

theorem late_shape_atom (M:ℝ)(mp:0<M)(C:ℝ)(L N w n:ℕ)(Np:1≤N)
    (endp:((L+2*N:ℕ):ℝ)≤C*M)(x:ArrayPair L):
    tailPairLaw (boltzTilt M mp) L (2*N+w) (lateFiber n x)≤atomFee C N:=by
  simpa only[mem_univ,true_and,ofPred_mem_eq,measure_univ,mul_one] using
    late_shape_first M mp C L N w n Np endp x Set.univ

theorem both_shapes_bad_first (M:ℝ)(mp:0<M)(C D:ℝ)(L N K w v n:ℕ)(Np:1≤N)(Kp:1≤K)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)(x y:ArrayPair L)
    (B:Set (Fin (2*N+w)→ℕ))(E:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v))):
    ((tailPairLaw (boltzTilt M mp) L (2*N+w)).prod (tailPairLaw (boltzTilt M mp) L (2*K+v)))
      {z|z.1.1∈B ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈E}
       ≤ (atomFee C N*atomFee D K)*tailWingLaw (boltzTilt M mp) L (2*N+w) B:=by
  let q:=boltzTilt M mp
  let μ:=tailPairLaw q L (2*N+w)
  let ν:=tailPairLaw q L (2*K+v)
  let A:Set (ArrayPair (2*N+w)):={z|z.1∈B ∧ z∈lateFiber n x}
  change μ.prod ν _ ≤_
  calc _ ≤ μ.prod ν (A ×ˢ lateFiber n y):=measure_mono (fun _ hz=>⟨⟨hz.1,hz.2.1⟩,hz.2.2.1⟩)
       _=μ A*ν (lateFiber n y):=Measure.prod_prod _ _
       _ ≤ (atomFee C N*tailWingLaw q L (2*N+w) B)*atomFee D K:=
         mul_le_mul' (late_shape_first M mp C L N w n Np eN x B) (late_shape_atom M mp D L K v n Kp eK y)
       _=_:=by ac_rfl

#print axioms late_one_atom
#print axioms both_shapes_bad_first
end KiwiLean.R007.BlockFourier.MacroBridge

