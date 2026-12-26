import KiwiLean.R007.TerminalBridgeTightness
import KiwiLean.R007.FullPairedCharge
/-! An actual pinned terminal wing, including every individual count:
the law of its charge at an interior time is an exact ratio of its
two independent lattice prices to the price on the *whole* interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

def packetPrice (q:Tilt) (k d n:ℕ):ℝ:=(chargeLaw (k+1) (fun i:Fin d=>geomSuccess q (k+i.val))).real {n}

theorem packet_preimage_price (q:Tilt) (k d n:ℕ):
    (bridgePacket q k d).real {v|blockCharge (k+1) v=n}=packetPrice q k d n:=by
  unfold packetPrice chargeLaw
  rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton n)]
  rfl

theorem append_shifted (q:Tilt) (k a b:ℕ):
    MeasurePreserving (Fin.appendEquiv (α:=ℕ) a b)
      ((bridgePacket q k a).prod (bridgePacket q (k+a) b)) (bridgePacket q k (a+b)):=by
  let e:=Fin.appendEquiv (α:=ℕ) a b
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton (fun z=>?_)⟩
  have E:e ⁻¹' {z}={e.symm z}:=by ext v;exact e.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),E]
  change ((bridgePacket q k a).prod (bridgePacket q (k+a) b)) {(firstWing z,lastWing z)}=_
  rw [←Set.singleton_prod_singleton,Measure.prod_prod]
  simp only [bridgePacket,blockLaw,Measure.pi_singleton,Fin.prod_univ_add]
  congr 1
  apply prod_congr rfl;intro i _
  simp only [lastWing,Fin.val_natAdd,Nat.add_assoc]

theorem append_charge (k a b:ℕ) (x:Fin a→ℕ) (y:Fin b→ℕ):
    blockCharge (k+1) (Fin.append x y)=blockCharge (k+1) x+blockCharge (k+a+1) y:=by
  unfold blockCharge
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  apply sum_congr rfl;intro i _
  congr 1;omega

def bridgeSplitPrice (q:Tilt) (k a b n s:ℕ):ℝ:=
  let Q:=(bridgePacket q k a).prod (bridgePacket q (k+a) b)
  let pin:Set ((Fin a→ℕ)×(Fin b→ℕ)):={z|blockCharge (k+1) z.1+blockCharge (k+a+1) z.2=n}
  (cond Q pin).real {z|blockCharge (k+1) z.1=s}

theorem bridge_split_price (q:Tilt) (k a b s t:ℕ):
    bridgeSplitPrice q k a b (s+t) s=
    packetPrice q k a s*packetPrice q (k+a) b t/packetPrice q k (a+b) (s+t):=by
  let Q:=(bridgePacket q k a).prod (bridgePacket q (k+a) b)
  let pin:Set ((Fin a→ℕ)×(Fin b→ℕ)):={z|blockCharge (k+1) z.1+blockCharge (k+a+1) z.2=s+t}
  let A:Set (Fin a→ℕ):={x|blockCharge (k+1) x=s}
  let B:Set (Fin b→ℕ):={x|blockCharge (k+a+1) x=t}
  let F:Set (Fin (a+b)→ℕ):={x|blockCharge (k+1) x=s+t}
  have eq:pin=(Fin.appendEquiv (α:=ℕ) a b) ⁻¹' F:=by
    ext z
    change (blockCharge (k+1) z.1+blockCharge (k+a+1) z.2=s+t) ↔ blockCharge (k+1) (Fin.append z.1 z.2)=s+t
    rw [append_charge]
  have den:Q.real pin=packetPrice q k (a+b) (s+t):=by
    change (Q pin).toReal=_
    rw [eq,(append_shifted q k a b).measure_preimage (Set.to_countable F).measurableSet.nullMeasurableSet]
    exact packet_preimage_price q k (a+b) (s+t)
  have both:pin∩(Prod.fst ⁻¹' A)=A×ˢB:=by
    ext z
    change (blockCharge (k+1) z.1+blockCharge (k+a+1) z.2=s+t∧blockCharge (k+1) z.1=s) ↔
      blockCharge (k+1) z.1=s∧blockCharge (k+a+1) z.2=t
    omega
  have num:Q.real (A×ˢB)=packetPrice q k a s*packetPrice q (k+a) b t:=by
    rw [show Q.real (A×ˢB)=(bridgePacket q k a).real A*(bridgePacket q (k+a) b).real B from measureReal_prod_prod _ _,
       ←packet_preimage_price,←packet_preimage_price]
  change ((cond Q pin) (Prod.fst ⁻¹' A)).toReal=_
  rw [cond_apply (Set.to_countable pin).measurableSet,both,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (Q.real pin)⁻¹*Q.real (A×ˢB)=_
  rw [den,num,div_eq_mul_inv,mul_comm]

#print axioms bridge_split_price
end KiwiLean.R007.BlockFourier
