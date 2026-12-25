import KiwiLean.R007.PhysicalArrayUnpacking
import KiwiLean.R007.SideModeLocation
import KiwiLean.R007.GenericWindowSampler
/-! Unpacking the rate-matched white decoder gives exactly the canonical
two-Durfee-wing Gibbs measure, with probabilities 1−exp(−i/M), not merely a
product of some geometrically distributed coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.BlockFourier

def packetHeat {m:ℕ}(M:ℝ)(b:PacketIndex m)(i:ℕ):ℝ:=((packetStart b+i:ℕ):ℝ)/M

theorem packetHeat_pos {m:ℕ}{M:ℝ}(mp:0<M)(b:PacketIndex m)(i:ℕ):0<packetHeat M b i:=by
  unfold packetHeat
  apply div_pos _ mp
  exact_mod_cast (show 0<packetStart b+i by
    have H:0<packetStart b:=by unfold packetStart;positivity
    omega)

theorem packetHeat_le {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(limit:(m:ℝ)≤M)(b:PacketIndex m){i:ℕ}
    (hi:i<packetCount b):packetHeat M b i≤1:=by
  have E:packetStart b+i≤m:=(cellAddress_range hm (cellAddress ⟨b,⟨i,hi⟩⟩)).1
      ⟨⟨b,⟨i,hi⟩⟩,rfl⟩ |>.2
  exact (div_le_one mp).2 ((show ((packetStart b+i:ℕ):ℝ)≤m by exact_mod_cast E).trans limit)

theorem canonical_packet_success {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(b:PacketIndex m)(i:Fin (packetCount b)):
    expSuccess (packetHeat M b i.val) (packetHeat_pos mp b i.val)=
      geomSuccess (expTilt M mp) (zeroCellAddress hm ⟨b,i⟩).val:=by
  apply Subtype.ext
  change 1-exp (-packetHeat M b i.val)=1-(expTilt M mp:ℝ)^((zeroCellAddress hm ⟨b,i⟩).val+1)
  rw [zeroCell_succ,expTilt_pow]
  simp only [packetHeat,cellAddress,neg_div]

theorem unpack_to_boltz_pair {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M):
    let H:=fun b:PacketIndex m=>blockLaw (windowRates (n:=packetCount b) (packetHeat M b) (packetHeat_pos mp b))
    MeasurePreserving
       (fun z:(b:PacketIndex m)→((Fin (packetCount b)→ℕ)×(Fin (packetCount b)→ℕ))=>
          (unpackPhysical hm (fun b=>(z b).1),unpackPhysical hm (fun b=>(z b).2)))
       (Measure.pi (fun b=>(H b).prod (H b))) (pairLaw (expTilt M mp) m):=by
  intro H
  have W:=unpack_actual_arrays hm (fun j:Fin m=>geometricMeasure (geomSuccess (expTilt M mp) j.val))
  change MeasurePreserving _ _ ((wingLaw (expTilt M mp) m).prod (wingLaw (expTilt M mp) m))
  simpa only [H,blockLaw,windowRates,canonical_packet_success hm mp,wingLaw] using W
#print axioms unpack_to_boltz_pair
end KiwiLean.R007.BlockApprox
