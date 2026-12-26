import KiwiLean.R007.OrdinaryEntranceProjection
import KiwiLean.R007.OrdinaryEntranceRounding
import KiwiLean.R007.OrdinaryStableEntranceDecoder

/-! A stable packet of the genuine sampler is approximated pathwise by a
fixed function of the two left sheets and the packet's own uniforms.
Neither its limiting readout nor its inputs use the right reserve. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

abbrev EntranceInput (n : ℕ) := ((Fin n → ℝ) × (Fin n → ℝ)) × (unitInterval × unitInterval)

def decodedBlock {L n : ℕ} (lp : 0 < L) (np : 0 < n) (k : ℕ) (u : EntranceInput n) : ℝ :=
  entranceBlock L k (entranceRaw lp np false u) (entranceRaw lp np true u)

theorem decoded_block_measurable {L n : ℕ} (lp : 0 < L) (np : 0 < n) (k : ℕ) :
    Measurable (decodedBlock lp np k) := by
  unfold decodedBlock entranceBlock
  apply Finset.measurable_fun_sum
  intro i _
  have E (e : Bool) : Measurable (fun u : EntranceInput n => entranceRaw lp np e u i) :=
    (measurable_pi_apply i).comp (entrance_raw_measurable lp np e)
  unfold entranceCell
  have x := E false
  have y := E true
  fun_prop

def entranceReadBlock {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {L n : ℕ} (lp : 0 < L) (np : 0 < n) (k : ℕ)
    (x y : Ω) (u : unitInterval × unitInterval) : ℝ :=
  let w := fun (z : Ω) (i : Fin n) => J (logDyadicLoad L i.val (fixedSeedHeat L)) z
  decodedBlock lp np k ((w x,w y),u)

theorem entrance_read_block_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M)
    (lim : (m : ℝ) ≤ M) (b : PacketIndex m) (stable : stablePacket b)
    (k : ℕ) (z : PermanentSample Ω m) :
    let lp := (packet_limits hm b).1
    |-rawPart (packetStart b) k (permanentPacket J hm mp lim b z) / M -
      entranceReadBlock J lp lp k z.1.1.1 z.1.2 (z.2 b)| ≤ (packetStart b : ℝ) * (k / M) := by
  intro lp
  have np := (packet_limits hm b).2.1
  let w := fun (x : Ω) (i : Fin (packetCount b)) =>
    J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) x
  let v : EntranceInput (packetCount b) := ((w z.1.1.1,w z.1.2),z.2 b)
  let r := fun e => entranceRaw lp np e v
  let a := fun i : Fin (packetCount b) => (addr (packetStart b) i : ℝ) / M
  have E (e : Bool) : roundedSeedValues (singletonFree b) np (hybridHeat M b) (hybrid_heat_pos mp b)
      (fun _ hi => hybrid_heat_cap hm mp lim b hi) (packetHeat M b)
      (permanentWingInput J M e z b) (wingSide e (z.2 b)) = fun i => rounded (a i) (r e i) := by
    funext i
    unfold roundedSeedValues
    rw [show seedValues (singletonFree b) _ np (hybridHeat M b) (hybrid_heat_pos mp b)
        (fun _ hi => hybrid_heat_cap hm mp lim b hi) (permanentWingInput J M e z b) (wingSide e (z.2 b)) =
        r e from original_stable_packet_mark hm mp lim b stable e (w z.1.1.1) (w z.1.1.2) (w z.1.2) (z.2 b)]
    rfl
  have V : permanentPacket J hm mp lim b z =
      ((fun i => rounded (a i) (r false i)),fun i => rounded (a i) (r true i)) :=
    congrArg₂ Prod.mk (E false) (E true)
  have D : decodedBlock lp np k v =
      entranceReadBlock J lp np k z.1.1.1 z.1.2 (z.2 b) := by
    have H : hybridHeat M b = fixedSeedHeat (packetStart b) := funext (fun _ => ite_eq_left stable)
    dsimp only [v,w]
    rw [H]
    rfl
  have C : entranceReadBlock J lp np k z.1.1.1 z.1.2 (z.2 b) =
      entranceReadBlock J lp lp k z.1.1.1 z.1.2 (z.2 b) := by
    simp only [stable_packet_is_full b stable]
  rw [V,← C,← D]
  exact (entrance_rounding_block mp lp k (r false) (r true)).trans_eq
    (by rw [stable_packet_is_full b stable])

#print axioms decoded_block_measurable
#print axioms entrance_read_block_price
end KiwiLean.R007.BlockApprox
