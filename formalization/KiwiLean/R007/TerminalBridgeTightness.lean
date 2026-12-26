import KiwiLean.R007.TerminalReserve
import Mathlib.Probability.ConditionalProbability
/-! Anti-concentration from the unused half of the terminal wing
controls arbitrary oscillation events in the other half, even on an
exact size fiber. Neither half is claimed independent after pinning.
This is the tightness estimate for the actual lattice bridge; no
continuum bridge approximation is used to prove it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

def bridgePacket (q:Tilt) (k d:ℕ):Measure (Fin d→ℕ):=
  blockLaw fun i=>geomSuccess q (k+i.val)
instance (q:Tilt) (k d:ℕ):IsProbabilityMeasure (bridgePacket q k d):=by
  unfold bridgePacket blockLaw;infer_instance
def atomFee (C:ℝ) (N:ℕ):ℝ≥0∞:=
  ENNReal.ofReal ((sqrt (128*Real.pi/exp (-C))+(2*Real.pi)*(1/(exp (-C)/64)^2))/
    ((N:ℝ)*sqrt N*(2*Real.pi)))

/-- The measured source includes the entire uncompressed path in
both halves. The measurably chosen outside charge may use all data
other than the reserved packet. -/
theorem whole_packet_cap {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
    (T:Ω→ℕ) (hT:Measurable T) (B:Set Ω) (hB:MeasurableSet B)
    (M:ℝ) (hM:0<M) (C:ℝ) (N k:ℕ) (hN:1≤N) (endp:((k+2*N:ℕ):ℝ)≤C*M) (n:ℕ):
    (μ.prod (bridgePacket (boltzTilt M hM) k (2*N)))
       {z|z.1∈B ∧ T z.1+blockCharge (k+1) z.2=n}≤atomFee C N*μ B:=by
  let p:=fun i:Fin (2*N)=>geomSuccess (boltzTilt M hM) (k+i.val)
  let A:Set (Ω×ℕ):={z|z.1∈B ∧ T z.1+z.2=n}
  have me:MeasurableSet A:=(hB.preimage measurable_fst).inter
    ((measurableSet_singleton n).preimage ((hT.comp measurable_fst).add measurable_snd))
  have pin:MeasurePreserving (blockCharge (k+1)) (bridgePacket (boltzTilt M hM) k (2*N))
      (chargeLaw (k+1) p):=⟨measurable_of_countable _,rfl⟩
  have P:=(MeasurePreserving.id μ).prod pin
  exact (P.measure_preimage me.nullMeasurableSet).le.trans
    (terminal_reserved_size μ T hT B hB M hM C N k hN endp n)

/-- For adjoining consecutive halves [k+1,k+2N] and
[k+2N+1,k+4N], a bad arbitrary path event in either half after
imposing the *original total charge* costs at most the free sum of
the failure probabilities times the explicit N^{-3/2} price. -/
theorem two_half_bridge_charge (M:ℝ) (hM:0<M) (C:ℝ) (N k n:ℕ)
    (hN:1≤N) (endp:((k+4*N:ℕ):ℝ)≤C*M) (B D:Set (Fin (2*N)→ℕ)):
    let μ:=bridgePacket (boltzTilt M hM) k (2*N)
    let ν:=bridgePacket (boltzTilt M hM) (k+2*N) (2*N)
    (μ.prod ν) {z|(z.1∈B ∨ z.2∈D) ∧ blockCharge (k+1) z.1+blockCharge (k+2*N+1) z.2=n}
      ≤atomFee C N*(μ B+ν D):=by
  intro μ ν
  let a:=blockCharge (d:=2*N) (k+1);let b:=blockCharge (d:=2*N) (k+2*N+1)
  let E:Set ((Fin (2*N)→ℕ)×(Fin (2*N)→ℕ)):={z|z.1∈B ∧ a z.1+b z.2=n}
  let F:Set ((Fin (2*N)→ℕ)×(Fin (2*N)→ℕ)):={z|z.1∈D ∧ b z.1+a z.2=n}
  have left:(μ.prod ν) E≤atomFee C N*μ B:=whole_packet_cap μ a (measurable_of_countable _)
    B (Set.to_countable B).measurableSet M hM C N (k+2*N) hN (by simpa only [show k+2*N+2*N=k+4*N by omega] using endp) n
  have right:(ν.prod μ) F≤atomFee C N*ν D:=whole_packet_cap ν b (measurable_of_countable _)
    D (Set.to_countable D).measurableSet M hM C N k hN
    ((by exact_mod_cast (show k+2*N≤k+4*N by omega) : ((k+2*N:ℕ):ℝ)≤((k+4*N:ℕ):ℝ)).trans endp) n
  have flip:(μ.prod ν) (Prod.swap ⁻¹' F)=(ν.prod μ) F:=Measure.measurePreserving_swap.measure_preimage
    (Set.to_countable F).measurableSet.nullMeasurableSet
  have sub:{z|(z.1∈B ∨ z.2∈D) ∧ a z.1+b z.2=n}⊆E∪(Prod.swap ⁻¹' F):=by
    rintro z ⟨h,hh⟩
    rcases h with l|r
    · exact Or.inl ⟨l,hh⟩
    · exact Or.inr ⟨r,(Nat.add_comm _ _).trans hh⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add left (flip.le.trans right)).trans_eq (mul_add _ _ _).symm))

#print axioms whole_packet_cap
#print axioms two_half_bridge_charge
end KiwiLean.R007.BlockFourier
