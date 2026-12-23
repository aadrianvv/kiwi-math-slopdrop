import KiwiLean.R412.SearchMetadataStreamHalts
import KiwiLean.R412.SearchTapeEncodedScope
/-! Almost-sure return on an infinite iid sequence of actual flat packets,
on every accepted fixed graph encoding. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
variable {V E:Type} [Fintype V] [Fintype E]
theorem encoded_iid_output (H:Diagram V E) (K:ℕ) (encoded:EncodedClaim H K)
    (n:ℕ)(bits:Word)(len:bits.length=n^2)(hn:2≤n)(G:SimpleGraph (Fin n))
    (rep:Represents (flatAdj bits) G) (connected:G.Connected):
    let L:=SourceLaws.of_graph bits G rep
    let con:=(source_unique bits L G rep).symm ▸ connected
    let h:=hostCatalogueSize H;let pages:=(machineOpen H h n bits L len hn con).1.pages
    ∀ᵐ ω ∂packetStream (FlatEvt (deckWidth pages)),∃t p,
      machineAnswer bits pages t (fun i=>ω i.val)=some (some p) ∧
      (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
      (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31:=by
  let L:=SourceLaws.of_graph bits G rep
  let con:=(source_unique bits L G rep).symm ▸ connected
  let h:=hostCatalogueSize H
  let pages:=(machineOpen H h n bits L len hn con).1.pages
  obtain ⟨waiting,_,correct⟩:=encoded n bits len hn G rep connected
  have halts:=ae_exit_of_counted_tails (FlatEvt (deckWidth pages)) (machineWaiting bits pages) waiting
  filter_upwards [halts] with ω hit
  obtain ⟨t,run⟩:=hit
  obtain ⟨p,hp⟩:=correct t (fun i=>ω i.val) run
  exact ⟨t,p,hp⟩
#print axioms encoded_iid_output
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
