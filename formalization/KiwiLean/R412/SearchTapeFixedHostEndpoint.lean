import KiwiLean.R412.SearchTapeGraphClosure
import KiwiLean.R412.SearchGraphInputTotal
import KiwiLean.R412.SearchTerminalAllSendFees
import KiwiLean.R412.SearchMetadataActualReceipt

/-! The fixed-host Las Vegas approximation on a row-major, unweighted
graph tape. The theorem simultaneously certifies the actual binary
output as a subdivision embedding and the first-exit mean of the
actual metered bit program, not just its number of random bits.
Hypotheses concern only a fixed connected host and a valid input graph.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
theorem fixed_host_bit_time_approximation (H:Diagram V E) (whole:H.Whole) :
    ∃K:ℕ,GraphClaim H K:=by
  obtain ⟨J,cost⟩:=all_terminal_send_fees H (hostCharge H)
  apply physical_closure H whole _ J cost
  intro a p s _ placed bits _graph b
  exact a.actualTerminalReceipt p s placed bits b

/-- Conventional graph-input phrasing: the graph following the bytes is
solely their semantic interpretation; it is not read by the machine. -/
theorem arbitrary_encoded_input (H:Diagram V E) (whole:H.Whole):
    ∃K:ℕ,∀(n:ℕ)(bits:Word)(len:bits.length=n^2)(hn:2≤n)(G:SimpleGraph (Fin n))
      (rep:Represents (flatAdj bits) G) (connected:G.Connected),
      let laws:=SourceLaws.of_graph bits G rep
      let con:=(source_unique bits laws G rep).symm ▸ connected
      let h:=hostCharge H;let start:=machineOpen H h n bits laws len hn con;let pages:=start.1.pages
      Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
      (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
        (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
      ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
        ∃p,machineAnswer bits pages t history=some(some p) ∧
          (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
          (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31:=by
  obtain ⟨K,C⟩:=fixed_host_bit_time_approximation H whole
  refine ⟨K,?_⟩
  intro n bits len hn G rep con
  let L:=SourceLaws.of_graph bits G rep
  have E:=source_unique bits L G rep
  have c': (sourceGraph n bits L).Connected:=E.symm ▸ con
  obtain ⟨tail,work,score⟩:=C n bits L len hn c'
  refine ⟨tail,work,?_⟩
  intro t u hit;obtain ⟨p,hp,val,yes,low,hi⟩:=score t u hit
  rw [E] at val yes low hi
  exact ⟨p,hp,val,yes,low,hi⟩
/-- No encodability witness is required for a finite labelled input. -/
theorem every_connected_graph (H:Diagram V E) (whole:H.Whole):
    ∃K:ℕ,∀(n:ℕ)(hn:2≤n)(G:SimpleGraph (Fin n))(connected:G.Connected),
      ∃(bits:Word)(len:bits.length=n^2)(rep:Represents (flatAdj bits) G),
      let laws:=SourceLaws.of_graph bits G rep
      let con:=(source_unique bits laws G rep).symm ▸ connected
      let h:=hostCharge H;let start:=machineOpen H h n bits laws len hn con;let pages:=start.1.pages
      Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
      (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
        (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
      ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
        ∃p,machineAnswer bits pages t history=some(some p) ∧
          (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
          (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31:=by
  obtain ⟨K,physical⟩:=arbitrary_encoded_input H whole
  refine ⟨K,?_⟩
  intro n hn G connected
  obtain ⟨bits,len,rep,_⟩:=every_labelled_graph G
  exact ⟨bits,len,rep,physical n bits len hn G rep connected⟩
#print axioms every_connected_graph
#print axioms fixed_host_bit_time_approximation
#print axioms arbitrary_encoded_input
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
