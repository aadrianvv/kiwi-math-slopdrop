import KiwiLean.R412.SearchTapeGraphClaim
import KiwiLean.R412.SearchGraphInputTotal
/-! Genuine finite graph encoding and transport of every successful output, approximation, and first-exit mean. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
variable {V E:Type} [Fintype V] [Fintype E]
def EncodedClaim (H:Diagram V E) (K:ℕ):Prop :=
  ∀(n:ℕ)(bits:Word)(len:bits.length=n^2)(hn:2≤n)(G:SimpleGraph (Fin n))
      (rep:Represents (flatAdj bits) G) (connected:G.Connected),
      let laws:=SourceLaws.of_graph bits G rep
      let con:=(source_unique bits laws G rep).symm ▸ connected
      let h:=hostCatalogueSize H;let start:=machineOpen H h n bits laws len hn con;let pages:=start.1.pages
      Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
      (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
        (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
      ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
        ∃p,machineAnswer bits pages t history=some (some p) ∧
          (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
          (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31
def EveryGraphClaim (H:Diagram V E) (K:ℕ):Prop :=
  ∀(n:ℕ)(hn:2≤n)(G:SimpleGraph (Fin n))(connected:G.Connected),
      ∃(bits:Word)(len:bits.length=n^2)(rep:Represents (flatAdj bits) G),
      let laws:=SourceLaws.of_graph bits G rep
      let con:=(source_unique bits laws G rep).symm ▸ connected
      let h:=hostCatalogueSize H;let start:=machineOpen H h n bits laws len hn con;let pages:=start.1.pages
      Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
      (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
        (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
      ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
        ∃p,machineAnswer bits pages t history=some (some p) ∧
          (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
          (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31
theorem encoded_of_graph_claim (H:Diagram V E) (K:ℕ) (C:GraphClaim H K):EncodedClaim H K:=by
  intro n bits len hn G rep con
  let L:=SourceLaws.of_graph bits G rep
  have E:=source_unique bits L G rep
  have c': (sourceGraph n bits L).Connected:=E.symm ▸ con
  obtain ⟨tail,work,score⟩:=C n bits L len hn c'
  refine ⟨tail,work,?_⟩
  intro t u hit;obtain ⟨p,hp,val,yes,low,hi⟩:=score t u hit
  rw [E] at val yes low hi
  exact ⟨p,hp,val,yes,low,hi⟩
theorem every_of_encoded_claim (H:Diagram V E) (K:ℕ) (physical:EncodedClaim H K):EveryGraphClaim H K:=by
  intro n hn G connected
  obtain ⟨bits,len,rep,_⟩:=every_labelled_graph G
  exact ⟨bits,len,rep,physical n bits len hn G rep connected⟩
#print axioms encoded_of_graph_claim
#print axioms every_of_encoded_claim
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
