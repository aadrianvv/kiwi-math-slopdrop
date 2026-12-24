import KiwiLean.R412.SearchTapeEncodedScope
import KiwiLean.R412.SearchGraphRelabelling
/-! Ordinary unconstrained finite vertex alphabets: the physical row-major
machine works on numbered input vertices, but its unchanged output frame and
weights certify the original abstract graph and its true real optimum. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
variable {V E:Type} [Fintype V] [Fintype E]
def OriginalAlphabetClaim (H:Diagram V E) (K:ℕ) : Prop :=
    ∀(X:Type) [Fintype X] (G:SimpleGraph X) (conn:G.Connected) (hn:2≤Fintype.card X),
      let n:=Fintype.card X
      let e:=Fintype.equivFin X
      let J:=G.map e
      ∃ (bits:Word) (len:bits.length=n^2) (rep:Represents (flatAdj bits) J),
      let laws:=SourceLaws.of_graph bits J rep
      let jconn:=(SimpleGraph.Iso.map e G).connected_iff.mp conn
      let con:=(source_unique bits laws J rep).symm ▸ jconn
      let h:=hostCatalogueSize H;let start:=machineOpen H h n bits laws len hn con;let pages:=start.1.pages
      Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
      (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
        (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
      ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
        ∃p,machineAnswer bits pages t history=some (some p) ∧
          ((p.1.interpret n).relabelSource e).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
          (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31
theorem arbitrary_alphabet_of_graphs (H:Diagram V E) (K:ℕ) (physical:EveryGraphClaim H K) :
    OriginalAlphabetClaim H K := by
  intro X _ G conn hn
  let n:=Fintype.card X;let e:=Fintype.equivFin X;let J:=G.map e
  let i:G≃g J:=SimpleGraph.Iso.map e G
  obtain ⟨bits,len,rep,tail,work,answer⟩:=physical n hn J (i.connected_iff.mp conn)
  refine ⟨bits,len,rep,tail,work,?_⟩
  intro t history stopped
  obtain ⟨p,hp,val,yes,low,hi⟩:=answer t history stopped
  have a:=weighted_admits_isometric H e.toEmbedding (graph_distance_relabel i conn) yes
  have o:=weighted_optimum_relabel H i conn
  refine ⟨p,hp,Proposal.relabelSource_valid (p.1.interpret n) H i conn _ val,a,?_,?_⟩
  · rw [o];exact low
  rw [o];exact hi
#print axioms arbitrary_alphabet_of_graphs
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
