import KiwiLean.R412.SearchTapeGraphHistory
import KiwiLean.R412.GeometryIndices
import KiwiLean.R412.GuessApproximation
/-! Runtime and approximation specification of the actual finite-input machine, independently of its proof. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run Spread
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
def hostCatalogueSize (_H:Diagram V E):ℕ:=100*(1+Fintype.card V+Fintype.card E)^2
def GraphClaim (H:Diagram V E) (K:ℕ) : Prop :=
  ∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
    let h:=hostCatalogueSize H;let G:=sourceGraph n bits L
    let start:=machineOpen H h n bits L len hn con
    let pages:=start.1.pages
    Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
    (∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
      (start.2:ℝ)+c≤((n+2)^K:ℕ)) ∧
    ∀(t:ℕ)(history:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t history≠none→
      ∃p,machineAnswer bits pages t history=some (some p) ∧
        (p.1.interpret n).Valid H G p.2.read ∧ H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧
        (p.2.read:ℝ)≤2*price h*H.optimum G*Real.log (2*(n:ℝ))^31
def PhysicalFieldFees (H:Diagram V E) (h:ℕ):Prop:=
  ∃k:ℕ,∀(n:ℕ)(bits:Word)(L:SourceLaws n bits)(len:bits.length=n^2)(hn:2≤n)(con:(sourceGraph n bits L).Connected),
      let pages:=(bareCode H h n bits L len hn con).1
      ∀(i:Fin pages.length)(b:CoinField (deckWidth pages i).1),
        (fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits)) i b).2≤(n+2)^k
#print axioms GraphClaim
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
