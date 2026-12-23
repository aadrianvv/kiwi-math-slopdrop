import KiwiLean.R412.SearchTapeGraphHistory
import KiwiLean.R412.GuessApproximation
set_option autoImplicit false
set_option maxHeartbeats 140000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (bits:Word) (pages:List (ActualPage H h n))
local notation "f" => fieldRun (deckWidth pages) (deckRun pages (physicalSubmit bits))
theorem physical_answer_quality (G:SimpleGraph (Fin n)) (con:G.Connected) [Nontrivial (Fin n)] (bound:ℕ) (K:ℝ)
    (sized:∀i v,Sized bound (f i v).1)
    (valid:∀i v p,(f i v).1=some (some p)→(p.1.interpret n).Valid H G p.2.read)
    (win:∃i,∀v,(f i v).1≠none→∃p,(f i v).1=some (some p) ∧ (p.2.read:ℝ)≤K):
    ∀(t:ℕ)(u:Fin t→FlatEvt (deckWidth pages)),machineAnswer bits pages t u≠none→
      ∃p,machineAnswer bits pages t u=some (some p) ∧ (p.1.interpret n).Valid H G p.2.read ∧
      H.Admits G p.2.read ∧ H.optimum G≤(p.2.read:ℝ) ∧ (p.2.read:ℝ)≤K:=by
  intro t u stop
  have yes:flatAnswer (deckWidth pages) (deckRun pages (physicalSubmit bits)) t u≠none:=(machineAnswer_flat bits pages t u) ▸ stop
  obtain ⟨p,hp,truth,near⟩:=flatAnswer_quality (deckWidth pages) (deckRun pages (physicalSubmit bits)) bound sized (fun disk q=>(disk.interpret n).Valid H G q)
    valid K win t u yes
  have attained:=truth.admits
  have lower:BddBelow {c|H.Admits G c}:=⟨1,fun _ test=>Diagram.Admits.one_le test con⟩
  exact ⟨p,(machineAnswer_flat bits pages t u).trans hp,truth,attained,csInf_le lower attained,near⟩
#print axioms physical_answer_quality
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
