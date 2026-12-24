import KiwiLean.R412.SearchDrawingPacketCore
import KiwiLean.R412.SearchPhysicalDrawing
import KiwiLean.R412.SearchInputSolver
import KiwiLean.R412.SearchProgramEmit
import KiwiLean.R412.SearchDecodedDeck

/-! A true scaled optimum is found by a common decoder on the printed
records, not by an additional existential choice of a solver program. This
is the distortion/coverage endpoint, separate from the complete bit-time
theorem. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 30000
open scoped Classical KiwiLean.R412.Routing.Diagram.Search.PlotNames
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Perturbation Stretch.Cone.Run Spread
variable {X V E : Type} {H : Diagram V E} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {g : Adj X} {G : SimpleGraph X} {D h : ℕ} (P : Physical H G D h)
  (hg : Represents g G) (hc : G.Connected) (hV : 2≤Fintype.card X)
  (o : X) (xs : List X) (hx : ∀x,x∈xs) (dU : D≤4*Fintype.card X)

include P hg hc hV dU in
theorem Physical.winning_input :
    ∃ (i : Input h X) (C : Code X H),program g o xs hx i=some C ∧
      C.Wins g (price h*D*Real.log (2*(Fintype.card X:ℝ))^31) := by
  let _ : MeasurableSpace P.Z := borel P.Z
  let _ : BorelSpace P.Z := ⟨rfl⟩
  let _ : Nonempty (Fin (P.count^2)) := ⟨⟨0,by have := P.card_two; positivity⟩⟩
  obtain ⟨w,hw,ht,a,H⟩ := P.prepare_physical hg hx o
  let n (e) := (H e).choose
  have hr (e) := (H e).choose_spec
  let _ : Nonempty P.shape.Cells := (P.plot g xs o a).ready.nonempty
  let d := P.drawing_on_input w o a hg ht n hr hx
  obtain ⟨F,T,M,⟨U⟩⟩ := P.inputs_on_row w o a hg ht n hr hx
  obtain ⟨p,hp⟩ := P.placement_present
  obtain ⟨s,_,win⟩ := Shape.PreparedRow.Drawing.winning_script w p o hx hg hc hV d M U
  let key : Input h X := ⟨P.row dU,s⟩
  let _ : Nonempty key.1.2.1.Cells := (P.plot g xs o a).ready.nonempty
  exact ⟨key,w.toCode p s o hx,emits_on_input g o xs hx key p w hp hw,win⟩

variable [Fintype V] [Nonempty E] [Nontrivial X]
include hg hc dU in
theorem scaled_covered (A : H.Scaled G D) (hD : 1≤D) :
    let h := 100*(1+Fintype.card V+Fintype.card E)^2
    ∃ (i : Input h X) (C : Code X H),program g o xs hx i=some C ∧
      C.Wins g (price h*D*Real.log (2*(Fintype.card X:ℝ))^31) := by
  intro h
  obtain ⟨P⟩ := scaled_physical A hc hD o
  exact P.winning_input hg hc Fintype.one_lt_card o xs hx dU

include hg hc in
theorem fixed_host_scores (whole : H.Whole) :
    let h := 100*(1+Fintype.card V+Fintype.card E)^2
    let cs := atKey H h g o xs hx
    ∀ n,∀ w : Fin n → Deck.Block cs,Deck.run cs g (List.finRange _) n w≠none →
      Deck.Scores cs g (List.finRange _) G (price h) 31 w := by
  intro h cs
  have hpos : 2≤h := by
    have base : 1≤(1+Fintype.card V+Fintype.card E)^2 := one_le_pow₀ (by omega)
    dsimp only [h]; omega
  exact decoder_scores H h g o xs hx whole hg hc (price h) (price_pos hpos).le 31
    (fun d hd hu geom => scaled_covered hg hc o xs hx hu geom hd)

#print axioms Physical.winning_input
#print axioms fixed_host_scores
end KiwiLean.R412.Routing.Diagram.Search
