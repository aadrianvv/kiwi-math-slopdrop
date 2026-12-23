import KiwiLean.R412.SearchTerminalPagePublish

/-! The guard's literal auxiliary count is a count of the actual
emitted distinct auxiliary keys, not a count fitted to the candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing
open Routing.Diagram.Search.StaticMeter
open Routing.Diagram.Search.ForestMeter
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageExtra_read (page : PageMeta H z scr) (aux : Finset (z.2.key.Points (X:=Fin n)))
    (view : page.img.guards.aux.toFinset=aux) (once : page.img.guards.aux.Nodup) (extra : ℕ)
    (e : Fintype.card z.2.key.Nodes=extra) :
    (pageExtra page).1=decide (extra=aux.card) := by
  have E : page.img.guards.aux.length=aux.card:=by rw [←view,List.toFinset_card_of_nodup once]
  unfold pageExtra
  dsimp only
  rw [(wireLength_eq ..).1,E,e]

theorem pageExtra_fee (page : PageMeta H z scr) :
    (pageExtra page).2≤3*page.img.guards.aux.length+1+Fintype.card z.2.key.Nodes+4 := by
  unfold pageExtra
  dsimp only
  rw [(wireLength_eq ..).2]

#print axioms pageExtra_read
#print axioms pageExtra_fee
end KiwiLean.R412.BitWork
