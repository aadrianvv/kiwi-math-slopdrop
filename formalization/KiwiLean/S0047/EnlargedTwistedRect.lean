import KiwiLean.S0047.EnlargedTwistedBandDef
import KiwiLean.S0047.EnlargedSelectiveColumn
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction Shape

theorem band_rectangle {D u b:ℕ} (pos:0<u*b) (room:(rect u b).colLen 0≤D):
    Within D (u-1) u (rect u b) (rect 1 (u*b)):=by
  let a:=canonicalTableau (rect u b) (rect_card u b)
  let t:Tableau (u*b) (rect 1 (u*b)):=canonicalTableau _ (by simp [rect_card])
  have M:=Masked.of_one a t (equal_columns_at_single_output pos a t room)
  have e:outputBand D (u-1) u=(fun i=>Balance.output i∈({u}:Set ℕ)):=by
    funext i;apply propext
    change (u-1<Balance.output i ∧ Balance.output i≤u) ↔ Balance.output i=u
    have h:0<u:=by
      by_contra! h
      have eq:u=0:=by omega
      simp [eq] at pos
    omega
  refine ⟨true,?_⟩
  rw [e]
  exact M

#print axioms band_rectangle

end
end KiwiLean.S0047.ColumnLR
