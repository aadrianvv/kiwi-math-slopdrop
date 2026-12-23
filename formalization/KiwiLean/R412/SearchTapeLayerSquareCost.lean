import KiwiLean.R412.SearchTapeLayerSquare
import KiwiLean.R412.SearchTapePatchBudget

/-! Full finite-axis cost of a new clock distance. A maximum selects an
already represented rational word, so the supremum cannot accumulate the
width of all the axes. Includes the real construction of the slot product. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact
variable {X J:Type} {M:ℕ}
def axisCount (n j M:ℕ):=j*(M*(n*(M*n)))+2
def allAxisFee (n j M w k:ℕ):=extentCap (axisCount n j M) (3*w+2) (k+absGapFee w k+2)+
  10*(axisCount n j M+M+n+j+1)^2+3

theorem layerWord_fee (xs:List X) (js:List J) (old profile:X→X→Fraction×ℕ) (bump:Slot X J M→X→Fraction×ℕ)
    (w k:ℕ) (O:∀a b,(old a b).1.valid ∧ (old a b).1.width≤w ∧ (old a b).2≤k)
    (P:∀a b,(profile a b).1.valid ∧ (profile a b).1.width≤w ∧ (profile a b).2≤k)
    (B:∀i a,(bump i a).1.valid ∧ (bump i a).1.width≤w ∧ (bump i a).2≤k) (x y:X) :
    (layerWord xs js old profile bump x y).1.width≤3*w+2 ∧
    (layerWord xs js old profile bump x y).2≤allAxisFee xs.length js.length M w k := by
  let keys:=axisGrid xs js M;let f:=partWord old profile bump x y
  let width:=3*w+2;let fee:=k+absGapFee w k+2
  have H (i): (f i).1.valid ∧ (f i).1.width≤width ∧ (f i).2≤fee := by
    rcases i with _|(_|i)
    · exact ⟨(O x y).1,(O x y).2.1.trans (by dsimp only [width];omega),(O x y).2.2.trans (by dsimp only [fee];omega)⟩
    · exact ⟨(P x y).1,(P x y).2.1.trans (by dsimp only [width];omega),(P x y).2.2.trans (by dsimp only [fee];omega)⟩
    have V:=absoluteGap_spec _ _ (B i x).1 (B i y).1
    have K:=absoluteGap_fee _ _ w k (B i x).2 (B i y).2
    exact ⟨V.1,K.1,K.2.trans (by dsimp only [fee];omega)⟩
  let d:=fun _:Unit=>(zeroTape,2)
  have Z:zeroTape.width≤width:=by rw [zeroTape_ok.2.2];dsimp only [width];omega
  have W:=extreme_holds true d f keys (fun z=>z.width≤width) Z (fun i _=>⟨(H i).1,(H i).2.1⟩)
  have F:=extreme_work true d f keys width fee (by dsimp only [d,fee];omega) (fun i _=>H i)
  have L:keys.length=axisCount xs.length js.length M:=axisGrid_count .. 
  exact ⟨W,(Nat.add_le_add_right (Nat.add_le_add_right F _) _).trans_eq (by rw [L];rfl)⟩

#print axioms layerWord_fee
end KiwiLean.R412.BitWork
