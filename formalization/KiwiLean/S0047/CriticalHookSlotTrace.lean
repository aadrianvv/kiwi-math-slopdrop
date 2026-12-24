import KiwiLean.S0047.CriticalHookSlotModel
import KiwiLean.S0047.CriticalHookBlockTrace
import Mathlib.RepresentationTheory.Character

/-! The ordinary character of the actual isolated-box module, point by point,
including contributions from no moved slots. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical
variable {r:ℕ} {θ μ ν:YoungDiagram} (t:SkewTableau r θ μ)
  (s:SkewTableau (r+1) θ ν) (tail:∀j,(s j.succ).val=(t j).val)
  (row:∀j,(s j).val.1=(s 0).val.1 → j=0) (col:∀j,(s j).val.2=(s 0).val.2 → j=0)

include tail row col in
theorem isolated_skew_character (g:Equiv.Perm (Fin (r+1))) :
    (skewSpecht s).toRepresentation.character g =
      ∑j:Fin (r+1), if g j=j then (skewSpecht t).toRepresentation.character (cross g j) else 0 := by
  let W := (skewSpecht t).toSubmodule
  let e:=slotModel t s tail row col
  let F:=e.symm.conj ((skewSpecht s).toRepresentation g)
  have act (f:Fin (r+1)→W) (j:Fin (r+1)) :
      F f j = (skewSpecht t).toRepresentation (cross g (g.symm j)) (f (g.symm j)) := by
    change e.symm ((skewSpecht s).toRepresentation g (e f)) j=_
    rw [slotModel_action t s tail row col]
    exact congrFun (e.symm_apply_apply _) j
  change LinearMap.trace ℂ _ ((skewSpecht s).toRepresentation g)=_
  rw [←LinearMap.trace_conj' _ e.symm]
  change LinearMap.trace ℂ (Fin (r+1)→W) F=_
  rw [trace_pi_blocks]
  apply Finset.sum_congr rfl;intro j _
  by_cases hj:g j=j
  · have hs : g.symm j=j := g.symm_apply_eq.mpr hj.symm
    rw [ite_eq_left hj]
    change LinearMap.trace ℂ W _=LinearMap.trace ℂ W _
    congr 1;apply LinearMap.ext;intro v
    change F (Pi.single j v) j=_
    simp [act,hs]
  · have hs : g.symm j≠j := fun h=>hj (g.symm_apply_eq.mp h).symm
    rw [ite_eq_right hj]
    have z: (LinearMap.proj j).comp (F.comp (LinearMap.single ℂ (fun _:Fin (r+1)=>W) j))=0 := by
      apply LinearMap.ext;intro v
      change F (Pi.single j v) j=0
      simp [act,hs]
    rw [z,map_zero]

#print axioms isolated_skew_character
end
end KiwiLean.S0047.CriticalHook
