import KiwiLean.R398.KSHexShoreLanes
import KiwiLean.R398.KSHexBoundaryValues

/-! # Fourth-pair colored walk bridges
The affine offset for the exterior coloring is supported only on
exposed halves. A verified boundary tag sphere gives exact disorder
parity and lifts a matched interface to a real monochromatic crossing. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Relation KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

namespace ArcLabels

variable {V : Set Site} (L : ArcLabels V)

def offset (e : Edge V) : ZMod 2 := if exposedMid V e.val.1 then hue (L.tag e) else 0

theorem bits_eq {χ : V → ZMod 2} : L.bits χ=colorDiff χ+L.offset := by
  funext e
  have inv₀ : face e.val.1 false=face₀ e.val.1 := rfl
  have inv₁ : face e.val.1 true=face₁ e.val.1 := rfl
  have both_iff (b₀ : face₀ e.val.1∈V) (b₁ : face₁ e.val.1∈V) : ¬exposedMid V e.val.1 := by
    rintro ⟨b,_,h⟩
    cases b
    · exact h b₁
    · exact h b₀
  rcases e.property with b₀|b₁
  · by_cases b₁ : face₁ e.val.1∈V
    · simp [bits,edgeHue,inv₀,inv₁,colorDiff,extColors,offset,b₀,b₁,both_iff b₀ b₁]
    · have h : exposedMid V e.val.1 := ⟨false,b₀,b₁⟩
      simp [bits,edgeHue,inv₀,inv₁,colorDiff,extColors,offset,b₀,b₁,h]
  · by_cases b₀ : face₀ e.val.1∈V
    · simp [bits,edgeHue,inv₀,inv₁,colorDiff,extColors,offset,b₀,b₁,both_iff b₀ b₁]
    · have h : exposedMid V e.val.1 := ⟨true,b₁,b₀⟩
      simp [bits,edgeHue,inv₀,inv₁,colorDiff,extColors,offset,b₀,b₁,h]
      exact add_comm _ _

theorem terminal_projection {χ : V → ZMod 2} {color : ZMod 2} {e f : Edge V}
    (same : e.val.1=f.val.1) (exp : exposedMid V f.val.1) (hc : hue (L.tag f)=color)
    (on : L.bits χ e=1) :
    ShoreStep (region χ color) (L.shores color) (.bank (whichBank (L.tag f))) (L.projected χ color e) ∧
    ShoreStep (region χ color) (L.shores color) (L.projected χ color e) (.bank (whichBank (L.tag f))) := by
  let i := L.chosen χ color e
  have huee : L.edgeHue χ e i=color := L.chosen_color on
  change _ ∧ _
  unfold projected
  by_cases inside : face e.val.1 i∈V
  · rw [ite_eq_left inside]
    have siteIn : face e.val.1 i∈L.contact (L.tag f) := by
      rw [same] at inside ⊢
      exact L.touches f exp i inside
    have bankIn : face e.val.1 i∈L.shores color (whichBank (L.tag f)) := by
      have A : arcOf color (whichBank (L.tag f))=L.tag f := by rw [← hc,arcOf_hue]
      change face e.val.1 i∈L.contact (arcOf color (whichBank (L.tag f)))
      rwa [A]
    have openMem : face e.val.1 i∈region χ color := by
      refine ⟨inside,?_⟩
      change extColors χ (face e.val.1 i)=color
      simpa [extColors,edgeHue,inside] using huee
    exact ⟨.land bankIn openMem,.leave bankIn openMem⟩
  · rw [ite_eq_right inside]
    have huee' : hue (L.tag e)=color := by
      rwa [edgeHue,dite_eq_right inside] at huee
    have eq := L.mid_same_hue e f same (same.symm ▸ exp) (huee'.trans hc.symm)
    rw [eq]
    exact ⟨.same _,.same _⟩

theorem selected_bank_crossing {χ : V → ZMod 2} {color : ZMod 2} {m n : Mid}
    {hm : Active V m} {hn : Active V n}
    (r : ((graph V).selected (L.bits χ)).Reachable (middleVertex hm) (middleVertex hn))
    {e f : Edge V} (em : e.val.1=m) (fn : f.val.1=n)
    (eCut : exposedMid V e.val.1) (fCut : exposedMid V f.val.1)
    (eColor : hue (L.tag e)=color) (fColor : hue (L.tag f)=color)
    (first : whichBank (L.tag e)=false) (last : whichBank (L.tag f)=true)
    (distinct : m≠n) :
    SitesAcross (region χ color) (L.shores color) := by
  obtain ⟨p,_⟩ := r.exists_isPath
  have pn : ¬p.Nil := fun pn => distinct (middleVertex_inj pn.eq)
  obtain ⟨y,hy⟩ := SimpleGraph.mem_support_of_mem_walk_support p pn p.start_mem_support
  obtain ⟨z,hz⟩ := SimpleGraph.mem_support_of_mem_walk_support p pn p.end_mem_support
  obtain ⟨a,la,sa⟩ := hy
  obtain ⟨b,lb,sb⟩ := hz
  have aM := (incident_at_mid (show (middleVertex hm).val=Sum.inr m from rfl)).mp
    ((graph V).joins_incident la).1
  have bM := (incident_at_mid (show (middleVertex hn).val=Sum.inr n from rfl)).mp
    ((graph V).joins_incident lb).1
  have start := (L.terminal_projection (aM.trans em.symm) eCut eColor sa).1
  have stop := (L.terminal_projection (bM.trans fn.symm) fCut fColor sb).2
  rw [first] at start
  rw [last] at stop
  exact wired_crossing_iff.mp ((ReflTransGen.single start).trans
    ((L.selected_projection_walk color p ((graph V).joins_incident la).1
      ((graph V).joins_incident lb).1 sa sb).tail stop))

#print axioms bits_eq
#print axioms selected_bank_crossing

end ArcLabels
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
