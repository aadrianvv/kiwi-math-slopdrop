import KiwiLean.R412.SearchRecoveredCatalogue
import KiwiLean.R412.TrialLayout

/-! Port identities, junction labels and extension bits on the accepted
scheme are exactly those of the geometric cut catalogue. Every proof is
transported; the endpoint coordinates, port vertices and flags are not
changed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.LocalComparison
open Adaptive
variable {X J K I F E B C L M : Type} [Fintype L] [Fintype M]
  {R : Scheme X J I B L E} {A : Scheme X K F C M E} {i : C ≃ B} {j : L ≃ M}
  (G : LocalComparison R A i j) {V : A.Catalogue} (N : V.Junctions)

def junctions : (G.catalogue V).Junctions where
  node c v := N.node (i.symm c) v
  tag c v h := (G.chart.tag _).trans ((congrArg i (N.tag (i.symm c) v h)).trans (i.apply_symm_apply _))
  aux c v h := (G.aux _).mpr (N.aux (i.symm c) v h)
  clear c v h f := N.clear (i.symm c) v h f
  site c v h f := by
    let P := V.panel (i.symm c)
    let e := P.S.name f
    change (R.ruler e).sameSite (N.node (i.symm c) v)
      (if P.S.cut.side f v=P.S.reverse f then (R.ruler e).left else (R.ruler e).right)
    have H := N.site (i.symm c) v h f
    simp only [Ruler.sameSite,(G.read e).tie,(G.read e).left,(G.read e).right]
    exact H

theorem onPort (e : E) (x : X) : (G.junctions N).onPort e x ↔ N.onPort e x := by
  constructor
  · rintro ⟨c,v,hi,hx,f,hf,he⟩
    exact ⟨i.symm c,v,hi,hx,f,hf,he⟩
  rintro ⟨d,v,hi,hx,f,hf,he⟩
  obtain ⟨c,rfl⟩ := i.symm.surjective d
  exact ⟨c,v,hi,hx,f,hf,he⟩

def ports (P : N.Ports) : (G.junctions N).Ports where
  internal := P.internal
  start e := (G.onPort N e _).mpr ((G.read e).left.symm ▸ P.start e)
  finish e h := by
    obtain ⟨hp,ne⟩ := P.finish e h
    rw [(G.read e).right,(G.read e).left]
    exact ⟨(G.onPort N e _).mpr hp,ne⟩
  only e x h := by
    rw [(G.read e).left,(G.read e).right]
    exact P.only e x ((G.onPort N e x).mp h)

#print axioms junctions
#print axioms onPort
#print axioms ports
end KiwiLean.R412.Routing.Scheme.LocalComparison
