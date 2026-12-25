import KiwiLean.R404.RingCanonicalDiskRim
import KiwiLean.R398.KSHexBoundary
/-! The canonical single-hexagon lattice disks have a single simple exposed
honeycomb cycle, with no supplied root, no contour assumption, and both
coordinates of BOTH ends of each rim side on the genuine domain boundary. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open Set KiwiLean.R404.Triangular
open scoped Classical
def HasAllRimCycle {V:Set Site}(fin:V.Finite):Prop:=
 letI : Fintype V:=fin.fintype
 ∃root:Vertex V,∃p:((graph V).selected (exposedBits V).val).Walk root root,
    p.IsCycle ∧ ∀x:Vertex V,x∈p.support ↔MeetsBoundary x
theorem real_boundary_cycle {V:Set Site}(dom:Domain V):HasAllRimCycle dom.1:=by
 classical
 let : Fintype V:=dom.1.fintype
 let F:=dom.1.toFinset
 have mem (x:Site):x∈F↔x∈V:=by simp [F]
 obtain ⟨x,xe,top⟩:=Finset.exists_max_image F euclideanRadius ⟨0,(mem _).mpr dom.2.1⟩
 have vx:x∈V:=(mem _).mp xe
 obtain ⟨y,adj,lt⟩:=outward x
 have off:y∉V:=fun h=>lt.not_ge (top y ((mem y).mpr h))
 obtain ⟨m,hm⟩:=adjacent_faces adj
 have cut:(face₀ m∈V ∧ face₁ m∉V) ∨ (face₁ m∈V ∧ face₀ m∉V):=by
   rcases hm with h|h
   · exact Or.inl ⟨h.1.symm ▸ vx,h.2.symm ▸ off⟩
   · exact Or.inr ⟨h.2.symm ▸ vx,h.1.symm ▸ off⟩
 let e:Edge V:=half (cut.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)) false
 have on:(exposedBits V).val e=1:=(exposedBits_one_iff e).mpr cut
 exact ⟨right e,exposed_cycle dom (show MeetsBoundary (right e) from ⟨e,Or.inr rfl,on⟩)⟩
theorem roundedDisk_exposed_cycle (r:ℝ):
 HasAllRimCycle (Clock.roundedDisk_domain r).1:=real_boundary_cycle (Clock.roundedDisk_domain r)
#print axioms roundedDisk_exposed_cycle
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
