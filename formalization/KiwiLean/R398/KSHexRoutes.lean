import KiwiLean.R398.KSHexRim
import KiwiLean.R398.KSHexMidpoints
import KiwiLean.R398.ArmDomain

/-!
# Lifting a site walk to a honeycomb probe

Two neighboring hexagons share a midpoint on both perimeters. Glue
the confined perimeter routes successively, including at the first
and last midpoints. The unrestricted case also gives the auxiliary
route needed to normalize disorder fibres.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

variable {V S : Set Site} {p q : Site} {m n : Mid}

theorem face_link (hp : p ∈ V) (hq : q ∈ V) (sp : p ∈ S) (sq : q ∈ S)
    (e : adjacent p q) :
    PatchLink (graph V) (rim V S) (flag hp 0 false) (flag hq 0 false) := by
  obtain ⟨r,h|h⟩ := adjacent_faces e
  · have act : Active V r := Or.inl (h.1.symm ▸ hp)
    exact (flag_mid hp sp act (Or.inl h.1)).trans (flag_mid hq sq act (Or.inr h.2)).symm
  · have act : Active V r := Or.inr (h.2.symm ▸ hp)
    exact (flag_mid hp sp act (Or.inr h.2)).trans (flag_mid hq sq act (Or.inl h.1)).symm

theorem flag_walk (sub : S ⊆ V) (w : Walk S p q) (hp : p ∈ V) (hq : q ∈ V) :
    PatchLink (graph V) (rim V S) (flag hp 0 false) (flag hq 0 false) := by
  obtain ⟨start,path⟩ := w
  induction path with
  | refl => exact .refl (flag_patch hp start 0 false).source
  | @tail a b prev edge ih =>
    have inside := Walk.target_mem (show Walk S p a from ⟨start,prev⟩)
    exact (ih (sub inside)).trans (face_link _ hq inside edge.2 edge.1)

theorem rim_probe (hm : Active V m) (hn : Active V n)
    (sub : S ⊆ V) (w : Walk S p q) (start : face₀ m=p ∨ face₁ m=p)
    (stop : face₀ n=q ∨ face₁ n=q) :
    ∃ P : Probe (graph V) (middleVertex hm) (middleVertex hn), P.sites ⊆ rim V S := by
  have hp := sub w.1
  have hq := sub w.target_mem
  exact ((flag_mid hp w.1 hm start).symm.trans
    ((flag_walk sub w hp hq).trans (flag_mid hq w.target_mem hn stop))).probe

theorem Active.face_exists (h : Active V m) : ∃ p ∈ V, face₀ m=p ∨ face₁ m=p := by
  rcases h with l|r
  · exact ⟨_,l,Or.inl rfl⟩
  · exact ⟨_,r,Or.inr rfl⟩

theorem global_route (dom : Domain V) (hm : Active V m) (hn : Active V n) :
    ∃ es, Route (graph V) (middleVertex hm) (middleVertex hn) es := by
  obtain ⟨p,hp,start⟩ := hm.face_exists
  obtain ⟨q,hq,stop⟩ := hn.face_exists
  have w := (walk_reverse (dom.2.2.1 p hp)).trans (dom.2.2.1 q hq)
  obtain ⟨P,_⟩ := rim_probe hm hn (Subset.rfl) w start stop
  exact ⟨_,P.route⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
