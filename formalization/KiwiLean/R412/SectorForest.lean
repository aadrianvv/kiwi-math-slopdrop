import KiwiLean.R412.Sectors
import KiwiLean.R412.IntervalCut

/-!
# R412: the star at each tag is an actual interval forest

Short edge cuts are pulled back from the corresponding short
tree. Each outward edge separates its private external end.
The same reasoning shows that the star is connected on its
incident vertices, and every other tag sees a shared edge
at most once.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

namespace Sectors

variable [Fintype E] (P : H.Sectors S C) {c : C}

def star (c : C) := univ.filter (P.atNode c)

theorem mem_star : e ∈ P.star c ↔ P.atNode c e :=
  mem_filter.trans (and_iff_right (mem_univ e))

theorem apart (he : e ∈ P.star c) (hd : P.atNode (P.tag v) e) (hv : P.tag v ≠ c) :
    ∀ f ∈ (P.star c).erase e, H.src f ≠ v ∧ H.dst f ≠ v := by
  intro f hf
  obtain ⟨hn,hf⟩ := mem_erase.mp hf
  have hh : ¬P.atNode (P.tag v) f :=
    fun h => hn (P.far_name hv.symm (P.mem_star.mp hf) h (P.mem_star.mp he) hd)
  exact ⟨fun h => hh (.inl (congrArg P.tag h)),fun h => hh (.inr (congrArg P.tag h))⟩

theorem acyclic (c : C) : H.Forest (P.star c) := by
  intro e he h
  have hc := P.mem_star.mp he
  by_cases hs : e ∈ S
  · obtain ⟨hu,hv⟩ := P.short_ends hc hs
    apply P.forest e hs
    intro Q hQ
    have hh := h (fun u => Q (P.collapse c u)) (by
      intro f hf
      obtain ⟨hn,hf⟩ := mem_erase.mp hf
      have hh := P.mem_star.mp hf
      change Q (P.collapse c (H.src f)) ↔ Q (P.collapse c (H.dst f))
      by_cases hg : f ∈ S
      · obtain ⟨hx,hy⟩ := P.short_ends hh hg
        rw [P.collapse_here hx,P.collapse_here hy]
        exact hQ f (mem_erase.mpr ⟨hn,hg⟩)
      rw [P.collapse_long hh hg])
    rwa [P.collapse_here hu,P.collapse_here hv] at hh
  have hh (v : V) (hv : P.atNode (P.tag v) e) (hne : P.tag v ≠ c) :
      H.src e = v ↔ H.dst e = v := by
    refine h (fun u => u = v) ?_
    intro f hf
    exact iff_of_false (P.apart he hv hne f hf).1 (P.apart he hv hne f hf).2
  rcases hc with hu|hv
  · have hn := P.outside e hs
    have hm := hh (H.dst e) (.inr rfl) (fun ht => hn (hu.trans ht.symm))
    exact hn (congrArg P.tag (hm.mpr rfl))
  have hn := P.outside e hs
  have hm := hh (H.src e) (.inl rfl) (fun ht => hn (ht.trans hv.symm))
  exact hn (congrArg P.tag (hm.mp rfl).symm)

theorem linked (hu : P.tag u = c) (hv : P.tag v = c) :
    H.Linked (P.star c) u v := by
  have hh := (P.fibre u v).mp (hu.trans hv.symm)
  intro Q hQ
  have ht := hh (fun x => P.tag x = c ∧ Q x) (by
    intro e he
    change P.tag (H.src e) = c ∧ Q (H.src e) ↔ P.tag (H.dst e) = c ∧ Q (H.dst e)
    rw [P.short he]
    exact and_congr_right fun h => hQ _ (P.mem_star.mpr (.inr h)))
  simpa only [hu,hv,true_and] using ht

theorem tip_link (he : e ∈ P.star c) :
    H.Linked (P.star c) (H.src e) (P.nearEnd c e) ∧ P.tag (P.nearEnd c e) = c := by
  unfold nearEnd
  split
  · exact ⟨.refl _,by assumption⟩
  next h => exact ⟨.edge he,(P.mem_star.mp he).resolve_left h⟩

theorem corners (he : e ∈ P.star c) (hf : f ∈ P.star c) :
    H.Linked (P.star c) (H.src e) (H.src f) := by
  obtain ⟨hh,ht⟩ := P.tip_link he
  obtain ⟨hh',ht'⟩ := P.tip_link hf
  exact hh.trans ((P.linked ht ht').trans hh'.symm)

end Sectors
end Diagram
end KiwiLean.R412.Routing
