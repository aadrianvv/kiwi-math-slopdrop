import KiwiLean.R398.CardyPower

/-!
# One literal tile revelation preserves the auxiliary crossing

Keep the origin component after deleting a tile incident to the source
arc. At a white step add the contacts with that tile to the available
sources. At a black step keep only the old sources. No hypothesis about
the colors of the target marks or of a discarded component is used.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def keep (V : Set Site) (p : Site) := {x | Walk (V \ {p}) 0 x}

theorem keep_mem {V : Set Site} {p x : Site} (h : x ∈ keep V p) : x ∈ V ∧ x ≠ p :=
  Walk.target_mem h

theorem keep_adjacent {V : Set Site} {p x y : Site} (h : x ∈ keep V p)
    (adj : adjacent x y) (hy : y ∈ V) (ne : y ≠ p) : y ∈ keep V p :=
  Walk.tail h adj ⟨hy,ne⟩

structure Reveal (Q R : Quad) (p : Site) (white : Bool) : Prop where
  tile : p ∈ Q.sites
  incident : p ∈ Q.source
  kept : R.sites = keep Q.sites p
  survives : Q.target ∩ Q.sites ⊆ R.sites
  target : ∀ x ∈ R.sites, x ∈ R.target ↔ x ∈ Q.target
  source : ∀ x ∈ R.sites, x ∈ R.source ↔ x ∈ Q.source ∨ (white = true ∧ adjacent p x)

namespace Reveal

variable {Q R : Quad} {p : Site} {white : Bool} (step : Reveal Q R p white)
include step

theorem subset : R.sites ⊆ Q.sites := by
  rw [step.kept]
  exact fun _ h => (keep_mem h).1

theorem remove : p ∉ R.sites := by
  rw [step.kept]
  exact fun h => (keep_mem h).2 rfl

theorem forward {ω : Config} (color : ω p = white) {x y : Site} (start : x ∈ Q.source)
    (path : Walk (openSites ω ∩ Q.sites) x y) (last : y ∈ R.sites) :
    ∃ z ∈ R.source, Walk (openSites ω ∩ R.sites) z y := by
  obtain ⟨inside,path⟩ := path
  induction path with
  | refl => exact ⟨x,(step.source x last).mpr (Or.inl start),Walk.refl ⟨inside.1,last⟩⟩
  | @tail a b prev edge ih =>
    have ha := Walk.target_mem (show Walk (openSites ω ∩ Q.sites) x a from ⟨inside,prev⟩)
    by_cases eq : a = p
    · subst a
      exact ⟨b,(step.source b last).mpr (Or.inr ⟨color.symm.trans ha.1,edge.1⟩),
        Walk.refl ⟨edge.2.1,last⟩⟩
    · have kept : a ∈ R.sites := by
        rw [step.kept] at last ⊢
        exact keep_adjacent last (adjacent_symm edge.1) ha.2 eq
      obtain ⟨z,hz,w⟩ := ih kept
      exact ⟨z,hz,w.tail edge.1 ⟨edge.2.1,last⟩⟩

theorem preserve {ω : Config} (color : ω p = white) :
    ω ∈ Q.event ↔ ω ∈ R.event := by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    have mem : y ∈ R.sites := step.survives ⟨hy,path.target_mem.2⟩
    obtain ⟨z,hz,w⟩ := step.forward color hx path mem
    exact ⟨z,hz,y,(step.target y mem).mpr hy,w⟩
  · rintro ⟨x,hx,y,hy,path⟩
    have w : Walk (openSites ω ∩ Q.sites) x y :=
      path.mono (V := openSites ω ∩ Q.sites) fun _ h => ⟨h.1,step.subset h.2⟩
    have t := (step.target y path.target_mem.2).mp hy
    rcases (step.source x path.1.2).mp hx with old|⟨yes,e⟩
    · exact ⟨x,old,y,t,w⟩
    · have inside : p ∈ openSites ω ∩ Q.sites := ⟨color.trans yes,step.tile⟩
      exact ⟨p,step.incident,y,t,((Walk.refl inside).tail e w.1).trans w⟩

end Reveal

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
