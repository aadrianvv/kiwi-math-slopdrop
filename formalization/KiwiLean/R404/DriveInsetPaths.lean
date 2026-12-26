import KiwiLean.R404.DriveInsetLinks

/-! Transfer an entire monochromatic walk through all disjoint holes
at once. Until an excursion exits its hole, keep its entry edge. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Inset
open White

variable {m w : ℕ}

open PivotalAngle Boundary KS.Hex RimDuality

variable {V : Set Site}

def waiting (n m w : ℕ) (V : Set Site) (b : Bool) (ω ν : Config) (x y : Site) :=
  y ∈ seam n m w ∧ Walk (V ∩ bit ν b) x y ∨
    ∃ c i z, hole n m w c ⊆ V ∧ Walk (V ∩ bit ν b) x i ∧
      Exposed (hole n m w c) z i ∧ Walk (hole n m w c ∩ bit ω b) z y

theorem replace (g : Gap n m w)
    (same : ∀ t ∈ V, t ∈ seam n m w → ω t = ν t)
    (full : ∀ {t c}, t ∈ hole n m w c → t ∈ V → hole n m w c ⊆ V)
    (lift : ∀ c, hole n m w c ⊆ V → Link (hole n m w c) b ω ν)
    (s : x ∈ seam n m w) (t : y ∈ seam n m w)
    (p : Walk (V ∩ bit ω b) x y) : Walk (V ∩ bit ν b) x y := by
  obtain ⟨a,path⟩ := p
  have move {x : Site} (i : x ∈ V ∩ bit ω b) (h : x ∈ seam n m w) : x ∈ V ∩ bit ν b :=
    ⟨i.1,(same _ i.1 h).symm.trans i.2⟩
  suffices waiting n m w V b ω ν x y by
    rcases this with ok|⟨c,_,_,_,_,_,old⟩
    · exact ok.2
    exact False.elim (t (mem_iUnion.mpr ⟨c,old.target_mem.1⟩))
  clear t
  induction path with
  | refl => exact Or.inl ⟨s,Walk.refl (move a s)⟩
  | @tail y t _ edge ih =>
    obtain ⟨e,j⟩ := edge
    rcases ih with ⟨r,h⟩|⟨c,i,z,sub,h,incoming,old⟩
    · by_cases visible : t ∈ seam n m w
      · exact Or.inl ⟨visible,h.tail e (move j visible)⟩
      obtain ⟨c,u⟩ := mem_iUnion.mp (not_not.mp visible)
      exact Or.inr ⟨c,y,t,full u j.1,h,
        ⟨u,fun inside => r (mem_iUnion.mpr ⟨c,inside⟩),adjacent_symm e⟩,Walk.refl ⟨u,j.2⟩⟩
    by_cases inside : t ∈ hole n m w c
    · exact Or.inr ⟨c,i,z,sub,h,incoming,old.tail e ⟨inside,j.2⟩⟩
    have r := outside g old.target_mem.1 e inside
    have piece := (lift c sub incoming ⟨old.target_mem.1,inside,e⟩ old).mono
      (inter_subset_inter sub Subset.rfl)
    exact Or.inl ⟨r,((h.tail (adjacent_symm incoming.adj) piece.1).trans piece).tail e (move j r)⟩

#print axioms replace

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
