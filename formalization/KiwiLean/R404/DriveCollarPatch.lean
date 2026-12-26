import KiwiLean.R404.DriveCollarSplit

/-! A patch formula valid on every board containing the collar. The
first and second terms only concern the interior and exterior separately.
The last term joins their boundary contacts through the monochrome ring. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

variable {P Q : Set Site}

def contact (V B P : Set Site) (ω : Config) :=
  ∃ x ∈ P, ∃ z ∈ wall B, Walk (openSites ω ∩ V) x z

theorem avoids (w : Walk (openSites ω ∩ V ∩ (wall B)ᶜ) x y) :
    Walk (openSites ω ∩ B) x y ∨ Walk (openSites ω ∩ (V \ B)) x y := by
  by_cases hx : x ∈ B
  · rcases w.stay_or_first_exit hx with h|⟨u,v,path,ad,m,out⟩
    · exact Or.inl (h.mono (V:=openSites ω ∩ B) (fun _ m => ⟨m.1.1.1,m.2⟩))
    exact (m.2 ⟨out,u,path.target_mem.2,ad⟩).elim
  rcases w.stay_or_first_exit (show x ∈ Bᶜ from hx) with h|⟨u,v,path,ad,_,mem⟩
  · exact Or.inr (h.mono (V:=openSites ω ∩ (V \ B)) fun _ m => ⟨m.1.1.1,m.1.1.2,m.2⟩)
  exact (path.target_mem.1.2 ⟨path.target_mem.2,v,not_not.mp mem,adjacent_symm ad⟩).elim

theorem patch (r : Ring B V ν) (col : ω = ν ∨ ω = flipColors ν) :
    link V P Q ω ↔ link B P Q ω ∨ link (V \ B) P Q ω ∨ contact V B P ω ∧ contact V B Q ω := by
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    rcases w.avoids_or_visits (D:=wall B) with h|⟨z,hz,path⟩
    · rcases avoids h with u|u
      · exact Or.inl ⟨x,hx,y,hy,u⟩
      exact Or.inr (Or.inl ⟨x,hx,y,hy,u⟩)
    exact Or.inr (Or.inr ⟨⟨x,hx,z,hz,path⟩,y,hy,z,hz,(walk_reverse w).trans path⟩)
  rintro (⟨x,p,y,q,w⟩|⟨x,p,y,q,w⟩|⟨⟨x,p,z,hz,path⟩,y,q,t,ht,back⟩)
  · exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl r.inner)⟩
  · exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩
  rcases col with rfl|rfl
  · exact ⟨x,p,y,q,(path.trans ((connected r.dom hz ht).mono r.edge)).trans (walk_reverse back)⟩
  have no := path.target_mem.1
  change (!ν z) = true at no
  simp [show ν z = true from (r.edge hz).1] at no

theorem no_contact (r : Ring B V ν) : ¬ contact V B P (flipColors ν) := by
  rintro ⟨x,_,z,hz,path⟩
  have no := path.target_mem.1
  change (!ν z) = true at no
  simp [show ν z = true from (r.edge hz).1] at no

theorem contact_iff (r : Ring B V ν) :
    contact V B P ν ↔ reaches B P ν ∨ enters V B P ν := by
  constructor
  · rintro ⟨x,p,z,hz,path⟩
    by_cases h : x ∈ B
    · exact Or.inl ⟨x,⟨p,h⟩,(stays_or_wired h path).resolve_left fun w => hz.1 w.target_mem.2⟩
    exact Or.inr ⟨x,p,z,hz,(r.bypass h hz.1 (Or.inl rfl)).mp path⟩
  rintro (⟨x,⟨p,h⟩,w⟩|⟨x,p,z,hz,w⟩)
  · obtain ⟨z,hz,path⟩ := to_wall h w
    exact ⟨x,p,z,hz,path.mono (union_subset (inter_subset_inter Subset.rfl r.inner) r.edge)⟩
  exact ⟨x,p,z,hz,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩

#print axioms patch
#print axioms contact_iff

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
