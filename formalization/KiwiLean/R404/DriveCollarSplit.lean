import KiwiLean.R404.DriveCollarBypass
import KiwiLean.R404.DriveCollarCross

/-! Any two-terminal crossing of either color can be decided by
separate interior and exterior connection data at the random collar.
The terminals may be disconnected, and may straddle that collar. -/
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

def link (V P Q : Set Site) (ω : Config) :=
  ∃ x ∈ P, ∃ y ∈ Q, Walk (openSites ω ∩ V) x y

def enters (V B P : Set Site) (ω : Config) :=
  ∃ x ∈ P, entrance V B ω x

def reaches (B P : Set Site) (ω : Config) :=
  ∃ x ∈ P ∩ B, x ∈ wired B ω

theorem link_comm : link V P Q ω ↔ link V Q P ω :=
  ⟨by rintro ⟨x,hx,y,hy,w⟩;exact ⟨y,hy,x,hx,walk_reverse w⟩,
   by rintro ⟨y,hy,x,hx,w⟩;exact ⟨x,hx,y,hy,walk_reverse w⟩⟩

theorem bypass (dom : Domain V) (xout : x ∉ core V ω) (yout : y ∉ core V ω)
    (col : ν = ω ∨ ν = flipColors ω) :
    Walk (openSites ν ∩ V) x y ↔ Walk (openSites ν ∩ (V \ core V ω)) x y := by
  by_cases ne : (core V ω).Nonempty
  · have rev : flipColors (flipColors ω) = ω := by funext z;simp [flipColors]
    exact (ring dom ne).bypass xout yout (by rw [rev];exact col.symm)
  rw [Set.not_nonempty_iff_eq_empty.mp ne,sdiff_empty]

theorem same_split (dom : Domain V) :
    link V P Q ω ↔ link (core V ω) P Q ω ∨ link (V \ core V ω) P Q ω := by
  constructor
  · rintro ⟨x,p,y,q,w⟩
    by_cases h : x ∈ core V ω
    · exact Or.inl ⟨x,p,y,q,(sealed h).mp w⟩
    have j : y ∉ core V ω := fun m => h ((sealed m).mp (walk_reverse w)).target_mem.2
    exact Or.inr ⟨x,p,y,q,(bypass dom h j (Or.inl rfl)).mp w⟩
  rintro (⟨x,p,y,q,w⟩|⟨x,p,y,q,w⟩)
  · exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl (core_subset _ _))⟩
  exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩

theorem other_split (dom : Domain V) :
    let B := core V ω
    let ν := flipColors ω
    link V P Q ν ↔ link B P Q ν ∨ link (V \ B) P Q ν ∨
      reaches B P ν ∧ reaches B Q ν ∨ reaches B P ν ∧ enters V B Q ν ∨
        enters V B P ν ∧ reaches B Q ν := by
  intro B ν
  constructor
  · rintro ⟨x,p,y,q,w⟩
    by_cases h : x ∈ B
    · by_cases j : y ∈ B
      · rcases (two_inside dom h j).mp w with path|⟨a,b⟩
        · exact Or.inl ⟨x,p,y,q,path⟩
        exact Or.inr (Or.inr (Or.inl ⟨⟨x,⟨p,h⟩,a⟩,y,⟨q,j⟩,b⟩))
      obtain ⟨a,b⟩ := (one_inside dom h j).mp w
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨x,⟨p,h⟩,a⟩,y,q,b⟩)))
    by_cases j : y ∈ B
    · obtain ⟨a,b⟩ := (one_inside dom j h).mp (walk_reverse w)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨x,p,b⟩,y,⟨q,j⟩,a⟩)))
    exact Or.inr (Or.inl ⟨x,p,y,q,(bypass dom h j (Or.inr rfl)).mp w⟩)
  rintro (⟨x,p,y,q,w⟩|⟨x,p,y,q,w⟩|⟨⟨x,⟨p,h⟩,a⟩,y,⟨q,j⟩,b⟩|
    ⟨⟨x,⟨p,h⟩,a⟩,y,q,z,hz,w⟩|⟨⟨x,p,z,hz,w⟩,y,⟨q,j⟩,b⟩)
  · exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl (core_subset _ _))⟩
  · exact ⟨x,p,y,q,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩
  · exact ⟨x,p,y,q,joined dom h j a b⟩
  · exact ⟨x,p,y,q,(one_inside dom h w.1.2.2).mpr ⟨a,z,hz,w⟩⟩
  exact ⟨x,p,y,q,walk_reverse ((one_inside dom j w.1.2.2).mpr ⟨b,z,hz,w⟩)⟩

#print axioms same_split
#print axioms other_split

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
