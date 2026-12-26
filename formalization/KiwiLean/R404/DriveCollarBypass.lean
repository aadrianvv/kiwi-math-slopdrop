import KiwiLean.R404.DriveCollarGate

/-! When a domain contains a connected monochrome collar, a path
with both endpoints outside the collar's interior can be realized
without entering that interior. This holds for both colors. -/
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

structure Ring (B V : Set Site) (ν : Config) : Prop where
  dom : Domain B
  inner : B ⊆ V
  edge : wall B ⊆ openSites ν ∩ V

theorem ring (d : Domain V) (ne : (core V ω).Nonempty) :
    Ring (core V ω) V (flipColors ω) := by
  obtain ⟨x,hx⟩ := ne
  have zero : 0 ∈ region V Vᶜ ω := by
    rw [full d]
    exact Walk.refl (show Walk (KiwiLean.R398.Arm.residual V ω) 0 x from hx).1
  have b := region_domain d disjoint_compl_right zero
  rw [full d] at b
  exact ⟨b,core_subset _ _,fun _ m => colored m⟩

namespace Ring
variable (r : Ring B V ν)
include r

theorem extend {U : Set Site} (sub : V ⊆ U) : Ring B U ν :=
  ⟨r.dom,r.inner.trans sub,r.edge.trans (inter_subset_inter Subset.rfl sub)⟩

theorem bypass (hx : x ∉ B) (hy : y ∉ B) (mono : ω = ν ∨ ω = flipColors ν) :
    Walk (openSites ω ∩ V) x y ↔ Walk (openSites ω ∩ (V \ B)) x y := by
  let A := openSites ω ∩ (V \ B)
  have first {x y : Site} (out : x ∉ B) (w : Walk (openSites ω ∩ V) x y) :
      Walk A x y ∨ ∃ z ∈ wall B, Walk A x z := by
    rcases w.stay_or_first_exit (show x ∈ Bᶜ from out) with path|⟨u,v,path,ad,_,mem⟩
    · exact Or.inl (path.mono (V:=A) fun _ m => ⟨m.1.1,m.1.2,m.2⟩)
    exact Or.inr ⟨u,⟨path.target_mem.2,v,not_not.mp mem,adjacent_symm ad⟩,
      path.mono (V:=A) fun _ m => ⟨m.1.1,m.1.2,m.2⟩⟩
  refine ⟨fun w => ?_,fun w => w.mono (V:=openSites ω ∩ V) fun _ m => ⟨m.1,m.2.1⟩⟩
  rcases first hx w with done|⟨u,hu,path⟩
  · exact done
  rcases first hy (walk_reverse w) with done|⟨v,hv,back⟩
  · exact walk_reverse done
  rcases mono with rfl|rfl
  · have sub : wall B ⊆ A := fun _ h => ⟨(r.edge h).1,(r.edge h).2,h.1⟩
    exact (path.trans ((connected r.dom hu hv).mono sub)).trans (walk_reverse back)
  have no := path.target_mem.1
  change (!ν u) = true at no
  simp [show ν u = true from (r.edge hu).1] at no

#print axioms bypass
end Ring

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
