import KiwiLean.R404.DriveCellDual
import KiwiLean.R404.DriveCellTrace
import KiwiLean.R404.TileCharts

/-! An order reversal for the full boundary relation of a domain.
Every increase in one color's exposed connectivity entails a decrease
in the other color's exposed connectivity, including diagonal terms. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open PivotalAngle Boundary KS.Hex

namespace RimDuality
variable {V A B : Set Site} {E : Pointed V} {x y i j : Site}

open Mosaic
variable {ω ν : Config} {b : Bool}

def Link (V : Set Site) (b : Bool) (ω ν : Config) :=
  ∀ ⦃x y i j⦄, Exposed V x i → Exposed V y j →
    Walk (V ∩ bit ω b) x y → Walk (V ∩ bit ν b) x y

theorem cover (ω : Config) (b : Bool) :
    V ⊆ (V ∩ bit ω (!b)) ∪ (V ∩ bit ω b) := by
  intro u m
  simp only [Set.mem_union,mem_inter_iff,m,bit,mem_ofPred_eq,true_and]
  cases b <;> cases ω u <;> simp

theorem apart (ω : Config) (b : Bool) :
    Disjoint (V ∩ bit ω (!b)) (V ∩ bit ω b) := by
  refine disjoint_left.mpr fun x u v => ?_
  have eq : (!b) = b := Eq.trans (Eq.symm u.2) v.2
  cases b <;> contradiction

theorem Link.reverse (h : Link V b ω ν) (dom : Domain V) : Link V (!b) ν ω := by
  obtain ⟨D⟩ := TileDomain.Mapping.domain_charts V dom
  let E : Pointed V := ⟨D,1,norm_one⟩
  have move {x y i j} (s : Exposed V x i) (t : Exposed V y j)
      (ord : E.offset (middle x i) ≤ E.offset (middle y j))
      (p : Walk (V ∩ bit ν (!b)) x y) : Walk (V ∩ bit ω (!b)) x y := by
    refine (exact_hex E inter_subset_left inter_subset_left (cover ω b) (apart ω b) s t ord).mpr ?_
    rintro ⟨u,v,q,⟨a,ha,hit⟩,⟨d,hd,last⟩⟩
    obtain ⟨r,o,e⟩ := E.exposed_at_angle q.1.1 hit
    obtain ⟨r',o',e'⟩ := E.exposed_at_angle q.target_mem.1 last
    exact (exact_hex E inter_subset_left inter_subset_left (cover ν b) (apart ν b) s t ord).mp p
      ⟨u,v,h ⟨q.1.1,o,e⟩ ⟨q.target_mem.1,o',e'⟩ q,⟨a,ha,hit⟩,⟨d,hd,last⟩⟩
  intro x y i j s t p
  rcases le_total (E.offset (middle x i)) (E.offset (middle y j)) with l|r
  · exact move s t l p
  exact walk_reverse (move t s r (walk_reverse p))

#print axioms Link.reverse

end RimDuality

end
end KiwiLean.R404.Triangular.Drive
