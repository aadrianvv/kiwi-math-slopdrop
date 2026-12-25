import KiwiLean.R404.RingWiredExterior
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Bounded

/-! The finite object in Camia--Conijn--Kiss, Theorem 7.1: all connected
components in the room with closed boundary condition, with a cutoff
in the actual physical metric (not a surrogate lattice diameter). The
test of two separated open ports is exactly the original lattice walk.
Neither two distinct touching clusters nor a wired boundary is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead.CCKRoom
open Set Metric TopologicalSpace
open scoped Classical
variable {E : Type*} [MetricSpace E]

def component (W : Set Site) (x : Site) : Set Site := {y | Walk W x y}

theorem finite_component {W : Set Site} (fw : W.Finite) (x : Site) : (component W x).Finite :=
  fw.subset (fun _ q => (show Walk W x _ from q).target_mem)

def large (place : Site → E) (W : Set Site) (d : ℝ) (x : Site) : Prop :=
  x∈W ∧ d ≤ diam (place '' component W x)

def piece (place : Site → E) (W : Set Site) (fw : W.Finite) (d : ℝ)
    (x : {z // large place W d z}) : NonemptyCompacts E :=
  ⟨⟨place '' component W x.val,((finite_component fw x.val).image place).isCompact⟩,
    ⟨place x.val,x.val,Walk.refl x.property.1,rfl⟩⟩

def roomBag (place : Site → E) (W : Set Site) (fw : W.Finite) (d : ℝ) :
    Compacts (NonemptyCompacts E) := by
  let G := {z | large place W d z}
  have fg : G.Finite := fw.subset (fun _ h=>h.1)
  letI : Fintype {x // large place W d x} := fg.fintype
  exact ⟨Set.range (piece place W fw d),(Set.finite_range _).isCompact⟩

theorem literal_ports (place : Site → E) (W : Set Site) (fw : W.Finite) (d : ℝ) (A B : Set E)
    (apart : ∀ a∈A, ∀ b∈B, d ≤ dist a b) :
    across W (place ⁻¹' A) (place ⁻¹' B) ↔
      ∃ V∈roomBag place W fw d, ((V : Set E)∩A).Nonempty ∧ ((V : Set E)∩B).Nonempty := by
  constructor
  · rintro ⟨x,xa,y,yb,w⟩
    have ax : x∈component W x := Walk.refl w.1
    have ay : y∈component W x := w
    have xi : place x ∈ place '' component W x := mem_image_of_mem _ ax
    have yi : place y ∈ place '' component W x := mem_image_of_mem _ ay
    have high := (apart _ xa _ yb).trans (dist_le_diam_of_mem ((finite_component fw x).image place).isBounded xi yi)
    let seed : {z // large place W d z} := ⟨x,w.1,high⟩
    exact ⟨piece place W fw d seed,⟨seed,rfl⟩,⟨place x,xi,xa⟩,⟨place y,yi,yb⟩⟩
  · rintro ⟨V,⟨z,rfl⟩,⟨v,⟨x,wx,rfl⟩,ax⟩,⟨q,⟨y,wy,rfl⟩,by'⟩⟩
    exact ⟨x,ax,y,by',(show Walk W z.val x from wx).symm.trans wy⟩

#print axioms literal_ports
end KiwiLean.R404.Triangular.RimRead.CCKRoom
end
