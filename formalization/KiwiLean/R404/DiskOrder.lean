import KiwiLean.R404.MixDiskSplice
import KiwiLean.R404.PivotalOpposition

/-! # The missing pairing of exposed last contacts

In any finite tile domain, among four distinct boundary sites at
least one of the three pairings cannot be joined by vertex-disjoint
walks. Midpoints of exposed edges avoid all corner ambiguity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open Nolin.Gates
open scoped Classical
open Real PivotalAngle KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open Cardy Boundary Banks KS.Hex

def joined (D : Set Site) (a c b d : Site) :=
  ∃ A B, A ⊆ D ∧ B ⊆ D ∧ Disjoint A B ∧ Walk A a c ∧ Walk B b d

theorem missing (charts : DomainCharts) {D : Set Site} (dom : Domain D)
    {x y : Fin 4 → Site} (edge : ∀ i, Exposed D (x i) (y i)) (inj : Function.Injective x) :
    ∃ τ : Equiv.Perm (Fin 4), ¬joined D (x (τ 0)) (x (τ 2)) (x (τ 1)) (x (τ 3)) := by
  obtain ⟨M⟩ := charts _ dom
  let P : Pointed D := ⟨M,1,norm_one⟩
  let f i := P.offset (middle (x i) (y i))
  have hit i : P.edge (f i) ∈ KiwiLean.R398.Arm.tile (x i) := by
    unfold f
    rw [P.edge_offset (edge i).mem]
    exact middle_tile (edge i).adj
  have one : Function.Injective f := by
    intro i j eq
    have h := hit j
    rw [← eq,show P.edge (f i) = _ from P.edge_offset (edge i).mem] at h
    rcases middle_only (edge i).adj h with same|same
    · exact inj same.symm
    exact ((edge i).outside (same ▸ (edge j).inside)).elim
  let τ := Tuple.sort f
  have ord : StrictMono (fun i => f (τ i)) :=
    (Tuple.monotone_sort f).strictMono_of_injective (one.comp τ.injective)
  refine ⟨τ,?_⟩
  rintro ⟨A,B,sa,sb,off,white,black⟩
  let z : Triple := ![f (τ 1),(f (τ 1)+f (τ 2))/2,f (τ 3)]
  have l : f (τ 1) < f (τ 2) := ord (by decide)
  refine opposed (D:=P) (z:=z) sa sb off (edge (τ 0)) (edge (τ 2))
    (ord (show (0:Fin 4) < 1 by decide)) ⟨?_,ord (show (2:Fin 4) < 3 by decide)⟩ white ?_
  · change (f (τ 1)+f (τ 2))/2 < f (τ 2)
    linarith
  refine ⟨_,_,black,⟨_,⟨le_rfl,?_⟩,hit (τ 1)⟩,_,⟨le_rfl,P.offset_le _⟩,hit (τ 3)⟩
  change f (τ 1) ≤ (f (τ 1)+f (τ 2))/2
  linarith

def inside (R : ℝ) := {z : Site | euclideanRadius z < R}

theorem domain {R : ℝ} (rp : 0 < R) : Domain (inside R) := by
  have fin : Set.Finite (inside R) := (disk_finite R).subset fun _ h => (show euclideanRadius _ < R from h).le
  have zero : (0:Site) ∈ inside R := by simpa [inside,euclideanRadius_zero] using rp
  obtain ⟨x,hx,maximal⟩ := fin.toFinset.exists_max_image euclideanRadius ⟨0,fin.mem_toFinset.mpr zero⟩
  simp only [Set.Finite.mem_toFinset,inside,mem_ofPred_eq] at hx maximal
  rw [show inside R = disk (euclideanRadius x) from
    Subset.antisymm (fun y hy => maximal y hy) (fun _ hy => lt_of_le_of_lt (show euclideanRadius _ ≤ euclideanRadius x from hy) hx)]
  exact disk_domain (norm_nonneg _)

#print axioms missing
#print axioms domain
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
