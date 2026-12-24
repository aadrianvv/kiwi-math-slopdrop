import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R398.TileBounds

/-!
# Single-hexagon alternating paths for the critical percolation clock

Start at four distinct neighbors in counterclockwise order, with
either starting color. The central site is not read. Paths may be
shortened at first contact; in particular this is a finite cylinder
when the target contains the outside of a bounded set.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Function
open scoped Classical
noncomputable section

/-- The basis vectors of the embedding are 1 and exp(iπ/3). -/
def neighbor : Fin 6 → Site := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem neighbor_adjacent (i : Fin 6) : adjacent 0 (neighbor i) := by
  fin_cases i <;> norm_num [neighbor,adjacent]

theorem neighbor_near (i : Fin 6) : euclideanRadius (neighbor i) ≤ 1 := by
  simpa only [euclideanRadius_zero,zero_add] using adjacent_euclideanRadius_le (neighbor_adjacent i)

theorem neighbor_injective : Injective neighbor := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [neighbor]

def parityColor (first : Bool) (i : Fin 4) : Bool :=
  if i.val % 2 = 0 then first else !first

structure Threads (ω : Config) (target : Set Site) where
  direction : Fin 4 → Fin 6
  ordered : StrictMono direction
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x ∈ region i, x ≠ 0 ∧ ω x = parityColor first i
  reaches : ∀ i, ∃ t ∈ target, Walk (region i) (neighbor (direction i)) t

def alternating (target : Set Site) : Set Config := {ω | Nonempty (Threads ω target)}

def weight (target : Set Site) : ℝ := (siteLaw critical).real (alternating target)

variable {T S U : Set Site} {ω ν : Config}

theorem alternating_mono (h : S ⊆ T) : alternating S ⊆ alternating T := by
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,?_⟩⟩
  intro i
  obtain ⟨t,ht,w⟩ := A.reaches i
  exact ⟨t,h ht,w⟩

theorem weight_mono (h : S ⊆ T) : weight S ≤ weight T :=
  measureReal_mono (alternating_mono h)

theorem weight_nonneg (T : Set Site) : 0 ≤ weight T := measureReal_nonneg

theorem weight_le_one (T : Set Site) : weight T ≤ 1 := measureReal_le_one

theorem Threads.transfer (A : Threads ω T) (eq : EqOn ω ν (U \ {0}))
    (reach : ∀ i, ∃ t ∈ S, Walk (A.region i ∩ U) (neighbor (A.direction i)) t) :
    ν ∈ alternating S := by
  refine ⟨⟨A.direction,A.ordered,A.first,fun i => A.region i ∩ U,?_,?_,reach⟩⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  intro i x hx
  obtain ⟨nz,col⟩ := A.colored i x hx.1
  exact ⟨nz,(eq ⟨hx.2,nz⟩).symm.trans col⟩

/-- Restrict to the disk before changing any colors. The first
contact is within one unit of the cutoff (or the initial site). -/
theorem short_path {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T)
    {x y : Site} (near : euclideanRadius x ≤ 1)
    (w : Walk U x y) (hit : y ∈ T) :
    ∃ t ∈ T, Walk (U ∩ {z | euclideanRadius z < B+2}) x t := by
  let V := U ∩ {z | euclideanRadius z < B+2}
  have step (z : Site) (h : Walk U x z) :
      (∃ t ∈ T, Walk V x t) ∨ (z ∉ T ∧ Walk V x z) := by
    obtain ⟨a,p⟩ := h
    induction p with
    | refl =>
      have a' : x ∈ V := ⟨a,show euclideanRadius x < B+2 by linarith only [hb,near]⟩
      by_cases good : x ∈ T
      · exact Or.inl ⟨x,good,Walk.refl a'⟩
      exact Or.inr ⟨good,Walk.refl a'⟩
    | @tail y z _ edge ih =>
      rcases ih with ok | ⟨no,prev⟩
      · exact Or.inl ok
      have small : euclideanRadius y < B := lt_of_not_ge (fun bad => no (bound y bad))
      have zV : z ∈ V := ⟨edge.2,show euclideanRadius z < B+2 by
        linarith only [adjacent_euclideanRadius_le edge.1,small]⟩
      by_cases good : z ∈ T
      · exact Or.inl ⟨z,good,prev.tail edge.1 zV⟩
      exact Or.inr ⟨good,prev.tail edge.1 zV⟩
  exact (step y w).resolve_right (fun h => h.1 hit)

theorem reads_alternating {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T) :
    ReadsColors ({z | euclideanRadius z < B+2} \ {0}) (alternating T) := by
  have move {ω ν : Config} (eq : EqOn ω ν ({z | euclideanRadius z < B+2} \ {0}))
      (h : ω ∈ alternating T) : ν ∈ alternating T := by
    obtain ⟨A⟩ := h
    apply A.transfer eq
    intro i
    obtain ⟨t,ht,w⟩ := A.reaches i
    exact short_path hb bound (neighbor_near _) w ht
  intro ω ν eq
  exact ⟨move eq,move eq.symm⟩

theorem measurable_alternating {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ t, B ≤ euclideanRadius t → t ∈ T) :
    MeasurableSet (alternating T) :=
  (reads_alternating hb bound).measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

end
end KiwiLean.R404.Triangular.Clock
