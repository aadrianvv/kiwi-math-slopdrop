import KiwiLean.R404.Dec23ClockDiskCore
/-! Du–Gao–Li–Zhuang use arms *inside* the annulus ending at the
hexagons which touch the designated discrete boundary loop, while the
Euclidean clock of Ahlberg–Steif–Pete may stop at the first site whose
centre reaches radius R. A thin boundary layer does not contain the
whole exterior. First-stop its incident walks before using the bounded
rim sandwich, without equating different finite-radius arm probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology

def innerCoast (D:Set Site) : Set Site := {z|z∈D ∧ ∃ y,adjacent z y ∧ y∉D}
def radialOutside (D:Set Site) : Set Site := Dᶜ ∪ innerCoast D
/-- Four disjoint alternating region witnesses *entirely in the domain*,
from four cyclically ordered neighbors of the origin to interior
hexagons adjacent to the exterior. No central-site color is read. -/
def annularArms (D:Set Site) : Set Config := {ω| ∃ A:Threads ω (innerCoast D),∀ i,A.region i⊆D}

theorem firstCoast {D V:Set Site}{x y:Site}(start:x∈D)(w:Walk V x y)(hit:y∈radialOutside D) :
    ∃ z∈innerCoast D,Walk (V∩D) x z := by
  have step (z:Site)(P:Walk V x z) : (∃ t∈innerCoast D,Walk (V∩D) x t) ∨ (z∈D ∧ Walk (V∩D) x z) := by
    obtain ⟨mem,path⟩:=P
    induction path with
    | refl => exact Or.inr ⟨start,Walk.refl ⟨mem,start⟩⟩
    | @tail a b _ e ih =>
      rcases ih with ok|⟨old,walk⟩
      · exact Or.inl ok
      by_cases good:b∈D
      · exact Or.inr ⟨good,walk.tail e.1 ⟨e.2,good⟩⟩
      · exact Or.inl ⟨a,⟨old,b,e.1,good⟩,walk⟩
  rcases step y w with ok|⟨dy,back⟩
  · exact ok
  · exact ⟨y,hit.resolve_left (fun h=>h dy),back⟩

theorem annularArms_eq (D:Set Site)(inside:∀ i,neighbor i∈D) : annularArms D=alternating (radialOutside D) := by
  ext ω
  constructor
  · rintro ⟨A,_⟩;exact alternating_mono (fun _ hz=> Or.inr hz) ⟨A⟩
  · rintro ⟨A⟩
    refine ⟨⟨A.direction,A.ordered,A.first,fun i=>A.region i∩D,?_,?_,?_⟩,fun _=>inter_subset_right⟩
    · intro i j ne;exact (A.disjoint ne).mono inter_subset_left inter_subset_left
    · intro i z hz;exact A.colored i z hz.1
    · intro i;obtain ⟨y,hy,w⟩:=A.reaches i
      exact firstCoast (inside _) w hy

/-- The only geometric information about the particular choice of the discrete
circles is containment between two ordinary disks a bounded distance apart. -/
structure DiskDomains (D:ℝ→Set Site) (C:ℝ) : Prop where
  inner : ∀ᶠ R in atTop,∀ z,euclideanRadius z < R-C → z∈D R
  outer : ∀ᶠ R in atTop,∀ z∈D R,euclideanRadius z < R+C

theorem DiskDomains.neighbors {D:ℝ→Set Site}{C:ℝ}(h:DiskDomains D C) : ∀ᶠ R in atTop,∀ i,neighbor i∈D R := by
  filter_upwards [h.inner,eventually_gt_atTop (1+C)] with R incl big i
  exact incl _ (by linarith only [neighbor_near i,big])

theorem DiskDomains.sandwich {D:ℝ→Set Site}{C:ℝ}(h:DiskDomains D C) :
    ∀ᶠ R in atTop,diskExit (R+(C+1)) ⊆ radialOutside (D R) ∧ radialOutside (D R) ⊆ diskExit (R-(C+1)) := by
  filter_upwards [h.inner,h.outer] with R inside outside
  constructor
  · intro z hz;left;intro mem
    change R+(C+1)≤euclideanRadius z at hz
    linarith only [outside z mem,hz]
  · intro z hz;change R-(C+1)≤euclideanRadius z
    rcases hz with out|⟨_,y,edge,out⟩
    · have low := le_of_not_gt (fun tiny=>out (inside z tiny));linarith only [low]
    · have low := le_of_not_gt (fun tiny=>out (inside y tiny))
      linarith only [low,adjacent_euclideanRadius_le edge]

def annularWeight (D:Set Site) : ℝ := (siteLaw critical).real (annularArms D)
theorem DiskDomains.input {D:ℝ→Set Site}{C d:ℝ}(h:DiskDomains D C)(positive:0<d)
    (sharp:Sharp (fun R=>annularWeight (D R)) d) : DiskInput (fun R=>radialOutside (D R)) (C+1) d where
  positive := positive
  rim := h.sandwich
  asymptotic := by
    unfold Sharp at sharp ⊢
    apply sharp.congr'
    filter_upwards [h.neighbors] with R inside
    simp only [annularWeight,weight,annularArms_eq (D R) inside]

theorem center_from_physical_annuli {D:ℝ→Set Site}{C d:ℝ}(h:DiskDomains D C)(positive:0<d)
    (sharp:Sharp (fun R=>annularWeight (D R)) d) : Sharp (fun R=>weight (diskExit R)) d :=
  (h.input positive sharp).center
#print axioms annularArms_eq
#print axioms center_from_physical_annuli
end KiwiLean.R404.Triangular.Clock
