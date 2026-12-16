import KiwiLean.R404.TriangularClockExposure
import KiwiLean.R404.TriangularClockNormalization

/-!
# Outer annuli in the physical embedding

Marks are chosen on the inner square and put in cyclic order by
a lift of their arguments. The two fixed annulus limits and a
coupling of the finite exterior records remain geometric inputs.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter Function
open scoped Topology
noncomputable section

/-- R is the outer radius in lattice units. The inner square has
radius bR. Every used hexagon meets the outside of that square;
the outer support cap accommodates the first contact with either
outer target. Colors alternate in the order of the four marks. -/
structure AnnularThreads (ω : Config) (b R : ℝ) (target : Set Site) where
  start : Fin 4 → Site
  mark : Fin 4 → ℂ
  inner : ∀ i, mark i ∈ tile (start i) ∧ square (mark i) = b*R
  order : ∃ θ : Fin 4 → ℝ, StrictMono θ ∧ θ 3 < θ 0 + 2*π ∧
    ∀ i, ∃ r : ℝ, 0 < r ∧ mark i = (r:ℂ) * Complex.exp (Complex.I * (θ i:ℂ))
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x ∈ region i, x ∈ exterior (b*R) ∧
    euclideanRadius x < 2*R+2 ∧ ω x = parityColor first i
  reaches : ∀ i, ∃ t ∈ target, Walk (region i) (start i) t

def annular (b R : ℝ) (T : Set Site) : Set Config :=
  {ω | Nonempty (AnnularThreads ω b R T)}

theorem reads_annular (b R : ℝ) (T : Set Site) :
    ReadsColors (exterior (b*R) ∩ {z | euclideanRadius z < 2*R+2}) (annular b R T) := by
  have move {ω ν : Config} (eq : EqOn ω ν (exterior (b*R) ∩ {z | euclideanRadius z < 2*R+2}))
      (h : ω ∈ annular b R T) : ν ∈ annular b R T := by
    obtain ⟨W⟩ := h
    refine ⟨{ W with colored := ?_ }⟩
    intro i x hx
    obtain ⟨outside,inside,mark⟩ := W.colored i x hx
    exact ⟨outside,inside,(eq ⟨outside,inside⟩).symm.trans mark⟩
  intro ω ν eq
  exact ⟨move eq,move eq.symm⟩

theorem measurable_annular (b R : ℝ) (T : Set Site) : MeasurableSet (annular b R T) :=
  (reads_annular b R T).measurableSet ((finite_euclideanDisk _).subset inter_subset_right)

def squareTest : OuterTest := fun b R => annular b R (exterior R)
def diskTest : OuterTest := fun b R => annular b R (diskExit R)

structure RecordInput (A K κ : ℝ) : Prop where
  scale : 0 < A
  cost : 0 < K
  power : 0 < κ
  fixed : ∀ b ∈ Ioo (0:ℝ) (1/4), ∃ x y : ℝ, 0 < y ∧
    Tendsto (fun R : ℝ => chance (squareTest b R)) atTop (𝓝 x) ∧
    Tendsto (fun R : ℝ => chance (diskTest b R)) atTop (𝓝 y)
  records : ∀ b ∈ Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
    FaceRecords (squareTest b R) (alternating (exterior R))
      (diskTest b R) (alternating (diskExit R)) (A*b^κ) K

theorem RecordInput.shape {A K κ : ℝ} (input : RecordInput A K κ) :
    ShapeInput squareTest diskTest A K κ := by
  refine ⟨input.scale,input.cost,input.power,?_,?_,?_⟩
  · intro b hb
    filter_upwards [input.records b hb] with R recs
    obtain ⟨X,Y,_⟩ := recs
    exact ⟨X.included,Y.included⟩
  · intro b hb
    obtain ⟨x,y,hp,hx,hy⟩ := input.fixed b hb
    exact ⟨x/y,hx.div hy hp.ne'⟩
  intro b hb
  filter_upwards [input.records b hb] with R recs
  exact recs.coupling

theorem normalized_clock_of_records {T : ℝ → Set Site} {C d A K κ : ℝ}
    (disk : DiskInput T C d) (input : RecordInput A K κ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun R : ℝ => fourArm R*R^(5/4:ℝ)) atTop (𝓝 c) :=
  normalized_clock disk input.shape

end
end KiwiLean.R404.Triangular.Clock
