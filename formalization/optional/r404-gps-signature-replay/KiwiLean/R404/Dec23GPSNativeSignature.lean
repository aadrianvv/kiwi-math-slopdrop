import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.Dec23GPSCofinalCutoffs

/-! Isolated replay of the literal incumbent interfaces, not replacement definitions. Every source block is byte-matched to its canonical provider in signature-identity.json. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404

structure ShortcutQuad (X : Type*) [TopologicalSpace X] where
  chart : X ≃ₜ ℝ × ℝ
  left : ℝ
  right : ℝ
  halfWidth : ℝ
  left_lt_right : left < right
  width_pos : 0 < halfWidth

namespace ShortcutQuad

variable {X : Type*} [TopologicalSpace X]

def firstSide (Q : ShortcutQuad X) : Set X :=
  {z | (Q.chart z).1 = Q.left ∧ |(Q.chart z).2| ≤ Q.halfWidth}

def lastSide (Q : ShortcutQuad X) : Set X :=
  {z | (Q.chart z).1 = Q.right ∧ |(Q.chart z).2| ≤ Q.halfWidth}

def rectangle (Q : ShortcutQuad X) : Set X :=
  {z | Q.left ≤ (Q.chart z).1 ∧ (Q.chart z).1 ≤ Q.right ∧ |(Q.chart z).2| ≤ Q.halfWidth}

end ShortcutQuad

def ShortcutQuad.crossedByCompact {X : Type*} [TopologicalSpace X] (Q : ShortcutQuad X)
    (U : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ Q.rectangle ∩ U ∧
    (K ∩ Q.firstSide).Nonempty ∧ (K ∩ Q.lastSide).Nonempty

namespace Triangular
universe u

abbrev PhysicalPlane := EuclideanSpace ℝ (Fin 2)

def scaledEquilateral (R : ℝ) (s : Site) : PhysicalPlane := R⁻¹ • equilateral s

def equilateralVoronoiTile (R : ℝ) (x : Site) : Set PhysicalPlane :=
  {u | ∀ y : Site, dist u (scaledEquilateral R x) ≤ dist u (scaledEquilateral R y)}

def openEquilateralTiles (R : ℝ) (ω : Config) : Set PhysicalPlane :=
  ⋃ x ∈ openSites ω, equilateralVoronoiTile R x

structure ShortcutQuadTopology (State : Type*) [TopologicalSpace State] where
  crossed : State → Set (ShortcutQuad PhysicalPlane)
  fixedClosed : ∀ Q, IsClosed {k | Q ∈ crossed k}
  openHits : ∀ U V : Set PhysicalPlane, IsOpen U → IsOpen V →
    IsOpen {k | ∃ Q ∈ crossed k, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V}

def ShortcutQuadTopology.realizesCompact {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (y : State) (R : ℝ) (ω : Config) : Prop :=
  ∀ Q, Q ∈ D.crossed y ↔ Q.crossedByCompact (openEquilateralTiles R ω)

structure ShortcutCompactQuadStateEncoding {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] (D : ShortcutQuadTopology State) where
  encode : ℝ → Config → State
  measurable : ∀ R > (0 : ℝ), Measurable (encode R)
  realizes : ∀ R > (0 : ℝ), ∀ ω, D.realizesCompact (encode R ω) R ω

def ShortcutCompactQuadStateEncoding.probabilityLaw {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] {D : ShortcutQuadTopology S}
    (E : ShortcutCompactQuadStateEncoding D) (R : ℝ) (hR : 0 < R) (p : Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure S :=
  ⟨(siteLaw p).map (E.encode R),
    (Measure.isProbabilityMeasure_map_iff (E.measurable R hR).aemeasurable).mpr inferInstance⟩

def gpsParameterSign (x : ℝ) : ℝ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

def gpsFourArmClock (fourArm : ℝ → ℝ) (R : ℝ) : ℝ :=
  R^(-(2 : ℝ))/fourArm R

def gpsPhysicalTime (fourArm : ℝ → ℝ) (p : ℝ → Set.Icc (0 : ℝ) 1) (R : ℝ) : ℝ :=
  let v := (p R : ℝ)-1/2;
  (-gpsParameterSign v * Real.log (1-2*|v|)) / gpsFourArmClock fourArm R

def GPSWeakStateLimitInput {State : Type u} [PseudoMetricSpace State]
    [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure State) (fourArm : ℝ → ℝ) : Prop :=
  ∀ (p : ℝ → Set.Icc (0 : ℝ) 1) (t : ℝ),
    (∀ᶠ R in atTop, (p R : ℝ) ∈ Ioo (0 : ℝ) 1) →
    Tendsto (gpsPhysicalTime fourArm p) atTop (𝓝 t) →
    ∀ (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
      Tendsto (fun n => E.probabilityLaw (R n) (hR₀ n) (p (R n))) atTop (𝓝 (law t))

end Triangular
end KiwiLean.R404
