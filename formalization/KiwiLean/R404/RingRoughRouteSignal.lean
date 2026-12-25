import KiwiLean.R404.RingRoughRouteScale
import KiwiLean.R404.RingRoughRouteCost

/-! No multiple-arm observation is used to evaluate a sector test.
For each fixed pair of rows we ask separately about paths from a
single sector to the disk boundary or one second-row gate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

abbrev RoadIndex (l : ℕ) := Bool × Fin (8*l) × Option (Fin (8*(2*l)))

def roadTest {l : ℕ} (R : ℝ) (r : ℕ) (u : Config) (q : RoadIndex l) : Prop :=
  road R r u q.1 q.2.1 (match q.2.2 with
    | none => diskExit (R-1)
    | some a => secondGate r a)

def roadAnswer {l : ℕ} (bits : RoadIndex l → Bool) : Prop :=
  ∃ (b : Bool) (L : Fin 4 → Fin (8*l)), StrictMono L ∧
    (∀ i, bits (parityColor b i,L i,none)) ∧
    ∀ i j, i ≠ j → parityColor b i = parityColor b j → ∀ a,
      ¬(bits (parityColor b i,L i,some a) ∧ bits (parityColor b j,L j,some a))

theorem observe_formula (l r : ℕ) (R : ℝ) (u : Config) :
    observe l r R u ↔ roadAnswer (l:=l) (fun q => decide (roadTest R r u q)) := by
  simp only [roadAnswer,decide_eq_true_eq]
  rfl

def observed (u a : ℝ) (C m : ℕ) (N : ℝ) : Set Config :=
  {ω | observe (C*m) (roadWidth a C m N) (u*N) ω}

def roadSignal (u a : ℝ) (C m : ℕ) (q : RoadIndex (C*m)) (N : ℝ) : Set Config :=
  {ω | roadTest (u*N) (roadWidth a C m N) ω q}

def RoadReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (R : ℕ → ℝ) (z : ℕ → Site) : Prop :=
  ∀ u a : ℝ, 0 < a → 4*a < u → ∀ C : ℕ, 4 ≤ C →
    ∀ᶠ m in atTop, ∀ q, eventCauchy μ
      (fun n => G n ⁻¹' (shiftConfig (z n) ⁻¹' roadSignal u a C m q (R n)))

theorem observed_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {R : ℕ → ℝ} {z : ℕ → Site} (read : RoadReads μ G R z)
    {u a : ℝ} (ap : 0 < a) (wide : 4*a < u) {C : ℕ} (cp : 4 ≤ C) :
    ∀ᶠ m in atTop, eventCauchy μ
      (fun n => G n ⁻¹' (shiftConfig (z n) ⁻¹' observed u a C m (R n))) := by
  filter_upwards [read u a ap wide C cp] with m good
  convert eventCauchy_formula μ _ good roadAnswer using 1
  funext n
  exact Set.ext fun ω => observe_formula ..

#print axioms observed_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
