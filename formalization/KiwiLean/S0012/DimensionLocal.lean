import KiwiLean.S0012.DimensionLower
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Measurable local-dimension witnesses on actual rays. A positive set of
successful rays suffices to control the dimension of every full-mass set. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical
noncomputable section

theorem same_rayCylinder {x y : BoundaryRay} {n : ℕ} (h : y∈rayCylinder x n) :
    rayCylinder y n = rayCylinder x n := by
  ext z
  constructor
  · intro hz i hi; exact (hz i hi).trans (h i hi)
  · intro hz i hi; exact (hz i hi).trans (h i hi).symm

theorem isOpen_rayCylinder (x : BoundaryRay) (n : ℕ) : IsOpen (rayCylinder x n) := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨Real.exp (-(n:ℝ)),Real.exp_pos _,?_⟩
  intro z hz
  have hyz : z∈rayCylinder y n := (mem_rayCylinder_iff y z n).mpr hz.le
  rwa [same_rayCylinder hy] at hyz

/-- Cylinder masses as a function of the center have open sublevels, because
all rays in the cylinder determine exactly the same cylinder. -/
theorem measurable_mass_sublevel (μ : Measure BoundaryRay) (n : ℕ) (b : ℝ≥0∞) :
    MeasurableSet {x | μ (rayCylinder x n) ≤ b} := by
  apply IsOpen.measurableSet
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨Real.exp (-(n:ℝ)),Real.exp_pos _,?_⟩
  intro y hy
  have h : y∈rayCylinder x n := (mem_rayCylinder_iff x y n).mpr hy.le
  simp only [mem_ofPred_eq] at hx ⊢
  rwa [same_rayCylinder h]

def goodFrom (μ : Measure BoundaryRay) (s : ℝ) (N : ℕ) : Set BoundaryRay :=
  {x | ∀ n : ℕ, N≤n → μ (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-s*(n:ℝ)))}

theorem measurable_goodFrom (μ : Measure BoundaryRay) (s : ℝ) (N : ℕ) :
    MeasurableSet (goodFrom μ s N) := by
  have e : goodFrom μ s N = ⋂ k : ℕ, {x | μ (rayCylinder x (N+k)) ≤ ENNReal.ofReal (Real.exp (-s*((N+k):ℕ)))} := by
    ext x; constructor
    · intro h; exact mem_iInter.mpr fun k => h _ (Nat.le_add_right _ _)
    · intro h n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact mem_iInter.mp h k
  rw [e]
  exact MeasurableSet.iInter fun k => measurable_mass_sublevel μ _ _

/-- If a positive-mass set eventually obeys the local cylinder bound,
then every full-mass Borel set has at least that Hausdorff dimension. -/
theorem eventual_mass_dim_lower (μ : Measure BoundaryRay) [IsProbabilityMeasure μ]
    (s : ℝ≥0) (hs : 0<s) (G : Set BoundaryRay) (hpos : μ G>0)
    (h : ∀ x∈G, ∀ᶠ n : ℕ in atTop, μ (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-(s:ℝ)*(n:ℝ))))
    (B : Set BoundaryRay) (hB : MeasurableSet B) (hfull : μ Bᶜ=0) :
    (s:ℝ≥0∞)≤dimH B := by
  have inc : G ⊆ ⋃ N, goodFrom μ s N := by
    intro x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h x hx)
    exact mem_iUnion.mpr ⟨N,hN⟩
  have p : ∃ N, μ (goodFrom μ s N)>0 := by
    by_contra H
    push Not at H
    have H0 (N : ℕ) : μ (goodFrom μ s N)=0 := le_antisymm (H N) bot_le
    have hzero : μ (⋃ N, goodFrom μ s N) ≤ 0 := (measure_iUnion_le (μ:=μ) (fun N => goodFrom μ s N)).trans_eq (by simp [H0])
    exact hpos.not_ge ((measure_mono inc).trans hzero)
  obtain ⟨N,hN⟩ := p
  exact full_mass_dim_lower μ s hs (goodFrom μ s N) (measurable_goodFrom μ s N) hN N (fun _ hx => hx) B hB hfull

#print axioms measurable_mass_sublevel
#print axioms eventual_mass_dim_lower
end
end KiwiLean.S0012
