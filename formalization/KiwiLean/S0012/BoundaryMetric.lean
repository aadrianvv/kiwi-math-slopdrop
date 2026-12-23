import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The exact LPP boundary metric, with exponent `e⁻ⁿ`, on Ulam rays. -/
namespace KiwiLean.S0012
open Set Filter Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section

structure BoundaryRay where
  seq : ℕ → ℕ

private theorem seq_injective : Function.Injective BoundaryRay.seq := by
  intro x y h
  cases x; cases y; congr

noncomputable def rayDist (x y : BoundaryRay) : ℝ :=
  if x = y then 0 else Real.exp (-(PiNat.firstDiff x.seq y.seq : ℝ))

@[simp] theorem rayDist_self (x : BoundaryRay) : rayDist x x = 0 := by simp [rayDist]
theorem rayDist_nonneg (x y : BoundaryRay) : 0 ≤ rayDist x y := by unfold rayDist; split <;> positivity

theorem rayDist_comm (x y : BoundaryRay) : rayDist x y = rayDist y x := by
  simp [rayDist, PiNat.firstDiff_comm, eq_comm]

theorem rayDist_ultra (x y z : BoundaryRay) : rayDist x z ≤ max (rayDist x y) (rayDist y z) := by
  by_cases hxz : x=z
  · subst z; simpa using le_max_of_le_left (rayDist_nonneg x y)
  by_cases hxy : x=y
  · subst y; simp
  by_cases hyz : y=z
  · subst z; simp
  have hn := PiNat.min_firstDiff_le x.seq y.seq z.seq (fun h => hxz (seq_injective h))
  simp only [rayDist,hxz,hxy,hyz,ite_false, le_max_iff]
  rcases min_le_iff.mp hn with h|h
  · left; apply Real.exp_le_exp.mpr; exact neg_le_neg (by exact_mod_cast h)
  · right; apply Real.exp_le_exp.mpr; exact neg_le_neg (by exact_mod_cast h)

theorem rayDist_triangle (x y z : BoundaryRay) : rayDist x z ≤ rayDist x y + rayDist y z :=
  (rayDist_ultra x y z).trans (max_le_add_of_nonneg (rayDist_nonneg _ _) (rayDist_nonneg _ _))

instance : MetricSpace BoundaryRay where
  dist := rayDist
  dist_self := rayDist_self
  dist_comm := rayDist_comm
  dist_triangle := rayDist_triangle
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    unfold rayDist at h
    simp only [hn,ite_false] at h
    exact (Real.exp_pos _).ne' h

instance : MeasurableSpace BoundaryRay := borel BoundaryRay
instance : BorelSpace BoundaryRay := ⟨rfl⟩

/-- Cylinder around an actual ray (not an abstract metric rescaling). -/
def rayCylinder (x : BoundaryRay) (n : ℕ) : Set BoundaryRay :=
  {y | ∀ i<n, y.seq i = x.seq i}

theorem mem_rayCylinder_iff (x y : BoundaryRay) (n : ℕ) :
    y ∈ rayCylinder x n ↔ dist y x ≤ Real.exp (-(n:ℝ)) := by
  by_cases h : y=x
  · subst y; simp [rayCylinder, Real.exp_nonneg]
  have hs : y.seq ≠ x.seq := fun he => h (seq_injective he)
  change (∀ i<n, y.seq i = x.seq i) ↔ rayDist y x ≤ _
  simp only [rayDist,h,ite_false,Real.exp_le_exp,neg_le_neg_iff]
  norm_cast
  exact (PiNat.mem_cylinder_iff_le_firstDiff hs n)

theorem rayCylinder_closedBall (x : BoundaryRay) (n : ℕ) :
    rayCylinder x n = Metric.closedBall x (Real.exp (-(n:ℝ))) := by
  ext y; exact mem_rayCylinder_iff x y n

theorem measurable_rayCylinder (x : BoundaryRay) (n : ℕ) : MeasurableSet (rayCylinder x n) := by
  rw [rayCylinder_closedBall]; exact isClosed_closedBall.measurableSet

theorem rayCylinder_ediam (x : BoundaryRay) (n : ℕ) :
    Metric.ediam (rayCylinder x n) ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
  apply Metric.ediam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  change rayDist y z ≤ _
  refine (rayDist_ultra y x z).trans (max_le ?_ ?_)
  · exact (mem_rayCylinder_iff x y n).mp hy
  · rw [rayDist_comm x z]; exact (mem_rayCylinder_iff x z n).mp hz

/-- The actual diameter scale tends to zero. -/
theorem cylinderRadius_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n:ℝ)))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h)

#print axioms rayDist_ultra
#print axioms rayCylinder_ediam
#print axioms cylinderRadius_tendsto
end
end KiwiLean.S0012
