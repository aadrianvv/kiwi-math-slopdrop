import KiwiLean.R404.RingPivotLocalArm
import KiwiLean.R404.Dec23GPSLocalImportant
/-! An actual count on the single critical triangular configuration,
covering the whole half-radius face region of the published pivotal measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set MeasureTheory Filter GPSLocal
open scoped ENNReal NNReal Topology Classical
def baseArmRadius (R:ℝ):ℕ := max 1 ⌊(1/16:ℝ)*R⌋₊
def localRootCount (R:ℝ) (w:Config):ℕ := ((faceSites R).filter (fun i=>physicalArms i (baseArmRadius R) w)).card
theorem important_count_le_root (R:ℝ) (big:32≤R) (w:Config):
    ((faceSites R).filter (fun i=>w∈important i R)).card ≤ localRootCount R w := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨face,arm⟩:=Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr ⟨face,?_⟩
  have large:1 ≤ (1/16:ℝ)*R:=by linarith
  have floor:1 ≤ ⌊(1/16:ℝ)*R⌋₊:=(Nat.le_floor_iff (by linarith only [large])).mpr
     (by exact_mod_cast large)
  have cut : (baseArmRadius R:ℝ) ≤ (1/16:ℝ)*R := by
    rw [baseArmRadius,max_eq_right floor]
    exact Nat.floor_le (by linarith only [large])
  exact important_forces_root (t:=baseArmRadius R) (show 1≤baseArmRadius R from le_max_left ..) (by linarith only [big,cut])
    (faceSite_near (by linarith only [big]) face) arm
theorem localRootCount_int (R:ℝ) (k:ℕ) :
    Integrable (fun w=>(localRootCount R w:ℝ)^k) (siteLaw KiwiLean.R398.Arm.critical) := by
  have m : Measurable (localRootCount R) := by
    change Measurable (fun w:Config=>((faceSites R).filter (fun i=>physicalArms i (baseArmRadius R) w)).card)
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (important_meas i _) measurable_const measurable_const
  have p := ((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp m).pow_const k
  apply Integrable.of_bound p.aestronglyMeasurable (((faceSites R).card:ℝ)^k)
  refine Eventually.of_forall fun w=> ?_
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_filter_le _ _)) k
#print axioms important_count_le_root
#print axioms localRootCount_int
end KiwiLean.R404.Triangular.PivotalTest
