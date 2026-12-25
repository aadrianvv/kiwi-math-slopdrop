import KiwiLean.R404.RingPivotalAtomScale
import KiwiLean.R404.RingPivotWindowTransfer
import KiwiLean.R404.RingLocalRootCount
/-! Exact transfer from same-configuration local root counts to all moments
of the published square-normalized, unmarked annulus measure on every set.
There are no weak convergence, boundary-null, or independence assumptions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set MeasureTheory Filter GPSBump
open scoped ENNReal NNReal Topology Classical
local instance : MeasurableSpace (FiniteMeasure ℂ):=borel _
local instance : BorelSpace (FiniteMeasure ℂ):=⟨rfl⟩
def RootBudget (K:ℝ) : Prop:=∀ᶠ R:ℝ in atTop,∀ k:ℕ,
  (2*R^(-(3/4:ℝ)))^k * (∫w,(localRootCount R w:ℝ)^k ∂siteLaw KiwiLean.R398.Arm.critical)
    ≤ K^k*(k.factorial:ℝ)
theorem true_law_from_root_budget {T:ℝ→Set Site} {B d K:ℝ}
    (disk:Clock.DiskInput T B d) (kp:0<K) (budget:RootBudget K) :
    ∃A:ℝ,0<A ∧ ∀ᶠ R:ℝ in atTop,∀ (U:Set ℂ) (k:ℕ),
    Integrable (fun m:FiniteMeasure ℂ=>(m:Measure ℂ).real U ^ k) (law R:Measure (FiniteMeasure ℂ)) ∧
    (∫m:FiniteMeasure ℂ, (m:Measure ℂ).real U ^ k ∂(law R:Measure (FiniteMeasure ℂ))) ≤ A^k*(k.factorial:ℝ) := by
  obtain ⟨c,cp,scale⟩:=atomScale_of_disk disk
  refine ⟨c*K,mul_pos cp kp,?_⟩
  filter_upwards [eventually_ge_atTop (32:ℝ),scale,budget] with R big price native
  intro U k
  let f:=2*R^(-(3/4:ℝ))
  have rp:0≤R:=by linarith only [big]
  have fp:0≤f:=mul_nonneg (by norm_num) (Real.rpow_nonneg rp _)
  let X (w:Config):= (c*f)^k*(localRootCount R w:ℝ)^k
  have ix:Integrable X (siteProb:Measure Config):=
    (localRootCount_int R k).const_mul ((c*f)^k)
  have major (w:Config):
      ((atomScale R:ℝ)*(((faceSites R).filter (fun i=>w∈important i R)).card:ℝ))^k ≤ X w := by
    dsimp only [X]
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (atomScale R).coe_nonneg (Nat.cast_nonneg _))
      (mul_le_mul price (Nat.cast_le.mpr (important_count_le_root R big w)) (Nat.cast_nonneg _) (mul_nonneg cp.le fp)) k
  obtain ⟨I,Q⟩:=window_power_of_mask siteProb (faceSites R) (atomScale R) (mesh R) (fun i=>important i R)
    (fun _ h=>measurable_important h) U k X ix major
  refine ⟨I,Q.trans ?_⟩
  change (∫w,(c*f)^k*(localRootCount R w:ℝ)^k ∂siteLaw KiwiLean.R398.Arm.critical) ≤ _
  rw [integral_const_mul,mul_pow c f,mul_pow c K,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (native k) (pow_nonneg cp.le k)
theorem second_of_root_budget {T:ℝ→Set Site} {B d K:ℝ}
    (disk:Clock.DiskInput T B d) (kp:0<K) (budget:RootBudget K) :
  ∃ C:ℝ,0≤C ∧ ∀ᶠ R:ℝ in atTop,∀U:Set ℂ,Second (law R:Measure (FiniteMeasure ℂ)) (fun μ=>(μ:Measure ℂ).real U) C := by
  obtain ⟨A,_,h⟩:=true_law_from_root_budget disk kp budget
  refine ⟨A^2*((2:ℕ).factorial:ℝ),by positivity,?_⟩
  exact h.mono (fun R hr U=>hr U 2)
#print axioms true_law_from_root_budget
#print axioms second_of_root_budget
end KiwiLean.R404.Triangular.PivotalTest
