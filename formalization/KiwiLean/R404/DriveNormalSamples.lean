import KiwiLean.R404.DriveDomainTest
import KiwiLean.R404.DriveTightSamples
import KiwiLean.R404.DrivePositiveDiscount

/-! Tightness of the stopped signals and kernel coverage of
the corresponding physical regions hold together on sets of
arbitrarily high probability. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)

structure RegularSamples (E : ℕ → Set Config) : Prop where
  positive : ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ ω ∉ E n, c ≤ (P n).discount ω
  cover : ∀ n, ∀ ω ∉ E n, (P n).coveredAt ω
  calm : ∀ l : ℕ → ℕ, Tendsto l atTop atTop → ∀ ω : ℕ → Config, (∀ n, ω n ∉ E (l n)) →
    ∀ T : ℝ, Calm T (fun n => (P (l n)).stopped (ω n))

theorem regular_samples (dom : ∀ n, Domain (U n)) (ap : 0 ≤ A) (mp : 0 ≤ M) (bp : 0 < b)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (ep : ∀ n, 0 < ε n) (tiny : Tendsto ε atTop (𝓝 0)) {η : ℝ} (p : 0 < η) :
    ∃ E : ℕ → Set Config, (∀ n, MeasurableSet (E n)) ∧
      (∀ᶠ n in atTop, (crit).real (E n) < η) ∧ RegularSamples P E := by
  have mesh_lim : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have hp : 0 < η/3 := by positivity
  obtain ⟨c,cp,F,mf,fee,retained⟩ := positive_discount P dom large hp
  obtain ⟨B,me,cost,calm⟩ := tight_samples P (fun n => (dom n).1) ap ep mesh_lim hp
  have one (n) : ∃ D : Set Config, MeasurableSet D ∧
      (3*ε n^(1/2:ℝ) < 1 → (crit).real D ≤ M*(ε n)^b) ∧
      ∀ ω ∉ D, (P n).coveredAt ω := by
    by_cases small : 3*ε n^(1/2:ℝ) < 1
    · obtain ⟨F,m,c,h⟩ := (P n).price (dom n) (ep n).le small mp
      exact ⟨F,m,fun _ => c,fun ω hn early => (h ω hn early).1⟩
    exact ⟨univ,MeasurableSet.univ,fun h => (small h).elim,fun ω h => (h (mem_univ ω)).elim⟩
  choose D md low cover using one
  refine ⟨fun n => B n ∪ D n ∪ F n,fun n => ((me n).union (md n)).union (mf n),?_,
    ⟨c,cp,fun n ω out => retained n ω (fun h => out (Or.inr h))⟩,
    fun n ω out => cover n ω (fun h => out (Or.inl (Or.inr h))),
    fun l hl ω good => calm l hl ω (fun n h => good n (Or.inl (Or.inl h)))⟩
  have m : Tendsto (fun n => M*(ε n)^b) atTop (𝓝 0) := by
    simpa [Real.zero_rpow bp.ne'] using (tiny.rpow_const (Or.inr bp.le)).const_mul M
  have r : Tendsto (fun n => 3*ε n^(1/2:ℝ)) atTop (𝓝 0) := by
    simp_rw [← Real.sqrt_eq_rpow]
    simpa using tiny.sqrt.const_mul 3
  filter_upwards [r.eventually_lt_const zero_lt_one,m.eventually_lt_const hp,fee] with n a b f
  exact (measureReal_union_le ..).trans_lt (by
    linarith only [low n a,cost n,b,f,measureReal_union_le (μ:=crit) (B n) (D n)])

#print axioms regular_samples

end
end KiwiLean.R404.Triangular.Drive
