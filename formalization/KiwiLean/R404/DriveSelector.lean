import KiwiLean.R404.DriveConsistency

/-! Represent a domain test on a regular sample by a function
of an approximate clock and an approximate path. This intermediate
function only serves as a target for smoothing. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)

theorem select_value {E : ℕ → Set Config} (samples : RegularSamples P E)
    (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    {G : Set ℂ → ℝ} (g : DomainTest G) {h : ℝ} (hp : 0 < h) :
    ∃ (T : ℕ) (u : ℝ) (F : ℝ → (ℝ → ℝ) → ℝ), 0 < u ∧
      (∀ x a, F x a ∈ Icc (0:ℝ) 1) ∧
      ∀ n ≥ T, ∀ ω ∉ E n, ∀ x a, |x-(P n).discount ω| ≤ u →
        (∀ t ∈ Icc (0:ℝ) T, |a t - (P n).stopped ω t| ≤ u) →
        |F x a - (P n).valueAt ω G| ≤ h := by
  obtain ⟨T,consistent⟩ := consistent P samples dom tiny large g hp
  let u := 1/((T:ℝ)+1)/2
  let close := fun (x : ℝ) (a : ℝ → ℝ) (n : ℕ) (ω : Config) =>
    |x-(P n).discount ω| ≤ u ∧ ∀ t ∈ Icc (0:ℝ) T, |a t - (P n).stopped ω t| ≤ u
  have cmp {x y z : ℝ} (a : |x-y| ≤ u) (b : |x-z| ≤ u) :
      |y-z| ≤ 1/((T:ℝ)+1) := by
    rw [abs_sub_comm] at a
    unfold u at a b
    linarith only [a,b,abs_sub_le y x z]
  have pick (x a) : ∃ v ∈ Icc (0:ℝ) 1, ∀ n ≥ T, ∀ ω ∉ E n, close x a n ω →
      |v-(P n).valueAt ω G| ≤ h := by
    by_cases found : ∃ n ≥ T, ∃ ω ∉ E n, close x a n ω
    · obtain ⟨n,hn,ω,out,d,w⟩ := found
      obtain ⟨l,r⟩ := (P n).valueAt_bounds ω g
      refine ⟨_,⟨l,r⟩,?_⟩
      intro m hm ν good near
      exact consistent n hn m hm ω out ν good (cmp d near.1)
        (fun t ht => cmp (w t ht) (near.2 t ht))
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun n hn ω out near => (found ⟨n,hn,ω,out,near⟩).elim⟩
  choose F unit approx using pick
  exact ⟨T,u,F,by unfold u;positivity,unit,fun n hn ω out x a d w =>
    approx x a n hn ω out ⟨d,w⟩⟩

#print axioms select_value

end
end KiwiLean.R404.Triangular.Drive
