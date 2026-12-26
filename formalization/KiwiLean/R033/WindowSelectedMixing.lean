import KiwiLean.R033.WindowMixing
import KiwiLean.R033.SectionSelector

/-! A selected event on a remote block can be randomized, and can
use auxiliary variables outside the history. It suffices to bound its
signed discrepancy by an ordinary test on the remote path. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

theorem remote_coordinate {m : ℕ → ℕ} (big : Tendsto m atTop atTop)
    {E : ℕ → Set C(ℝ,ℝ)} (me : ∀ n, MeasurableSet (E n)) :
    RemoteEvents (fun n => reverseAt (m n) ⁻¹' E n) := by
  intro j _
  filter_upwards [big.eventually_ge_atTop j] with n hn
  refine ⟨reverseAt (m n-j) ⁻¹' E n,(reverseAt_continuous _).measurable (me n),?_⟩
  ext z
  change z (m n) ∈ E n ↔ z (j+(m n-j)) ∈ E n
  rw [Nat.add_sub_of_le hn]

theorem remote_selected_mixing {P : ℕ → ProbabilityMeasure ReverseHistory}
    {m : ℕ → ℕ} (big : Tendsto m atTop atTop) {B : Set ReverseHistory} {b : ℝ}
    (mix : ∀ {A : ℕ → Set ReverseHistory}, RemoteEvents A →
      Tendsto (fun n => (P n : Measure ReverseHistory).real (B ∩ A n) -
        b * (P n : Measure ReverseHistory).real (A n)) atTop (𝓝 0))
    {x y : ℕ → ℝ} (select : ∀ r d : ℝ, ∀ᶠ n in atTop, ∃ E : Set C(ℝ,ℝ), MeasurableSet E ∧
      r * x n - d * y n ≤ r * (P n : Measure ReverseHistory).real (B ∩ reverseAt (m n) ⁻¹' E)
        - d * (P n : Measure ReverseHistory).real (reverseAt (m n) ⁻¹' E)) :
    Tendsto (fun n => x n - b * y n) atTop (𝓝 0) := by
  classical
  have side (r : ℝ) : ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, r * (x n - b * y n) ≤ z n := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (select r (r*b))
    let E := fun n => if h : N ≤ n then (hN n h).choose else ∅
    have me (n) : MeasurableSet (E n) := by
      unfold E
      split
      · rename_i hn
        exact (hN n hn).choose_spec.1
      · exact MeasurableSet.empty
    have lim := (mix (remote_coordinate big me)).const_mul r
    rw [mul_zero] at lim
    refine ⟨_,lim,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [E,dite_eq_left hn,mul_sub,← mul_assoc]
    exact (hN n hn).choose_spec.2
  obtain ⟨u,hu,up⟩ := side 1
  obtain ⟨v,hv,lo⟩ := side (-1)
  have hn := hv.neg
  rw [neg_zero] at hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hu
  · filter_upwards [lo] with n h
    exact neg_le.mp (by simpa only [neg_one_mul] using h)
  · simpa only [one_mul] using up

theorem WindowHistories.selected_mixing {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s : ℝ} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P s l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {m : ℕ → ℕ} (big : Tendsto m atTop atTop)
    {B : Set ReverseHistory} (mb : MeasurableSet B) (nb : (μ : Measure ReverseHistory) (frontier B) = 0)
    {x y : ℕ → ℝ} (select : ∀ r d : ℝ, ∀ᶠ n in atTop, ∃ E : Set C(ℝ,ℝ), MeasurableSet E ∧
      r * x n - d * y n ≤ r * (P n : Measure ReverseHistory).real (B ∩ reverseAt (m n) ⁻¹' E)
        - d * (P n : Measure ReverseHistory).real (reverseAt (m n) ⁻¹' E)) :
    Tendsto (fun n => x n - (μ : Measure ReverseHistory).real B * y n) atTop (𝓝 0) := by
  exact remote_selected_mixing big (fun remote =>
    p.mixing cf fp agree weak remote mb nb) select

#print axioms WindowHistories.selected_mixing
end KiwiLean.R033
