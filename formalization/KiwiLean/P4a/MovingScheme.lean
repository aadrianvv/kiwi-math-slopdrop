import KiwiLean.P4a.MovingOriginal

/-! The two physical observation schemes as fixed sets of logarithmic
times, restricted only by the chosen block or horizon. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
noncomputable section

def logIntegers : Set ℝ := {t | ∃ n : ℕ, 0 < n ∧ t = log n}

theorem logIntegers_inter (m s : ℝ) :
    logIntegers ∩ Icc m (m+s) = logGrid m s := by
  ext t
  exact and_comm

theorem univ_observed (m s : ℝ) : observed m s (univ ∩ Icc m (m+s)) := .inl (univ_inter _)

theorem integer_observed (m s : ℝ) : observed m s (logIntegers ∩ Icc m (m+s)) :=
  .inr (logIntegers_inter _ _)

variable {H ε C T : ℝ}

theorem continuous_decay {b : ℝ → ℝ} (he : 0 < ε) (hc : 0 ≤ C)
    (hb : ∀ t : ℝ, 1 ≤ t → |b t| ≤ C * t^(H-ε)) (m s : ℝ) (hm : 0 ≤ m) :
    ∀ t ∈ univ ∩ Icc m (m+s), |barrier H b t| ≤ C * exp (-ε*m) :=
  fun _ ht ↦ physical_bound he hc hm hb _ ht.2

theorem integer_decay {b : ℕ → ℝ} (he : 0 < ε) (hc : 0 ≤ C)
    (hb : ∀ n : ℕ, 0 < n → |b n| ≤ C * (n:ℝ)^(H-ε)) (m s : ℝ) :
    ∀ t ∈ logIntegers ∩ Icc m (m+s), |barrier H (integerBoundary b) t| ≤ C * exp (-ε*m) := by
  rw [logIntegers_inter]
  exact integer_bound he hc (fun n hn ↦ by rw [integerBoundary_natCast]; exact hb n hn)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {X : ℝ → Ω → ℝ}

theorem continuous_scheme (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (b : ℝ → ℝ) (hT : 0 < T) :
    continuousProb F b T = P.real (actual X (univ ∩ Icc 0 (log T)) (barrier H b)) := by
  rw [univ_inter]
  exact continuous_law F hJ h₀ h₁ hX hc b hT

theorem integer_scheme (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (b : ℕ → ℝ) (hT : 0 < T) :
    integerProb F b T =
      P.real (actual X (logIntegers ∩ Icc 0 (log T)) (barrier H (integerBoundary b))) := by
  have he := logIntegers_inter 0 (log T)
  rw [zero_add] at he
  rw [he]
  exact integer_law F hJ h₀ h₁ hX hc b hT

#print axioms continuous_scheme
#print axioms integer_scheme
#print axioms integer_decay
end
end KiwiLean.P4a.Moving
