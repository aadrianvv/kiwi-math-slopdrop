import KiwiLean.P5a.CrossingScheme
import KiwiLean.P5a.SpreadLower

/-! The finite crossing criterion implies the lower bound for all
spread-out laws. Construction of schemes for bounded-density laws is
a separate hypothesis, not a consequence of this file. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Real Renewal
open scoped ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {F : ℕ → ℝ}

/-- The auxiliary space may depend on the horizon. No infinite path
coupling shared by all horizons is needed. -/
def HasSchemes (X : ℕ → Ω → ℝ) (μ : Measure Ω) (F : ℕ → ℝ) : Prop :=
  ∃ a b d c A : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ d ∧ 0 ≤ A ∧
    ∀ᶠ n in atTop, 0 ≤ F n ∧ ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ),
      IsProbabilityMeasure ν ∧ Nonempty (Scheme ν X μ n (F n) a b d c A)

theorem HasSchemes.lower (h : HasSchemes X μ F) (hx : IID X μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  obtain ⟨a,b,d,c,A,ha,hb,hd,hA,hs⟩ := h
  let B := (1+4*A)*b
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*B*d*c / a^2))
  have hk₀ : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  have hk' : 2*B*d*c ≤ a^2 * k := by
    rw [mul_comm (a^2)]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hk.le)
  refine ⟨a^2 / (2*B*k),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hs] with n hn h
  obtain ⟨hF,Ξ,m,ν,hν,⟨e⟩⟩ := h
  exact (e.estimate hA).lower hx ha hB hd hF hn hk₀ hk'

def BoundedSchemes (F : ℕ → ℝ) : Prop :=
  ∀ (μ : Measure (ℕ → Mark)) [IsProbabilityMeasure μ] (Y : ℕ → (ℕ → Mark) → ℝ),
    CenteredWalk Y μ → (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ U : Set ℝ, MeasurableSet U →
      μ (Y 0 ⁻¹' U) ≤ C * volume U) → HasSchemes Y μ F

theorem BoundedSchemes.lower (h : BoundedSchemes F) : BoundedLower F :=
  fun μ _ Y hY hd ↦ (h μ Y hY hd).lower hY.toIID

/-- In particular, take F n = √n (log n)^(3/4). -/
theorem spread_out_lower_of_crossings (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω ↦ walk (sample X ω) k)))
    (h : BoundedSchemes F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n :=
  spread_out_lower hx hs h.lower

#print axioms HasSchemes.lower
#print axioms spread_out_lower_of_crossings
end
end KiwiLean.P5a.Crossing
