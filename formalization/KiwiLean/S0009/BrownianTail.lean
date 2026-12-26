import KiwiLean.S0009.MatchTransfer
import KiwiLean.S0009.SimpleExists
import KiwiLean.S0009.LowerCost
import KiwiLean.S0009.SoftCost

/-! The sharp Brownian favourite-location tail. The constants are
absolute. Any choice of maximizer works, with outer probability
for a selection not assumed measurable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]

lemma transfer_probability (B : IsBrownianReal X P) (S : Simple μ)
    {x : ℝ} (xp : 0 < x)
    {L : Ω → ℝ → ℝ} {U : Ω → ℝ}
    (d : ∀ᵐ ω ∂P, Density (sample X ω) (L ω) ∧ ∀ y, L ω y ≤ L ω (U ω))
    {l r : ℝ} (lo : ∀ᶠ n in atTop, l ≤ μ.real (Witness n x))
    (hi : ∀ᶠ n in atTop, μ.real (SoftHit n x) ≤ r) :
    l ≤ P.real {ω | x < U ω} ∧ P.real {ω | x < U ω} ≤ r := by
  let G := {ω | Density (sample X ω) (L ω) ∧ ∀ y, L ω y ≤ L ω (U ω)}
  have E (A : Set Ω) : P.real A = P.real (A ∩ G) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [d] with ω g
    exact propext ⟨fun h => ⟨h,g⟩,fun h => h.1⟩
  let A := {ω | x < U ω}
  constructor
  · by_contra! p
    have H := measureReal_union_le (μ := P) A Aᶜ
    rw [union_compl_self,probReal_univ] at H
    have Q : 1-l < P.real (Aᶜ ∩ G) := by rw [←E];change P.real A < l at p;linarith
    obtain ⟨n,w,h,ω,t,T⟩ := match_transfer B S xp (U := U) (L := L) (fun _ z => z.2) Q lo
    exact t.1 (T.lower h)
  by_contra! p
  have H : ∀ᶠ n in atTop, 1-r ≤ μ.real (SoftHit n x)ᶜ := by
    filter_upwards [hi] with n h
    rw [probReal_compl_eq_one_sub (softHit_meas n x)]
    linarith
  have Q : 1-(1-r) < P.real (A ∩ G) := by rw [←E];change r < P.real A at p;linarith
  obtain ⟨n,w,h,ω,t,T⟩ := match_transfer B S xp (U := U) (L := L) (fun _ z => z.2) Q H
  exact h (T.upper t.1)

/-- Time-one occupation-density normalization for a Brownian path.
The local time is specified by its integrals on closed intervals. -/
def LocalTimeOne (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (L : Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Continuous (L ω) ∧ ∀ a b : ℝ, a ≤ b →
    volume.real {t ∈ Ico (0:ℝ) 1 | X t.toNNReal ω ∈ Icc a b} = ∫ y in Icc a b, L ω y

theorem favourite_location_tail (B : IsBrownianReal X P) {L : Ω → ℝ → ℝ}
    (lt : LocalTimeOne X P L) {U : Ω → ℝ}
    (fave : ∀ᵐ ω ∂P, ∀ y, L ω y ≤ L ω (U ω)) :
    0 < Tilt.lowerConstant ∧ 0 < Tilt.upperConstant ∧
    ∀ᶠ x : ℝ in atTop, Tilt.lowerConstant*price x ≤ P.real {ω | x < U ω} ∧
      P.real {ω | x < U ω} ≤ Tilt.upperConstant*price x := by
  obtain ⟨μ,inst,S⟩ := simple_exists
  have d : ∀ᵐ ω ∂P, Density (sample X ω) (L ω) ∧ ∀ y, L ω y ≤ L ω (U ω) := by
    filter_upwards [B.cont,lt,fave] with ω h q g
    exact ⟨⟨h.comp continuous_real_toNNReal,q.1,q.2⟩,g⟩
  refine ⟨Tilt.lowerConstant_pos,Tilt.upperConstant_pos,?_⟩
  filter_upwards [Tilt.lower_cost S,eventually_ge_atTop (65536:ℝ)] with x k p
  have F : ∀ᶠ n : ℕ in atTop, x ≤ 2*log n := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop x)] with n e
    change x ≤ log n at e
    linarith
  exact transfer_probability B S (by linarith : 0 < x) d
    (F.mono fun n h => k n h) (F.mono fun n h => Tilt.soft_cost S n p h)

#print axioms favourite_location_tail

end KiwiLean.S0009
