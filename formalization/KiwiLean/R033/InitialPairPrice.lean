import KiwiLean.R033.InitialMixing
import KiwiLean.R033.SignedLaplaceFour

/-! Initial marks on the actual coupled coefficients decorrelate from
terminal tests. The other sign may be tested in the same experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowHistories.initial_pair_price {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {h : ℕ → ℕ} (big : Tendsto h atTop atTop)
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    (p : WindowHistories F P 0 (fun n => terminalStart (h n) 0) K g)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0)
    {k : ℕ} {S : ℕ → Set (DyadicWorld F)} (ms : ∀ᶠ n in atTop, InitialMark F k (S n))
    {D : Set C(ℝ,ℝ)} (md : MeasurableSet D)
    (nd : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier D) = 0) :
    let A n := terminalTest (terminalStart (h n) 0) 0 (g n)
    let M n := markedPairMass false F W (h n) (g n) (S n)
    let Q : Measure C(ℝ,ℝ) := μ.map (reverseSignedAt 0)
    Tendsto (fun n => M n (A n ∩ laplaceDecode ⁻¹' B) (A n ∩ laplaceDecode ⁻¹' D) -
      Q.real B * Q.real D * M n (A n) (A n)) atTop (𝓝 0) := by
  intro A M Q
  have ma (n) : MeasurableSet (A n) := terminalTest_meas ..
  let T n := A n ∩ laplaceDecode ⁻¹' D
  have mt (n) : MeasurableSet (T n) ∧ T n ⊆ A n :=
    ⟨(ma n).inter (laplaceDecode_meas md),inter_subset_left⟩
  have one := p.initial_mixing false big W ind noise cf fp agree weak mb nb ms
    (T:=T) (Eventually.of_forall mt)
  have two := p.initial_mixing true big W ind noise cf fp agree weak md nd ms
    (T:=A) (Eventually.of_forall fun n => ⟨ma n,subset_rfl⟩)
  change Tendsto (fun n => M n (A n ∩ laplaceDecode ⁻¹' B) (T n) -
    Q.real B * M n (A n) (T n)) atTop (𝓝 0) at one
  change Tendsto (fun n => M n (A n) (T n) -
    Q.real D * M n (A n) (A n)) atTop (𝓝 0) at two
  have lim := one.add (two.const_mul (Q.real B))
  rw [mul_zero,add_zero] at lim
  apply lim.congr
  intro n
  unfold T
  ring

#print axioms WindowHistories.initial_pair_price
end KiwiLean.R033
