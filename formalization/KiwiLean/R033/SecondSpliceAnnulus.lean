import KiwiLean.R033.SecondInteriorBound
import KiwiLean.R033.SecondSpliceZones
import KiwiLean.R033.SecondRightTest
import KiwiLean.R033.PhysicalNegativeAll

/-! A positive price on the full mixed annulus from the centered
negative terminal test and the two conditional interior estimates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem second_splice_annulus_inner {F : FBM (1/2)} (n H : ℕ) {J a : ℝ} (h : 2*exp J ≤ H) :
    secondRightTest F n 0 (exp J) ∩ secondNegativeInterior F n J ∩ secondPositiveExterior F n a J ⊆
      physicalTerminalWord F n ⁻¹' secondSpliceAnnulus n H a := by
  rw [secondRight_zero]
  rintro z ⟨⟨t,i⟩,p⟩ rev x lo hi
  have low : exp (-1/(2*exp J)) ≤ x := by
    refine le_trans (exp_le_exp.mpr ?_) lo
    rw [neg_div,neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) h)
  constructor
  · rw [ordered_chart]
    rcases le_total x (exp (-(exp J / terminalScale n))) with b|b
    · exact i rev x low b
    have pos : 0 < terminalScale n := by unfold terminalScale; positivity
    have xp := (exp_pos _).trans_le lo
    let w := -(log x) * terminalScale n
    have hw : w ∈ Icc 0 (exp J) := by
      refine ⟨mul_nonneg (neg_nonneg.mpr (log_nonpos xp.le hi)) pos.le,?_⟩
      exact (le_div_iff₀ pos).mp (neg_le.mp ((le_log_iff_exp_le xp).mpr b))
    have s := t rev w hw
    rw [show w / terminalScale n = -log x from mul_div_cancel_right₀ _ pos.ne',
      neg_neg,exp_log xp] at s
    exact s
  simpa only [neg_one_mul,←sub_eq_add_neg] using
    (neg_pos.mpr (p rev x low hi)).trans_eq (drift_chart_eval F n a z rev x).symm

theorem second_splice_annulus_lower (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n))
    {a η c : ℝ} (ap : 0 < a) (hp : 0 < η) (cp : 0 < c)
    (terminal : ∀ K : ℝ, 0 ≤ K → ∀ᶠ n in atTop, c ≤
      (secondConditional F W 0 η (d n)).real (secondRightTest F (d n) 0 K)) :
    ∀ᶠ h : ℕ in atTop, ∀ᶠ n in atTop, c/2 ≤ (secondConditional F W 0 η (d n)).real
      (physicalTerminalWord F (d n) ⁻¹' secondSpliceAnnulus (d n) h a) := by
  obtain ⟨J,neg,pos⟩ := ((second_negative_bound F ν H W raw ind noise good hg bp I
    (le_refl 0) hp (half_pos (half_pos cp))).and
      (second_positive_bound F ν H m0 m2 W raw ind noise ap (le_refl 0) η
        (half_pos (half_pos cp)))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * exp J)] with h hh
  filter_upwards [big.eventually neg,big.eventually pos,terminal (exp J) (exp_pos J).le]
    with n hn pn high
  let V := secondConditional F W 0 η (d n)
  let : IsFiniteMeasure V := by unfold V secondConditional; infer_instance
  let E := physicalTerminalWord F (d n) ⁻¹' secondSpliceAnnulus (d n) h a
  let A := secondNegativeInterior F (d n) J
  let B := secondPositiveExterior F (d n) a J
  have sub : secondRightTest F (d n) 0 (exp J) ⊆ E ∪ (Aᶜ ∪ Bᶜ) := by
    intro z hz
    by_cases hA : z ∈ A
    · by_cases hB : z ∈ B
      · exact Or.inl (second_splice_annulus_inner _ _ hh ⟨⟨hz,hA⟩,hB⟩)
      exact Or.inr (Or.inr hB)
    exact Or.inr (Or.inl hA)
  have p : c ≤ V.real E + V.real (Aᶜ ∪ Bᶜ) :=
    high.trans ((measureReal_mono sub).trans (measureReal_union_le ..))
  have small : V.real (Aᶜ ∪ Bᶜ) ≤ c/2 := (measureReal_union_le ..).trans
    ((add_le_add (hn (even n)) (pn (even n))).trans_eq (add_halves _))
  change c/2 ≤ V.real E
  linarith only [p,small]

#print axioms second_splice_annulus_lower
end KiwiLean.R033
