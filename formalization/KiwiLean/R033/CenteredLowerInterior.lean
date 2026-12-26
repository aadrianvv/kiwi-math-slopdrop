import KiwiLean.R033.PhysicalNegativeAll
import KiwiLean.R033.PhysicalTerminalFloor
import KiwiLean.R033.PhysicalSpliceLower

/-! A positive price on the full outer annulus follows from the uniform
terminal floor and the interior estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem interior_splice_annulus {F : FBM (1/2)} (n H : ℕ) {J : ℝ} (h : 2*exp J ≤ H) :
    physicalTerminalTest F n (exp J) ∩ physicalInteriorTest F n J ⊆
      physicalTerminalWord F n ⁻¹' spliceAnnulus n H := by
  rintro z ⟨t,i⟩ rev x lo hi
  rw [ordered_chart]
  have low : exp (-1/(2*exp J)) ≤ |x| := by
    refine le_trans (exp_le_exp.mpr ?_) lo
    rw [neg_div,neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) h)
  rcases le_total |x| (exp (-(exp J / terminalScale n))) with b|b
  · exact i rev x low b
  exact terminal_outer t rev b hi

theorem centered_lower_of_interior (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    (η : ℝ)
    (interior : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → (terminalConditional F W 0 η n).real (physicalInteriorTest F n J)ᶜ ≤ ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      b * (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F (terminalCut (d n)) 0 η)
        ≤ (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (d n)) := by
  obtain ⟨c,cp,floor⟩ := physical_terminal_floor F ν H W raw ind noise good hg bp I
    big even d4 η
  obtain ⟨J,near⟩ := (interior (half_pos cp)).exists
  apply physical_splice_lower F ν H m0 m2 W raw ind noise big even (η:=η) (half_pos cp)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * exp J)] with h hh
  filter_upwards [big.eventually near,floor (exp J) (exp_pos J).le] with n hn high
  let V := terminalConditional F W 0 η (d n)
  let : IsFiniteMeasure V := terminal_finite F W 0 η (d n)
  let E := physicalTerminalWord F (d n) ⁻¹' spliceAnnulus (d n) h
  let A := physicalInteriorTest F (d n) J
  have sub : physicalTerminalTest F (d n) (exp J) ⊆ E ∪ Aᶜ := by
    intro z hz
    by_cases hA : z ∈ A
    · exact Or.inl (interior_splice_annulus _ _ hh ⟨hz,hA⟩)
    exact Or.inr hA
  have p : c ≤ V.real E + V.real Aᶜ :=
    high.trans ((measureReal_mono sub).trans (measureReal_union_le ..))
  have small : V.real Aᶜ ≤ c/2 := hn (even n)
  change c/2 ≤ V.real E
  linarith

#print axioms centered_lower_of_interior
end KiwiLean.R033
