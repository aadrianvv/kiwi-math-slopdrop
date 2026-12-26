import KiwiLean.R033.TerminalPrefixSquares
import KiwiLean.R033.OriginAtomMass

/-! Strictly negative, small constant terms have vanishing conditional
probability even if the atom at exactly zero has positive mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_origin_atom (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let Z := fun z : Fin 3 → DyadicWorld F => if rev then z 1 else z 0
      V.real {z | -ordinaryPhysicalStream F (Z z) 0 ∈ Ioc 0 δ} < ε := by
  obtain ⟨k,price⟩ := terminal_prefix_squares F W ind noise big lp η
  let T := fun y => -ordinaryPhysicalStream F y 0
  have mt : Measurable T := ((measurable_pi_apply 0).comp raw.measurable).neg
  have lim := (tiny_positive_atom_free (W.map T)).const_mul ((3:ℝ)^k)
  rw [mul_zero] at lim
  obtain ⟨l,hl⟩ := (lim.eventually_lt_const (sq_pos_of_pos ep)).exists
  let δ := 1/((l:ℝ)+1)
  have dp : 0 < δ := by unfold δ; positivity
  have small : 3^k * W.real (T ⁻¹' Ioc 0 δ) < ε^2 := by
    change 3^k * (W.map T).real (Ioc 0 δ) < ε^2 at hl
    rwa [Measure.real,Measure.map_apply mt measurableSet_Ioc] at hl
  let E := {v : Fin 1 → ℝ | -v 0 ∈ Ioc 0 δ}
  have me : MeasurableSet E := (measurable_pi_apply (0:Fin 1)).neg measurableSet_Ioc
  refine ⟨δ,dp,?_⟩
  filter_upwards [price 1 Nat.one_pos E me] with n hn
  intro rev V Z
  have b := hn rev
  simp only [Nat.cast_one,one_pow,mul_one] at b
  exact lt_of_pow_lt_pow_left₀ 2 ep.le (b.trans_lt small)

#print axioms four_origin_atom
end KiwiLean.R033
