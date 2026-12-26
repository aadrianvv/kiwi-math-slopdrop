import KiwiLean.R033.PhysicalTerminalRatio
import KiwiLean.R033.CoupledWholeRight
import KiwiLean.R033.SignedTerminalApproximation

/-! Conditional cost of the compact terminal coupling on the symmetric
event. The degree sequence may grow arbitrarily slowly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalConditional (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    (L η : ℝ) (n : ℕ) :=
  ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
    (symmetricFourEvent F (terminalCut n) L η)

theorem physical_terminal_budget (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ) {K : ℝ} (kp : 0 ≤ K) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto
      (fun n => (terminalConditional F W L η (d n)).real
        {z | b n ≤ wholeRightError F (d n) K z}) atTop (𝓝 0) := by
  obtain ⟨C,_,clock,int,bound,price⟩ := coupled_whole_right F ν H W raw ind noise good hg bp I
  let V := Measure.pi (fun _ : Fin 3 => W)
  let A := fun n => symmetricFourEvent F (terminalCut (d n)) L η
  let E := fun n => wholeRightError F (d n) K
  have pos (n) : 0 ≤ᵐ[V] E n := by
    filter_upwards [bound] with z hz
    exact (abs_nonneg _).trans (hz (d n) (even n) K 0 le_rfl kp false false)
  apply conditional_error_threshold (V:=V) (A:=A) (E:=E) (fun _ => symmetricFour_meas ..)
    (fun _ => int ..) pos
  have floor (n) : 0 ≤ (∫ z in A n, E n z ∂V)/V.real (A n) :=
    div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae (pos n))) measureReal_nonneg
  have middle : Tendsto (fun n => 3*(∫ x, |x| ∂ν)/sqrt (terminalScale (d n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (terminalScale_tendsto.comp big))
  have top := ((clock.comp big).const_mul (2*(1+K))).add middle
  rw [mul_zero,zero_add] at top
  refine squeeze_zero floor ?_ top
  intro n
  let R := terminalScale (d n)
  let S := Icc (log 2) (log R)
  let f := fun t => L * exp (-η * min (t-log 2) (log R-t))
  have rp : 0 < R := by unfold R terminalScale; positivity
  have ne : S.Nonempty := nonempty_Icc.mpr
    (log_le_log (by norm_num) (by unfold R terminalScale; simp))
  have band (x : ℝ) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ R :=
    ⟨(log_le_iff_le_exp (by norm_num)).mp hx.1,(le_log_iff_exp_le rp).mp hx.2⟩
  have cf : Continuous f := by unfold f; fun_prop
  have fp (x : ℝ) (_ : x ∈ S) : 0 ≤ f x := mul_nonneg lp (exp_pos _).le
  unfold A symmetricFourEvent
  rw [physical_wall_ends]
  exact price _ (even n) (d4 n) K kp S S ne ne band band f f f f cf cf cf cf fp fp fp fp

#print axioms physical_terminal_budget
end KiwiLean.R033
