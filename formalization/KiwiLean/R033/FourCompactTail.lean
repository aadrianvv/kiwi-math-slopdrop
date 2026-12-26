import KiwiLean.R033.TerminalPrefixSquares
import KiwiLean.R033.OriginalCompactTail
import KiwiLean.R033.ExactPrefixDirection

/-! Quantitative tail after the original prefix, conditioned on
the actual four symmetric barriers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_compact_tail (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ m : ℕ, ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let R := fun z => compactRemainder (orderedDegree F (d n) rev z) m (d n+1) r
      V.real {z | δ ≤ R z} ≤ C*r^m/(1-r)/δ := by
  obtain ⟨C,cp,price⟩ := original_compact_truncation F ν H m2
  refine ⟨C,cp,?_⟩
  intro r rp r1 m δ dp
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  filter_upwards [grow.eventually_ge_atTop 2,big.eventually_ge_atTop m] with i hi mi
  intro rev V R
  let n := d i
  let h := terminalCut n
  let A := symmetricPhysicalEvent F h L η
  let P := Measure.pi fun _ : Fin 3 => W
  let u := orderedDegree F n rev
  let D := (h:ℝ)+2
  let S := Icc (log 2) (log D)
  let f := fun t => L * exp (-η * min (t-log 2) (log D-t))
  have Dp : 0 < D := by unfold D; positivity
  have two : (0:ℝ) < 2 := by norm_num
  have ne : S.Nonempty := nonempty_Icc.mpr (log_le_log two (by unfold D; simp))
  have band (x) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ D := by
    exact ⟨(log_le_iff_le_exp two).mp hx.1,(le_log_iff_exp_le Dp).mp hx.2⟩
  have cf : Continuous f := by unfold f; fun_prop
  have fp (x) (_ : x ∈ S) : 0 ≤ f x := mul_nonneg lp (exp_pos _).le
  have ma : MeasurableSet A := physical_signed_meas F h S ne cf cf
  have me : MeasurableSet (endsEvent A A) :=
    (ma.preimage (measurable_pi_apply (0:Fin 3))).inter (ma.preimage (measurable_pi_apply (1:Fin 3)))
  have Dg := degreeAssembly_law n ν W raw
  have integ (j : ℕ) (hj : j < n+1) : Integrable (fun z => u z j) P := by
    let l : Fin (n+1) := ⟨if rev then n-j else j,by split <;> omega⟩
    exact ((measurePreserving_eval (fun _ : Fin (n+1) => ν) l).comp Dg).hasLaw.integrable_comp
      (H.integrable (by norm_num))
  have mn : m ≤ n+1 := Nat.le_succ_of_le mi
  have tr := (price W raw ind noise n hi S ne band (fun _ => f) (fun _ => cf)
    (fun _ => fp) r rp r1 m mn rev).1
  have mark := conditional_markov_real P me (f:=R)
    (fun z => Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg rp _)))
    (compact_remainder_integrable P (fun j z => u z j) r m (n+1) integ) dp
  have eq : V = ProbabilityTheory.cond P (endsEvent A A) := by
    unfold V terminalConditional symmetricFourEvent
    rw [physical_wall_ends]
    rfl
  rw [eq,Measure.real,cond_apply me,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,←div_eq_mul_inv]
  exact mark.trans (div_le_div_of_nonneg_right tr dp.le)

#print axioms four_compact_tail
end KiwiLean.R033
