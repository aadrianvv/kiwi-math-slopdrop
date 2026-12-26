import KiwiLean.R033.FourPrefixContact
import KiwiLean.R033.FourCompactTail

/-! Conditional agreement of the true polynomial and a cylinder on
any compact annulus inside the unit disk, in both orderings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem terminal_finite (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (L η : ℝ) (n : ℕ) :
    IsFiniteMeasure (terminalConditional F W L η n) := by
  let P := Measure.pi fun _ : Fin 3 => W
  let A := symmetricFourEvent F (terminalCut n) L η
  change IsFiniteMeasure (ProbabilityTheory.cond P A)
  by_cases h : P A = 0
  · rw [ProbabilityTheory.cond,Measure.restrict_eq_zero.mpr h,smul_zero]
    infer_instance
  let := cond_isProbabilityMeasure h
  infer_instance

def smallNegative (m : ℕ) (J : Set ℝ) : Set (ℕ → ℝ) :=
  {u | ∀ x ∈ J, (kac m u).eval x < 0}

theorem reflected_small_test (u : ℕ → ℝ) (J : Set ℝ) (m : ℕ) :
    u ∈ smallNegative m J ↔ ∀ x ∈ J, 0 < (kac m (fun i => -u i)).eval x := by
  simp only [smallNegative,mem_ofPred_eq,kac_eval,neg_mul,Finset.sum_neg_distrib,neg_pos]

theorem four_annulus_decision (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    (J : Set ℝ) (jc : IsCompact J) {a r : ℝ} (ap : 0 < a) (ar : a ≤ r) (r1 : r < 1)
    (rad : ∀ x ∈ J, a ≤ |x| ∧ |x| ≤ r) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop, ∀ rev : Bool,
      let V := terminalConditional F W L η (d n)
      let u := orderedDegree F (d n) rev
      V.real {z | ¬ (u z ∈ smallNegative (d n+1) J ↔ u z ∈ smallNegative m J)} < ε := by
  obtain ⟨s,rs,s1⟩ := exists_between r1
  have rp := ap.le.trans ar
  have sp := rp.trans_lt rs
  obtain ⟨C,cp,tail⟩ := four_compact_tail F ν H m2 W raw ind noise big lp η
  have half : 0 < ε/2 := by positivity
  have contact := four_prefix_contact F ν m0 m2 W raw ind noise big lp η J jc ap ar r1 rad sp.le s1 half
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  have rate : Tendsto (fun m : ℕ => C*r^m/(1-r)/s^m) atTop (𝓝 0) := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg rp sp.le)
      ((div_lt_one sp).2 rs)).const_mul (C/(1-r))
    rw [mul_zero] at lim
    exact lim.congr fun m => by rw [div_pow]; ring
  filter_upwards [contact,rate.eventually_lt_const half] with m small close
  have dp : 0 < s^m := pow_pos sp _
  filter_upwards [small,tail rp r1 m dp,grow.eventually_ge_atTop m,big.eventually_ge_atTop m]
    with n hn tn mh mn
  intro rev V u
  let : IsFiniteMeasure V := terminal_finite F W L η (d n)
  let Z := orderedReplica F rev
  let g := fun (y : DyadicWorld F) (j : Fin m) => -ordinaryPhysicalStream F y j.val
  let B := {z | s^m ≤ compactRemainder (u z) m (d n+1) r}
  let E := Z ⁻¹' (g ⁻¹' kacNear m J (s^m))
  have sub : {z | ¬ (u z ∈ smallNegative (d n+1) J ↔ u z ∈ smallNegative m J)} ⊆ B ∪ E := by
    intro z hz
    simp only [mem_ofPred_eq,reflected_small_test] at hz
    rcases changed_compact_sign (Nat.le_succ_of_le mn) (fun i => -u z i) J dp
        (fun x hx => (rad x hx).2) hz with b|b
    · left
      simpa only [B,mem_ofPred_eq,compactRemainder,abs_neg] using b
    · right
      have eq := congrArg (fun a : Fin m → ℝ => fun j => -a j)
        (orderedDegree_prefix (n:=d n) z mh rev)
      change g (Z z) ∈ kacNear m J (s^m)
      change (fun j : Fin m => -u z j.val) = g (Z z) at eq
      rw [←eq]
      exact b
  have dropped : V.real B < ε/2 := (tn rev).trans_lt close
  have tight : V.real E < ε/2 := hn rev
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans_lt
    ((add_lt_add dropped tight).trans_le (by linarith))

#print axioms four_annulus_decision
end KiwiLean.R033
