import KiwiLean.R033.ReverseJointLimit
import KiwiLean.R033.ReverseSplitFactor

/-! A common physical Gaussian prefix at each positive dyadic cut.
The law lives on the actual finite row space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reversePrefixRead {m : ℕ} (t : ℝ) (w : ReverseHead m) : ℝ := ∑ i, w i t

def StandardReversePrefix (γ : ∀ m, Measure (ReverseHead m)) (s hi : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    IsGaussianProcess reversePrefixRead (γ m) ∧
    (∀ t, (∫ w, reversePrefixRead t w ∂γ m) = 0) ∧
    (∀ t u, cov[reversePrefixRead t,reversePrefixRead u;γ m] =
      windowKernel (exp (reverseClock s m)) (exp hi) t u)

def StandardReversePrefix.law {γ : ∀ m, Measure (ReverseHead m)}
    [∀ m, IsProbabilityMeasure (γ m)] {s hi : ℝ} (std : StandardReversePrefix γ s hi)
    {m : ℕ} (hm : 0 < m) : PathLaw (windowKernel (exp (reverseClock s m)) (exp hi)) where
  Ω := ReverseHead m
  μ := γ m
  X := reversePrefixRead
  meas t := (continuous_finsetSum _ (fun i _ => by fun_prop)).measurable
  cont w := continuous_finsetSum _ (fun i _ => (w i).continuous)
  gaussian := (std m hm).1
  mean := (std m hm).2.1
  covar := (std m hm).2.2

def ReverseInvariant (μ : ProbabilityMeasure ReverseHistory)
    (γ : ∀ m, Measure (ReverseHead m)) (hi : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, prefixUpdateKernel (γ m) (reverseAccept m (Iic hi) f) ∘ₘ
    (μ : Measure ReverseHistory).map (reverseSplit m) =
      (μ : Measure ReverseHistory).map (reverseSplit m)

theorem reverseClock_wide {s hi : ℝ} (le : s ≤ hi) {m : ℕ} (hm : 0 < m) :
    2 * exp (reverseClock s m) ≤ exp hi := by
  calc
    _ = exp (log 2 + reverseClock s m) := by rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := exp_le_exp.mpr (by
      unfold reverseClock
      have ml : (1:ℝ) ≤ m := by exact_mod_cast hm
      linarith only [le,le_mul_of_one_le_left (log_pos (by norm_num : (1:ℝ)<2)).le ml])

theorem reverse_joint_cut {F : FBM.{0} (1/2)} {γ : ∀ m, Measure (ReverseHead m)}
    [∀ m, IsProbabilityMeasure (γ m)] {s hi : ℝ} {f : ℝ → ℝ}
    (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : Measure ReverseHistory} {m : ℕ} (hm : 0 < m)
    (p : ReverseTailLimit F P m (reverseClock s m) f reverseSum (fun y t => y t))
    (q : ReverseTailLimit F Q m (reverseClock s m) f reverseSum (fun y t => y t)) :
    Nonempty (ReverseLimitCut C(ℝ,ℝ) F P Q (γ m) (reverseRowAccept m (Iic hi) f)) := by
  refine ⟨{
    a := exp (reverseClock s m)
    b := exp hi
    pos := exp_pos _
    wide := reverseClock_wide le hm
    law := std.law hm
    read := id
    push := MeasurePreserving.id _
    wall := f
    cont := cf
    nonneg := ?_
    encode := reverseSum
    measurable := reverseSum_measurable
    tail := fun y t => y t
    eval := fun _ => by fun_prop
    left := ?_
    right := ?_
    H := univ
    meas := MeasurableSet.univ
    full := ae_of_all _ (fun _ => mem_univ _)
    section_iff := ?_
  }⟩
  · simp only [log_exp]
    exact fun t ht => fp t ht.2
  · rwa [log_exp]
  · rwa [log_exp]
  · intro w _ y
    simp only [reverseRowAccept,reverseSection,mem_ofPred_eq,mem_Iic,log_exp]
    rfl

#print axioms reverse_joint_cut
end KiwiLean.R033
