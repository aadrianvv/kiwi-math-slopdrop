import KiwiLean.R033.ReverseSplitFactor
import KiwiLean.R033.PhysicalFreshContact

/-! Compact tests have null boundary even when the cumulative history
has a singular law. Only the fresh prefix carries the window Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace
open scoped ENNReal MeasureTheory Topology

variable {m : ℕ} {a b : ℝ}

def reverseMargin (m : ℕ) (f : C(ℝ,ℝ)) (z : ReverseHead m × ReverseHistory) : C(ℝ,ℝ) :=
  (∑ i, z.1 i) + z.2 0 - f

theorem reverse_strict_interior {T : Set ℝ} (tk : IsCompact T) {f : ℝ → ℝ} (cf : Continuous f)
    {z : ReverseHead m × ReverseHistory} (h : ∀ t ∈ T, (∑ i, z.1 i t) + z.2 0 t < f t) :
    z ∈ interior (reverseAccept m T f) := by
  let M := reverseMargin m ⟨f,cf⟩
  have cm : Continuous M := by
    unfold M reverseMargin
    exact ((continuous_finsetSum _ (fun i _ => by fun_prop)).add (by fun_prop)).sub continuous_const
  have op := (ContinuousMap.isOpen_setOfPred_mapsTo tk (isOpen_Iio (a:=(0:ℝ)))).preimage cm
  have calcM (u : ReverseHead m × ReverseHistory) (t : ℝ) :
      M u t = (∑ i, u.1 i t) + u.2 0 t - f t := by
    simp [M,reverseMargin,ContinuousMap.sum_apply]
  refine interior_maximal ?_ op (show MapsTo (M z) T (Iio (0:ℝ)) from ?_)
  · intro u hu t ht
    have hu' : M u t < 0 := hu ht
    rw [calcM] at hu'
    exact (sub_neg.mp hu').le
  · intro t ht
    change M z t < 0
    rw [calcM]
    exact sub_neg.mpr (h t ht)

theorem reverse_contact_slice {J L : ℝ} (ap : 0 < a) (wide : 2*a ≤ b) (jp : 0 ≤ J)
    (lp : 0 ≤ L) (Q : PathLaw (windowKernel a b))
    {γ : Measure (ReverseHead m)} [IsProbabilityMeasure γ]
    {read : ReverseHead m → Q.Ω} (push : MeasurePreserving read γ Q.μ)
    (eval : ∀ᵐ w ∂γ, ∀ t, Q.X t (read w) = ∑ i, w i t)
    {f : ℝ → ℝ} (cf : Continuous f) (y : ReverseHistory) :
    γ {w | (w,y) ∈ frontier (reverseAccept m (Icc (log a-J) (log a+L)) f)} = 0 := by
  let T := Icc (log a-J) (log a+L)
  have : Nonempty T := ⟨⟨log a,by constructor <;> linarith⟩⟩
  let t : ℕ → ℝ := fun i => denseSeq T i
  let g : ℝ → ℝ := fun r => f r - y 0 r
  have cg : Continuous g := cf.sub (y 0).continuous
  have lower : BddBelow (range (g ∘ t)) :=
    (isCompact_Icc.image cg).bddBelow.mono (by
      rintro _ ⟨i,rfl⟩
      exact ⟨t i,(denseSeq T i).2,rfl⟩)
  have null := fresh_physical_clock_null ap wide jp lp Q t (g ∘ t)
    (fun i => (denseSeq T i).2) lower
  have out := push.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp null)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [out,eval] with w safe val
  intro boundary
  apply safe
  have accepted : (w,y) ∈ reverseAccept m T f :=
    (reverseAccept_closed ..).closure_eq ▸ boundary.1
  constructor
  · intro i
    change Q.X (t i) (read w) ≤ g (t i)
    rw [val]
    exact le_sub_iff_add_le.mpr (accepted _ (denseSeq T i).2)
  intro n strict
  apply boundary.2
  apply reverse_strict_interior isCompact_Icc cf
  intro u hu
  have far : Q.X u (read w) ≤ g u - 1/((n:ℝ)+1) := by
    apply (denseRange_denseSeq T).induction_on
      (p:=fun x => Q.X x (read w) ≤ g x - 1/((n:ℝ)+1)) ⟨u,hu⟩
      (isClosed_le ((Q.cont _).comp continuous_subtype_val)
        ((cg.comp continuous_subtype_val).sub continuous_const))
    exact strict
  rw [val] at far
  exact lt_sub_iff_add_lt.mp (far.trans_lt (sub_lt_self _ (by positivity)))

theorem reverse_proposal_boundary {J L : ℝ} (ap : 0 < a) (wide : 2*a ≤ b) (jp : 0 ≤ J)
    (lp : 0 ≤ L) (Q : PathLaw (windowKernel a b))
    {γ : Measure (ReverseHead m)} [IsProbabilityMeasure γ]
    {read : ReverseHead m → Q.Ω} (push : MeasurePreserving read γ Q.μ)
    (eval : ∀ᵐ w ∂γ, ∀ t, Q.X t (read w) = ∑ i, w i t)
    {f : ℝ → ℝ} (cf : Continuous f)
    (P : Measure (ReverseHead m × ReverseHistory)) [IsFiniteMeasure P] :
    P.prod γ (frontier (prefixCandidate ⁻¹' reverseAccept m (Icc (log a-J) (log a+L)) f)) = 0 := by
  let A := reverseAccept m (Icc (log a-J) (log a+L)) f
  have cont : Continuous (prefixCandidate (X:=ReverseHead m) (Y:=ReverseHistory)) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  apply measure_mono_null (cont.frontier_preimage_subset A)
  rw [Measure.prod_apply (cont.measurable isClosed_frontier.measurableSet)]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ fun z => reverse_contact_slice ap wide jp lp Q push eval cf z.2

#print axioms reverse_proposal_boundary
end KiwiLean.R033
