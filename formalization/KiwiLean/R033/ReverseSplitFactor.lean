import KiwiLean.R033.PrefixInvariantFactor
import KiwiLean.R033.ReverseRows

/-! A weak limit can keep the cumulative paths until after the
resampling step. On histories tending to zero, resampling descends
to the row differences with the actual recovered suffix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory Topology

abbrev ReverseHead (m : ℕ) := Fin m → C(ℝ,ℝ)

def reverseSplit (m : ℕ) (z : ReverseHistory) : ReverseHead m × ReverseHistory :=
  ((initialSplit m (reverseRows z)).1,suffixAt m z)

theorem reverseSplit_continuous (m : ℕ) : Continuous (reverseSplit m) :=
  (continuous_pi fun j : Fin m => (continuous_apply j.val).comp reverseRows_continuous).prodMk
    (continuous_pi fun j => continuous_apply (m+j))

def reverseAccept (m : ℕ) (T : Set ℝ) (f : ℝ → ℝ) : Set (ReverseHead m × ReverseHistory) :=
  {z | ∀ t ∈ T, (∑ i, z.1 i t) + z.2 0 t ≤ f t}

def reverseRowAccept (m : ℕ) (T : Set ℝ) (f : ℝ → ℝ) : Set (ReverseHead m × ReverseHistory) :=
  {z | ∀ t ∈ T, (∑ i, z.1 i t) + reverseSum z.2 t ≤ f t}

theorem reverseAccept_closed (m : ℕ) (T : Set ℝ) (f : ℝ → ℝ) :
    IsClosed (reverseAccept m T f) := by
  simp only [reverseAccept, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le
    ((continuous_finsetSum _ (fun i _ => by fun_prop)).add (by fun_prop)) continuous_const

theorem reverseRowAccept_meas (m : ℕ) (T : Set ℝ) (f : ℝ → ℝ) :
    MeasurableSet (reverseRowAccept m T f) := by
  let R : ReverseHistory → ReverseHistory := fun z _ => reverseSum z
  have r : Measurable R := Measurable.of_eval (fun _ => reverseSum_measurable)
  exact (measurable_id.prodMap r) (reverseAccept_closed m T f).measurableSet

theorem reverse_split_to_row {P : Measure ReverseHistory} [IsProbabilityMeasure P]
    (small : ∀ᵐ z ∂P, Tendsto z atTop (𝓝 0)) {m : ℕ}
    (γ : Measure (ReverseHead m)) [IsProbabilityMeasure γ] (T : Set ℝ) (f : ℝ → ℝ)
    (inv : prefixUpdateKernel γ (reverseAccept m T f) ∘ₘ P.map (reverseSplit m) =
      P.map (reverseSplit m)) :
    prefixUpdateKernel γ (reverseRowAccept m T f) ∘ₘ (P.map reverseRows).map (initialSplit m) =
      (P.map reverseRows).map (initialSplit m) := by
  let F : ReverseHead m × ReverseHistory → ReverseHead m × ReverseHistory :=
    Prod.map id reverseRows
  have split := (reverseSplit_continuous m).measurable
  have rows := reverseRows_continuous.measurable
  have mf : Measurable F := measurable_id.prodMap rows
  have state : MeasurePreserving F (P.map (reverseSplit m)) ((P.map reverseRows).map (initialSplit m)) := by
    refine ⟨mf, ?_⟩
    rw [Measure.map_map mf split,Measure.map_map (initialSplit m).measurable rows]
    rfl
  have tail : ∀ᵐ z ∂P.map (reverseSplit m), reverseSum (reverseRows z.2) = z.2 0 := by
    apply (ae_map_iff split.aemeasurable ?_).mpr
    · filter_upwards [small] with z hz
      exact reverseSum_suffix hz m
    · exact measurableSet_eq_fun
        (reverseSum_measurable.comp (rows.comp measurable_snd))
        ((measurable_pi_apply 0).comp measurable_snd)
  refine prefix_invariant_factor state (MeasurePreserving.id γ)
    (reverseAccept_closed ..).measurableSet (reverseRowAccept_meas ..) ?_ inv
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae tail] with z hz
  change reverseSum (reverseRows z.1.2) = z.1.2 0 at hz
  simp only [reverseAccept, reverseRowAccept, Set.mem_ofPred_eq, id_eq, hz]

#print axioms reverse_split_to_row
end KiwiLean.R033
