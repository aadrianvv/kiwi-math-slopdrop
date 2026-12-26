import KiwiLean.S0003.MeanCells
import KiwiLean.S0003.ClearLaw
import KiwiLean.S0003.PoissonSeries
import Mathlib.MeasureTheory.Integral.Pi

/-! The finite-dimensional law of the cell containing any anchor.
Averaging iid planes and then the Poisson sample size produces
the exponential of the mean projected width. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def sampleJoined (x : Coord d) (Y : Finset (Coord d)) (n : ℕ) :
    Set ((Fin n → Θ) × (Fin n → ℝ)) :=
  {w | Joined (fun i => F (w.1 i)) w.2 Finset.univ x Y}

def width (Y : Finset (Coord d)) := ∫ θ, breadth Y (F θ) ∂ν

def sameProbability (β : ℝ) (Y : Finset (Coord d)) := exp (-(β/2)*width ν F Y)

variable (c : ∀ x, Continuous (fun t => F t x))
include c

omit [CompactSpace Θ] in
lemma joined_meas (x : Coord d) (Y : Finset (Coord d)) (n : ℕ) :
    MeasurableSet (sampleJoined F x Y n) := by
  apply IsOpen.measurableSet
  have E : sampleJoined F x Y n =
      ⋂ i : Fin n, {w | w.2 i ∈ clear Y x (F (w.1 i))} := by
    ext w
    simp [sampleJoined,joined_iff]
  rw [E]
  apply isOpen_iInter_of_finite
  intro i
  simp only [clear_iff,ofPred_or,ofPred_forall]
  exact (isOpen_biInter_finset fun y _ => isOpen_lt ((continuous_apply i).comp continuous_snd)
    ((c _).comp ((continuous_apply i).comp continuous_fst))).union
    (isOpen_biInter_finset fun y _ => isOpen_lt ((c _).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply i).comp continuous_snd))

omit [SecondCountableTopology Θ] in
lemma breadth_integrable (Y : Finset (Coord d)) :
    Integrable (fun θ => breadth Y (F θ)) ν := by
  have H : Continuous (fun θ => breadth Y (F θ)) := by
    unfold breadth large small
    apply Continuous.sub
    · exact Continuous.finset_sup'_apply _ (fun i _ => c i)
    exact Continuous.finset_inf'_apply _ (fun i _ => c i)
  exact integrableOn_univ.mp (H.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

lemma sample_joint {T : ℝ} (p : 0 < T) {x : Coord d} {Y : Finset (Coord d)}
    (b : ∀ θ, ∀ y ∈ cluster Y, |F θ (x+y)| ≤ T) (n : ℕ) :
    (sampleLaw ν n T).real (sampleJoined F x Y n) = (1-1/(2*T)*width ν F Y)^n := by
  let inst := offset_prob p
  let P := sampleLaw ν n T
  let instP : IsProbabilityMeasure P := by unfold P sampleLaw;infer_instance
  have M := joined_meas F c x Y n
  have J (θ : Fin n → Θ) :
      (∫ a : Fin n → ℝ, flag ((θ,a) ∈ sampleJoined F x Y n) ∂iid (Fin n) (offsetLaw T)) =
        ∏ i, (1-1/(2*T)*breadth Y (F (θ i))) := by
    have G : Measurable (fun a : Fin n → ℝ => (θ,a)) :=
      measurable_const.prodMk measurable_id
    have H := M.preimage G
    have R := integral_flag H (iid (Fin n) (offsetLaw T))
    have L := joined_probability p (x := x) (Y := Y) (fun i => F (θ i)) (fun i => b (θ i))
    exact R.trans L
  rw [←integral_flag M,sampleLaw,integral_prod _ (integrable_flag M P)]
  simp_rw [J]
  unfold iid
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => Θ) (fun _ θ => 1-1/(2*T)*breadth Y (F θ)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,integral_sub (integrable_const _)
      ((breadth_integrable ν F c Y).const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  rfl

theorem finite_cell_law (β : ℝ) {T : ℝ} (p : 0 < T) {x : Coord d} {Y : Finset (Coord d)}
    (b : ∀ θ, ∀ y ∈ cluster Y, |F θ (x+y)| ≤ T) :
    HasSum (fun n => poisson (β*T) n*(sampleLaw ν n T).real (sampleJoined F x Y n))
      (sameProbability ν F β Y) := by
  simp_rw [sample_joint ν F c p b]
  have E : -(β*T)+β*T*(1-1/(2*T)*width ν F Y) = -(β/2)*width ν F Y := by field_simp;ring
  unfold sameProbability
  rw [←E]
  exact poisson_powers _ _

end Arrangement
end KiwiLean.S0003
