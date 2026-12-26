import KiwiLean.R033.BorelRoots
import KiwiLean.R033.ConditionalStreamLaw
import KiwiLean.R033.ResamplePrinted
import KiwiLean.R033.ThreePieceRead

/-! Strict negativity together with the actual leading sign. This is
measurable on the infinite iid sequence and depends only on the advertised
finite vector. Hence one can resample both ends independently. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

def negativeDegree (n : ℕ) : Set (ℕ → ℝ) :=
  {u | u n < 0 ∧ ∀ x : ℝ, (kac (n+1) u).eval x < 0}

theorem negativeDegree_meas (n : ℕ) : MeasurableSet (negativeDegree n) := by
  have E : negativeDegree n = {u : ℕ → ℝ | u n < 0} ∩ {u : ℕ → ℝ | u 0 < 0} ∩
      {u : ℕ → ℝ | Avoid (kac (n+1) u)} := by
    ext u
    have e : (kac (n+1) u).eval 0 = u 0 := by
      simp only [←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,Nat.zero_lt_succ,ite_true]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h,e.symm.trans_lt (g 0)⟩,fun x => (g x).ne⟩
    rintro ⟨⟨h,g⟩,a⟩
    refine ⟨h,?_⟩
    rcases (avoid_sign _).mp a with a|a
    · exact (g.not_ge (a 0 |>.le.trans_eq e)).elim
    exact a
  rw [E]
  exact ((measurableSet_lt (measurable_pi_apply n) measurable_const).inter
    (measurableSet_lt (measurable_pi_apply 0) measurable_const)).inter (avoid_borel _)

def finiteNegativeDegree (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  (fun u j => if hj : j < n+1 then u ⟨j,hj⟩ else 0) ⁻¹' negativeDegree n

theorem finiteNegativeDegree_meas (n : ℕ) : MeasurableSet (finiteNegativeDegree n) := by
  apply (negativeDegree_meas n).preimage
  apply Measurable.of_eval
  intro j
  split_ifs
  · exact measurable_pi_apply _
  exact measurable_const

theorem finiteNegativeDegree_iff (n : ℕ) (u : ℕ → ℝ) :
    seqPrefix (n+1) u ∈ finiteNegativeDegree n ↔ u ∈ negativeDegree n := by
  let v := fun j => if hj : j < n+1 then seqPrefix (n+1) u ⟨j,hj⟩ else 0
  have eq (j : ℕ) (hj : j < n+1) : v j = u j := by simp only [v,hj,dite_true,seqPrefix]
  have e : kac (n+1) v = kac (n+1) u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eq j (mem_range.mp hj)]
  change (v n < 0 ∧ ∀ x : ℝ, (kac (n+1) v).eval x < 0) ↔ _
  rw [e,eq n (Nat.lt_succ_self _)]
  rfl

theorem negativeDegree_mass {X : Type} [MeasurableSpace X] (W : Measure X)
    [IsProbabilityMeasure W] (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ)
    (P : X → ℕ → ℝ) (raw : MeasurePreserving (seqPrefix (n+1) ∘ P) W
      (Measure.pi (fun _ : Fin (n+1) => ν))) :
    W.real (P ⁻¹' negativeDegree n) =
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) := by
  have e : seqPrefix (n+1) ⁻¹' finiteNegativeDegree n = negativeDegree n :=
    Set.ext (finiteNegativeDegree_iff n)
  rw [←e,←Set.preimage_comp,measureReal_def,measureReal_def,
    raw.measure_preimage (finiteNegativeDegree_meas n).nullMeasurableSet,
    (seqPrefix_iid ν (n+1)).measure_preimage (finiteNegativeDegree_meas n).nullMeasurableSet]

theorem negativeDegree_resample {X : Type} [MeasurableSpace X] (W : Measure X)
    [IsProbabilityMeasure W] (ν : Measure ℝ) [IsProbabilityMeasure ν] (n H : ℕ)
    (P : X → ℕ → ℝ) (raw : MeasurePreserving (seqPrefix (n+1) ∘ P) W
      (Measure.pi (fun _ : Fin (n+1) => ν))) (A B E : Set X)
    (works : ∀ a ∈ A, ∀ b ∈ B, ∀ u ∈ E, threePiece n H (P a) (P b) (P u) ∈ negativeDegree n) :
    W.real A * W.real B * W.real E ≤ (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) := by
  have e : seqPrefix (n+1) ⁻¹' finiteNegativeDegree n = negativeDegree n :=
    Set.ext (finiteNegativeDegree_iff n)
  rw [←e,measureReal_def (μ:=Measure.infinitePi (fun _ : ℕ => ν)),(seqPrefix_iid ν (n+1)).measure_preimage
    (finiteNegativeDegree_meas n).nullMeasurableSet]
  apply resample_two_ends_lower W ν n H _ raw A B E _ (finiteNegativeDegree_meas n)
  intro z ha hb hu
  have eq : resampledEnds n H (seqPrefix (n+1) ∘ P) z =
      seqPrefix (n+1) (threePiece n H (P (z 0)) (P (z 1)) (P (z 2))) := by
    funext j
    simp only [resampledEnds,finiteEndSite,endSite,seqPrefix,Function.comp_apply,threePiece]
    split_ifs <;>rfl
  rw [eq,finiteNegativeDegree_iff]
  exact works _ ha _ hb _ hu

#print axioms negativeDegree_mass
#print axioms negativeDegree_resample
end KiwiLean.R033
