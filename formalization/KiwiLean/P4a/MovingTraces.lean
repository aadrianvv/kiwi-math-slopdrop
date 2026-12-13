import KiwiLean.P4a.MovingDensity
import KiwiLean.P4a.MovingDifference
import KiwiLean.P4a.WindowGrid

/-! Shift the fixed zero barrier, including its initial and terminal
restrictions, without requiring stationarity of a modified sample path
as a random element of a space of continuous functions. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Set
noncomputable section

variable {Ω E G : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
  {P : Measure Ω} {Z : ℝ → Ω → E} {X : ℝ → Ω → ℝ} {g : E → ℝ} {s : ℝ}

def pair (Z : ℝ → Ω → E) (m s : ℝ) (ω : Ω) : E × E := (Z m ω,Z (m+s) ω)

lemma pair_meas (hz : ∀ t, Measurable (Z t)) (m s : ℝ) :
    Measurable (pair Z m s) :=
  (hz _).prodMk (hz _)

lemma stationary_pair (hs : StationaryState Z P) (m s : ℝ) :
    P.map (pair Z m s) = P.map (pair Z 0 s) := by
  have he := ((hs m).comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply s))).map_eq
  unfold pair
  simpa only [Function.comp_def,zero_add,add_zero] using he.symm

omit [MeasurableSpace E] in
lemma window_level (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (m : ℝ) (hs : 0 ≤ s) :
    window Z g (grid s) m =ᵐ[P] level X m s 0 := by
  refine (window_grid he hc m hs).trans (Eventually.of_forall fun ω ↦ ?_)
  apply propext
  constructor
  · intro h t ht
    simpa only [add_sub_cancel] using h (t-m) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  intro h t ht
  exact h (m+t) ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩

lemma traceLaw_congr {F : Ω → G} {A B : Set Ω} (h : A =ᵐ[P] B) :
    traceLaw P F A = traceLaw P F B := by rw [traceLaw,traceLaw,Measure.restrict_congr_set h]

private lemma shift_law (hs : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hg : Measurable g) (m s : ℝ) {F : (ℝ → E) → G} (hF : Measurable F) :
    traceLaw P (fun ω ↦ F (fun t ↦ Z (m+t) ω)) (window Z g (grid s) m) =
      traceLaw P (fun ω ↦ F (fun t ↦ Z t ω)) (window Z g (grid s) 0) := by
  ext1 D hd
  have hfm : Measurable (fun ω ↦ F (fun t ↦ Z (m+t) ω)) :=
    hF.comp (Measurable.of_eval (fun i ↦ hz (m+i)))
  have hf₀ : Measurable (fun ω ↦ F (fun t ↦ Z t ω)) := hF.comp (Measurable.of_eval hz)
  rw [traceLaw_apply hfm hd,traceLaw_apply hf₀ hd]
  let V : Set (ℝ → E) := {z | ∀ i, g (z (grid s i)) ≤ 0}
  have hv : MeasurableSet V := by
    simp only [V,ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hg.comp (measurable_pi_apply _)) measurable_const
  have he := congrArg (fun M : Measure (ℝ → E) ↦ M (F ⁻¹' D ∩ V)) (hs m).map_eq
  change P.map (fun ω t ↦ Z t ω) (F ⁻¹' D ∩ V) =
    P.map (fun ω t ↦ Z (m+t) ω) (F ⁻¹' D ∩ V) at he
  rw [Measure.map_apply (Measurable.of_eval hz) ((hF hd).inter hv),
    Measure.map_apply (Measurable.of_eval (fun i ↦ hz (m+i))) ((hF hd).inter hv)] at he
  simpa only [window,zero_add,V,preimage_inter,preimage_ofPred_eq,preimage_preimage,
    Function.comp_def] using he.symm

theorem fixed_pair (hs : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hg : Measurable g) (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (m : ℝ) (ht : 0 ≤ s) :
    traceLaw P (pair Z m s) (level X m s 0) =
      traceLaw P (pair Z 0 s) (window Z g (grid s) 0) := by
  rw [← traceLaw_congr (window_level he hc m ht)]
  unfold pair
  simpa only [add_zero,zero_add] using shift_law hs hz hg m s
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply s))

theorem fixed_single (hs : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hg : Measurable g) (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (m : ℝ) (ht : 0 ≤ s) :
    traceLaw P (Z m) (level X m s 0) = traceLaw P (Z 0) (window Z g (grid s) 0) := by
  rw [← traceLaw_congr (window_level he hc m ht)]
  simpa only [add_zero] using shift_law hs hz hg m s (measurable_pi_apply 0)

#print axioms stationary_pair
#print axioms fixed_pair
#print axioms fixed_single
end
end KiwiLean.P4a.Moving
