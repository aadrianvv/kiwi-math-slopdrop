import KiwiLean.R033.TruncatedPrefixInvariance
import KiwiLean.R033.ReverseRemoteProposal

/-! A fresh proposal that passes the compact test can fail on the full
window only when the old suffix lacks its gap or the new prefix is large. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
open scoped ENNReal Topology MeasureTheory

variable {m : ℕ}

def trialLaw (P : ProbabilityMeasure ReverseHistory) (γ : ProbabilityMeasure (ReverseHead m)) :=
  (P.map (reverseSplit m)).prod γ

theorem finite_trial_tail_of_gap {s hi : ℝ}
    (obsOf : ProbabilityMeasure ReverseHistory → (ℝ → ℝ) → ℝ → Prop)
    (tail : ∀ {ε : ℝ}, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ {P : ProbabilityMeasure ReverseHistory} {f : ℝ → ℝ} {w : ℝ}, R ≤ w → obsOf P f w →
        (P.map (reverseAt m) : Measure C(ℝ,ℝ)).real
          {y | ∀ t ∈ Icc (s-w) (s-R), y t ≤ f t - exp ((t-s)/2)}ᶜ ≤ ε)
    {γ : ProbabilityMeasure (ReverseHead m)}
    (small : ∀ᵐ w ∂(γ : Measure (ReverseHead m)), ∃ d : ℝ, w ∈ remotePrefix m s d)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ (f : ℝ → ℝ) {w : ℝ}, (i : ℝ) ≤ w →
      ∀ {P : ProbabilityMeasure ReverseHistory},
      obsOf P f w →
      (trialLaw P γ : Measure (ReverseTrial m))
        (prefixCandidate ⁻¹' (reverseAccept m (Icc (s-i) hi) f \ reverseAccept m (Icc (s-w) hi) f))
        ≤ ENNReal.ofReal ε := by
  obtain ⟨R,rp,gap⟩ := tail (half_pos ep)
  filter_upwards [remotePrefix_likely small (half_pos ep),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with i fresh big f w le P obs
  let G := {y : C(ℝ,ℝ) | ∀ t ∈ Icc (s-w) (s-R), y t ≤ f t - exp ((t-s)/2)}
  have mg : MeasurableSet G := by
    apply IsClosed.measurableSet
    simp only [G,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have good : (P.map (reverseAt m) : Measure C(ℝ,ℝ)) Gᶜ ≤ ENNReal.ofReal (ε/2) := by
    have H := gap (big.trans le) obs
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal H
  let Q : Measure (ReverseTrial m) := trialLaw P γ
  let Y : ReverseHead m × ReverseHistory → C(ℝ,ℝ) := fun z => z.2 0
  have py : MeasurePreserving Y (P.map (reverseSplit m) : Measure _) (P.map (reverseAt m) : Measure _) := by
    have my : Measurable Y := (measurable_pi_apply 0).comp measurable_snd
    refine ⟨my,?_⟩
    change ((P : Measure _).map (reverseSplit m)).map Y = (P : Measure _).map (reverseAt m)
    rw [Measure.map_map my (reverseSplit_continuous m).measurable]
    simp only [Function.comp_def,Y,reverseSplit,suffixAt,Nat.add_zero]
    rfl
  have first : MeasurePreserving (Y ∘ Prod.fst) Q (P.map (reverseAt m) : Measure _) :=
    py.comp measurePreserving_fst
  have second : MeasurePreserving Prod.snd Q (γ : Measure _) := measurePreserving_snd
  let H := remotePrefix m s i
  have bd : Q ((Y ∘ Prod.fst) ⁻¹' Gᶜ ∪ Prod.snd ⁻¹' Hᶜ) ≤ ENNReal.ofReal ε := by
    apply (measure_union_le ..).trans
    rw [first.measure_preimage mg.compl.nullMeasurableSet,
        second.measure_preimage (remotePrefix_closed ..).measurableSet.compl.nullMeasurableSet]
    apply (add_le_add good fresh).trans
    rw [← ENNReal.ofReal_add (half_pos ep).le (half_pos ep).le,add_halves]
  apply le_trans _ bd
  apply measure_mono
  intro z hz
  by_contra outside
  have g : z.1.2 0 ∈ G := by
    by_contra hn
    exact outside (Or.inl hn)
  have h : z.2 ∈ H := by
    by_contra hn
    exact outside (Or.inr hn)
  apply hz.2
  intro t ht
  rcases le_total (s-i) t with l|l
  · exact hz.1 t ⟨l,ht.2⟩
  have y := g t ⟨ht.1,l.trans (sub_le_sub_left big _)⟩
  exact (add_le_add (h t l) y).trans_eq (by ring)

theorem finite_trial_tail (F : FBM.{0} (1/2)) {s hi : ℝ}
    {γ : ProbabilityMeasure (ReverseHead m)}
    (small : ∀ᵐ w ∂(γ : Measure (ReverseHead m)), ∃ d : ℝ, w ∈ remotePrefix m s d)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ (f : ℝ → ℝ) {w : ℝ}, (i : ℝ) ≤ w →
      ∀ {P : ProbabilityMeasure ReverseHistory},
      Nonempty (ReverseObservation F (P.map (reverseAt m)) s f (fun y t => y t) w) →
      (trialLaw P γ : Measure (ReverseTrial m))
        (prefixCandidate ⁻¹' (reverseAccept m (Icc (s-i) hi) f \ reverseAccept m (Icc (s-w) hi) f))
        ≤ ENNReal.ofReal ε := by
  apply finite_trial_tail_of_gap (fun P f w =>
    Nonempty (ReverseObservation F (P.map (reverseAt m)) s f (fun y t => y t) w)) _ small ep
  intro δ hp
  obtain ⟨R,rp,gap⟩ := reverse_far_gap F hp
  exact ⟨R,rp,fun b o => gap b (fun _ => by fun_prop) o.some⟩

#print axioms finite_trial_tail
end KiwiLean.R033
