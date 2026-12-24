import KiwiLean.P5a.EventSource

/-! A realized skeleton crossing, not an assumed event law. The path
is a deterministic function of a stream of iid proposal-uniform pairs.
The horizon is arbitrary and the proposal distribution need not be
discrete, bounded, or symmetric. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

def trial (R x : ℝ) : ℕ → Tape → ℝ
  | 0, _ => x
  | n+1, ω => update R (trial R x n ω) (proposal n ω).1 (proposal n ω).2 (toss n ω)

def robust (δ : ℝ) : Set Proposal := {p | δ ≤ p.1 ∧ δ ≤ p.2}

theorem robust_meas (δ : ℝ) : MeasurableSet (robust δ) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)

variable {R x δ : ℝ} {π : Measure Proposal} [IsProbabilityMeasure π]

theorem trial_meas (R x : ℝ) (n : ℕ) : Measurable (trial R x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact update_measurable ih (measurable_fst.comp (proposal_meas n))
      (measurable_snd.comp (proposal_meas n)) (toss_meas n)

theorem trial_prefix (R x : ℝ) (n : ℕ) (u v : Tape)
    (he : ∀ i < n, u i = v i) : trial R x n u = trial R x n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trial,trial,ih (fun i hi ↦ he i (by omega))]
    unfold proposal toss
    rw [he n (by omega)]

theorem trial_law (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ R)
    (hp : ∀ᵐ p ∂π, 0 < p.1 ∧ 0 < p.2)
    (hd : 0 < δ) (hq : 0 < π.real (robust δ)) :
    EventLaw (source π) (trial R x) (fun n ω ↦ (proposal n ω).1)
      (fun n ω ↦ (proposal n ω).2) R δ (π.real (robust δ)) := by
  let Y := trial R x
  have hm := trial_meas R x
  have hI (n : ℕ) := fresh_slot π n (hm n) (trial_prefix R x n)
  have hL (n : ℕ) : ∀ᵐ ω ∂source π, 0 < (proposal n ω).1 ∧ 0 < (proposal n ω).2 := by
    have H : ∀ᵐ p ∂(source π).map (proposal n), 0 < p.1 ∧ 0 < p.2 := by
      rwa [proposal_law]
    exact ae_of_ae_map (proposal_meas n).aemeasurable H
  have hY (n : ℕ) : ∀ᵐ ω ∂source π, 0 ≤ Y n ω ∧ Y n ω ≤ R := by
    induction n with
    | zero => exact ae_of_all _ fun _ ↦ ⟨hx,hx'⟩
    | succ n ih =>
      filter_upwards [ih,hL n] with ω hw hp'
      exact update_bounds hw.1 hw.2 hp'.1 hp'.2 (toss n ω)
  have hb (n : ℕ) := (hY n).and (hL n)
  refine ⟨hR,hd,hq,hm,?_,?_,?_,?_⟩
  · intro n
    exact (measurableSet_lt measurable_const (hm n)).inter
      ((measurableSet_lt (hm n) measurable_const).inter
        ((robust_meas δ).preimage (proposal_meas n)))
  · intro n
    exact (hb n).mono fun _ hw ↦ ⟨hw.1.1,hw.1.2,hw.2⟩
  · intro n
    have he := (hI n).1.measure_inter_preimage_eq_mul (Set.Ioo 0 R) (robust δ)
      measurableSet_Ioo (robust_meas _)
    rw [← Measure.map_apply (proposal_meas n) (robust_meas δ),proposal_law] at he
    have hh : {ω | 0 < Y n ω ∧ Y n ω < R ∧
        δ ≤ (proposal n ω).1 ∧ δ ≤ (proposal n ω).2} =
        (Y n ⁻¹' Set.Ioo 0 R) ∩ (proposal n ⁻¹' robust δ) := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioo,robust,and_assoc]
    change π.real (robust δ) * (source π).real (Y n ⁻¹' Set.Ioo 0 R) ≤
      (source π).real {ω | 0 < Y n ω ∧ Y n ω < R ∧
        δ ≤ (proposal n ω).1 ∧ δ ≤ (proposal n ω).2}
    rw [hh,measureReal_def,measureReal_def,measureReal_def,he,ENNReal.toReal_mul,mul_comm]
  · intro n f hf hc
    have hstep := sampled_step (hm n) (measurable_fst.comp (proposal_meas n))
      (measurable_snd.comp (proposal_meas n)) (toss_meas n) (toss_law π n)
      (hI n).2 ((hb n).mono fun _ hw ↦ ⟨hw.1.1,hw.1.2,hw.2⟩) hf hc
    refine ⟨?_,hstep⟩
    obtain ⟨C,hC⟩ := hc
    refine (integrable_const C).mono' (hf.comp (hm n)).aestronglyMeasurable ?_
    filter_upwards [hY n] with ω hw
    exact (Real.norm_of_nonneg (hC _ hw.1 hw.2).1).le.trans (hC _ hw.1 hw.2).2

theorem trial_projection (hR : 0 < R) (hx : 0 ≤ x) (hx' : x ≤ R)
    (hp : ∀ᵐ p ∂π, 0 < p.1 ∧ 0 < p.2)
    (hd : 0 < δ) (hq : 0 < π.real (robust δ)) :
    Tendsto (fun n ↦ (source π).real {ω | trial R x n ω = R}) atTop (𝓝 (x/R)) := by
  have he : (∫ ω, trial R x 0 ω ∂source π) = x := by
    rw [show trial R x 0 = (fun _ ↦ x) from rfl,integral_const,probReal_univ,one_smul]
  have h := (trial_law hR hx hx' hp hd hq).projection
  rwa [he] at h

#print axioms trial_law
#print axioms trial_projection
end
end KiwiLean.P5a.Crossing
