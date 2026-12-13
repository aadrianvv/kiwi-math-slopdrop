import KiwiLean.P5a.LaunchSigns

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- A pending observation may be arbitrarily wide. Only the nearer
residual endpoint needs to be within the release radius. -/
def ready (d : ℝ) (s : State) := live s.1 → min s.1.1 s.1.2 ≤ d

def near (d : ℝ) : Set Proposal := {p | min p.1 p.2 ≤ d}

theorem near_meas (d : ℝ) : MeasurableSet (near d) :=
  measurableSet_le (measurable_fst.min measurable_snd) measurable_const

theorem near_mass (π : Measure Proposal) [IsProbabilityMeasure π] :
    ∃ M : ℝ, 0 < M ∧ 0 < π.real (near M) := by
  by_contra! h
  have he (n : ℕ) : ∀ᵐ p ∂π, p ∉ near (n+1) := by
    apply measure_eq_zero_iff_ae_notMem.mp
    have hu := le_antisymm (h (n+1) (by positivity)) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top π _)
  obtain ⟨p,hp⟩ := (ae_all_iff.mpr he).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (min p.1 p.2)
  exact hp n (show min p.1 p.2 ≤ n+1 from by linarith)

omit [IsProbabilityMeasure π] in
theorem release_quote {d : ℝ} (hd : d < R) (hp : live p) (h : min p.1 p.2 ≤ d) :
    1/2 ≤ quote (land π R 0 ((Icc (-d) d).indicator 1)) p p := by
  have h₁ := hp.1
  have h₂ := hp.2
  let F := land π R 0 ((Icc (-d) d).indicator 1)
  have hn (x : ℝ) : 0 ≤ F x := by
    unfold F
    rw [land]
    split
    · exact ((test_bin measurableSet_Icc).2 _).1
    · exact le_rfl
  change 1/2 ≤ (p.2 * F (-p.1) + p.1 * F p.2) / (p.1+p.2)
  apply (le_div_iff₀ (add_pos h₁ h₂)).mpr
  rcases le_total p.1 p.2 with he | he
  · rw [min_eq_left he] at h
    have he' : F (-p.1) = 1 := by
      have hz : |p.1| < R := by rw [abs_of_pos h₁]; exact h.trans_lt hd
      have hx : -p.1 ∈ Icc (-d) d := ⟨by linarith,by linarith⟩
      simp [F,land,hz,hx]
    rw [he']
    linarith [mul_nonneg h₁.le (hn p.2)]
  · rw [min_eq_right he] at h
    have he' : F p.2 = 1 := by
      have hz : |p.2| < R := by rw [abs_of_pos h₂]; exact h.trans_lt hd
      have hx : p.2 ∈ Icc (-d) d := ⟨by linarith,by linarith⟩
      simp [F,land,hz,hx]
    rw [he']
    linarith [mul_nonneg h₂.le (hn (-p.1))]

def tossScore (R d : ℝ) (k : ℕ) (s : State) (p : Proposal) :=
  ∫ t, price R k ((Icc (-d) d).indicator 1) (evolve R s p t) ∂unitLaw

def releaseScore (π : Measure Proposal) (R d : ℝ) (k : ℕ) (s : State) :=
  ∫ p, tossScore R d k s p ∂π

theorem toss_bounds (R d : ℝ) (k : ℕ) (s : State) (p : Proposal) :
    0 ≤ tossScore R d k s p ∧ tossScore R d k s p ≤ 1 := by
  unfold tossScore
  constructor
  · refine integral_nonneg fun t => ?_
    unfold price
    split
    · exact ((test_bin measurableSet_Icc).2 _).1
    · exact le_rfl
  · exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const
      (μ := unitLaw) (C := 1) (ae_of_all _ fun _ =>
      price_bound R k (test_bin measurableSet_Icc) _)).trans_eq (by simp))

theorem toss_measurable (R d : ℝ) (k : ℕ) :
    Measurable (fun x : State × Proposal => tossScore R d k x.1 x.2) := by
  have h : Measurable (fun x : (State × Proposal) × ℝ =>
      price R k ((Icc (-d) d).indicator 1) (evolve R x.1.1 x.1.2 x.2)) :=
    (price_meas R k (test_bin measurableSet_Icc).1).comp
      (measurable_evolve measurable_fst.fst measurable_fst.snd measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem toss_lower (π : Measure Proposal) {M d : ℝ} (hM : M ≤ d) (hd : d < R) (hr : 0 < R)
    (hs : boundary s (k+1)) (h : ready d s) (hp : live p) (hn : p ∈ near M) :
    1/2 ≤ tossScore R d k s p := by
  have ha : active s := Or.inr (by rw [hs.2]; omega)
  have he : left s = k := by simp [left,hs.1,hs.2]
  have hb : sk R s = edges R 0 := by simp [sk,hs.1,edges]
  have hw : min (obs s p).1 (obs s p).2 ≤ d := by
    unfold obs
    split
    · exact h (by assumption)
    · exact (show min p.1 p.2 ≤ M from hn).trans hM
  have hsmall : min (clipped (obs s p) (edges R 0)).1
      (clipped (obs s p) (edges R 0)).2 ≤ d := by
    exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans hw
  have hv := obs_live s hp
  have hv' : live (edges R 0) := by simp [edges,live,hr]
  have hclip : live (clipped (obs s p) (edges R 0)) :=
    ⟨lt_min hv.1 hv'.1,lt_min hv.2 hv'.2⟩
  let F := land π R 0 ((Icc (-d) d).indicator 1)
  have hf : Measurable F :=
    Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      (test_bin measurableSet_Icc).1 measurable_const
  have hpoint (t : ℝ) : price R k ((Icc (-d) d).indicator 1) (evolve R s p t) =
      F (roll (obs s p) (edges R 0) t) := by
    rw [evolve,ite_eq_left ha,he,hb,after_price π,zero_add]
  unfold tossScore
  simp_rw [hpoint]
  rw [one_quote hv hv' hf]
  exact release_quote hd hclip hsmall

theorem score_bound {M d : ℝ} (hM : M ≤ d) (hd : d < R) (hr : 0 < R)
    (hp : ∀ᵐ p ∂π, live p) (hs : boundary s (k+1)) (h : ready d s) :
    π.real (near M) / 2 ≤ releaseScore π R d k s ∧ releaseScore π R d k s ≤ 1 := by
  have hm : Measurable (tossScore R d k s) :=
    (toss_measurable R d k).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (tossScore R d k s) π := by
    refine (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact (Real.norm_of_nonneg (toss_bounds R d k s p).1).le.trans (toss_bounds R d k s p).2
  unfold releaseScore
  constructor
  · have H := integral_mono_ae ((integrable_const (1/2:ℝ)).indicator (near_meas M)) hi
      (hp.mono fun p h' => by
        by_cases hn : p ∈ near M
        · rw [indicator_of_mem hn]
          exact toss_lower (π := π) hM hd hr hs h h' hn
        · rw [indicator_of_notMem hn]
          exact (toss_bounds _ _ _ _ _).1)
    rw [integral_indicator_const _ (near_meas M),smul_eq_mul] at H
    exact le_trans (le_of_eq (by ring)) H
  · exact (integral_mono hi (integrable_const 1)
      (fun p => (toss_bounds R d k s p).2)).trans_eq (by simp)

end
end KiwiLean.P5a.Crossing.Dual.Launch