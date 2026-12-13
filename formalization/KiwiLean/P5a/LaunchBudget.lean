import KiwiLean.P5a.LaunchLeap

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {τ : ℝ} {F : Set Proposal}

/-- Cost density for a proposal pair, symmetric in its two sides. -/
def rate (R : ℝ) (p : Proposal) := cap R p.1 * cap R p.2

def risk (π : Measure Proposal) (R : ℝ) (F : Set Proposal) :=
  ∫ p, F.indicator (rate R) p ∂π

theorem rate_nonneg (hr : 1 ≤ R) (hp : live p) : 0 ≤ rate R p :=
  mul_nonneg (zero_le_one.trans (cap_one hr hp.1)) (zero_le_one.trans (cap_one hr hp.2))

theorem rate_int (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p) : Integrable (rate R) π := by
  refine (integrable_const ((2*R)*(2*R))).mono'
    (by unfold rate cap; fun_prop) (hp.mono fun p h => ?_)
  rw [Real.norm_of_nonneg (rate_nonneg hr h)]
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (zero_le_one.trans (cap_one hr h.2)) (by linarith)

omit [IsProbabilityMeasure π] in
theorem risk_nonneg (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p) (F : Set Proposal) :
    0 ≤ risk π R F := by
  apply integral_nonneg_of_ae
  filter_upwards [hp] with p h
  by_cases he : p ∈ F
  · rw [indicator_of_mem he]
    exact rate_nonneg hr h
  · simp [he]

theorem fixedFee_le (π : Measure Proposal) [IsProbabilityMeasure π]
    (hr : 1 ≤ R) (hp : live p) (hE : MeasurableSet E) (hF : p ∈ F) (N u i : ℕ) :
    fixedFee π E F R N u i p ≤
      fee π E R (cap R p.1) (cap R p.2) N u i false +
      fee π E R (cap R p.2) (cap R p.1) N u i true := by
  have hr' : 0 < R := by linarith
  have hi (d : Bool) := (hazard_int π hr'
    (one_pos.trans_le (cap_one hr (side_pos (!d) hp))) N i d).indicator
    (draws_meas hE R (cap R (side d p)) N u i d)
  refine (integral_mono_of_nonneg ?_ ((hi false).add (hi true)) ?_).trans_eq
    (integral_add' (hi false) (hi true))
  · exact ae_of_all _ fun _ => integral_nonneg fun _ => by unfold testLeap; split <;> simp
  · refine ae_of_all _ fun ω => ?_
    have he (d : Bool) : (draws E R (cap R (side d p)) N u i d).indicator
        (fun x => hazard R (cap R (side (!d) p)) d (path R N i x)) ω =
        E.indicator (fun x => due R u d (path R N i x) p) ω := by
      by_cases hw : ω ∈ E <;> simp [draws,indicator,hw,due]
    rw [Pi.add_apply,he,he]
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw,indicator_of_mem hw]
      have hflag : flag E R N i ω = (true,path R N i ω) := by simp [flag,hw]
      simp_rw [hflag]
      by_cases hb : base u (path R N i ω)
      · exact leap_price hr hp (path_width _ _ _ _) hb hF
      · simp only [testLeap,crash,hb,false_and,and_false,ite_false,integral_zero]
        exact add_nonneg (due_bounds hr hp u false _).1 (due_bounds hr hp u true _).1
    · simp [hw,flag,testLeap]

theorem fixedFee_sum (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hE : Early j E)
    (hc : ∀ ω ∈ E, remain (path R N j ω) ≤ u+1)
    (F : Set Proposal) (H : ℕ) (hl : live p) :
    (∑ q ∈ Finset.range H, fixedFee π E F R N u (j+q) p) ≤
      (8 * stripCost π τ * (source π).real E) * F.indicator (rate R) p := by
  by_cases h : p ∈ F
  · have hb (d : Bool) {y b : ℝ} (hy : 1 ≤ y) (hb : 1 ≤ b) :=
      bill_bound (by linarith : 0 < R) hp hτ hπ hE hc d H hy hb
    rw [indicator_of_mem h]
    refine (Finset.sum_le_sum (s := Finset.range H) (fun q _ =>
      fixedFee_le π hr hl hE.1 h N u (j+q))).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add (hb false (cap_one hr hl.2) (cap_one hr hl.1))
      (hb true (cap_one hr hl.1) (cap_one hr hl.2))).trans_eq ?_
    unfold rate
    ring
  · simp [fixedFee,testLeap,crash,h]

/-- Expected number of threatening exits, tested against an arbitrary
prefix at which at most u+1 crossings are outstanding. -/
theorem leaps_sum (hr : 1 ≤ R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hE : Early j E)
    (hc : ∀ ω ∈ E, remain (path R N j ω) ≤ u+1)
    (hF : MeasurableSet F) (H : ℕ) :
    (∑ q ∈ Finset.range H, (source π).real (leaps E F R N u (j+q))) ≤
      (8 * stripCost π τ * (source π).real E) * risk π R F := by
  have he (q : ℕ) := leap_integral π R N u (early_later hE (Nat.le_add_right j q)) hF
  have hi (q : ℕ) (_ : q ∈ Finset.range H) := (he q).1
  refine (Finset.sum_congr rfl (fun q _ => (he q).2)).le.trans ?_
  rw [← integral_finsetSum _ hi,risk,← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ hi)
    (((rate_int hr hp).indicator hF).const_mul _) (hp.mono fun _ hl =>
      fixedFee_sum hr hp hτ hπ hE hc F H hl)

end
end KiwiLean.P5a.Crossing.Dual.Launch