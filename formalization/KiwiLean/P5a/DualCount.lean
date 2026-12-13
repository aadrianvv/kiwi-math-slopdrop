import KiwiLean.P5a.DualMeasurable
import Mathlib.Probability.Independence.Integration

/-! The two clocks finish in linear expected event count. Only
strict positivity a.s. of the proposal distances is needed, with
no moment or nonlattice assumption. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {π : Measure Proposal} [IsProbabilityMeasure π] {R : ℝ}

theorem charge_integrable (hp : ∀ᵐ p ∂π, live p) (M : ℝ) :
    Integrable (charge M) π := by
  refine (integrable_const (M^2)).mono'
    (measurable_charge measurable_id).aestronglyMeasurable ?_
  filter_upwards [hp] with p h
  have hh := charge_bounds M (show feasible p from ⟨h.1.le,h.2.le⟩)
  exact (Real.norm_of_nonneg hh.1).le.trans hh.2

theorem positive_charge (hp : ∀ᵐ p ∂π, live p) :
    ∃ M : ℝ, 0 < ∫ p, charge M p ∂π := by
  by_contra! h
  have he (n : ℕ) : ∀ᵐ p ∂π, charge n p = 0 := by
    have hh : 0 ≤ᵐ[π] charge n := hp.mono fun p hw ↦
      (charge_bounds n (show feasible p from ⟨hw.1.le,hw.2.le⟩)).1
    exact (integral_eq_zero_iff_of_nonneg_ae hh (charge_integrable hp n)).mp
      (le_antisymm (h n) (integral_nonneg_of_ae hh))
  obtain ⟨p,hp',he'⟩ := (hp.and (ae_all_iff.mpr he)).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (p.1+p.2)
  have he₀ := he' n
  rw [charge,ite_eq_left (show p.1 + p.2 ≤ 2*(n:ℝ) by linarith [hp'.1])] at he₀
  exact (mul_pos hp'.1 hp'.2).ne' he₀

def pending (R : ℝ) (N i : ℕ) : Set Tape := {ω | active (path R N i ω)}

theorem gain_integral (π : Measure Proposal) [IsProbabilityMeasure π] (R M : ℝ) (N i : ℕ) :
    (∫ ω, (pending R N i).indicator (fun ω ↦ charge M (proposal i ω)) ω ∂source π) =
      (∫ p, charge M p ∂π) * (source π).real (pending R N i) := by
  let F := (pending R N i).indicator (fun _ ↦ (1:ℝ))
  have hs := path_meas R N i
  have ha : MeasurableSet (pending R N i) := measurable_active hs
  have hf : Measurable F := measurable_const.indicator ha
  have hc : Measurable (charge M) := measurable_charge measurable_id
  have hi : IndepFun F (fun ω ↦ charge M (proposal i ω)) (source π) :=
    (fresh_slot π i hs (path_prefix R N i)).1.comp
      ((measurable_const (a := (1:ℝ))).indicator (measurable_active
        (measurable_id : Measurable (id : State → State)))) hc
  have he : (pending R N i).indicator (fun ω ↦ charge M (proposal i ω)) =
      fun ω ↦ F ω * charge M (proposal i ω) := by
    funext ω
    by_cases hw : ω ∈ pending R N i <;> simp [F,hw]
  rw [he,hi.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    (hc.comp (proposal_meas i)).aestronglyMeasurable,
    show (∫ ω, F ω ∂source π) = (source π).real (pending R N i) from integral_indicator_one ha,
    ← integral_map (proposal_meas i).aemeasurable hc.aestronglyMeasurable,proposal_law,mul_comm]

theorem path_gain (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (M : ℝ) (N i : ℕ) :
    (∫ ω, potential R M (path R N i ω) ∂source π) +
      (∫ p, charge M p ∂π) * (source π).real (pending R N i) ≤
    ∫ ω, potential R M (path R N (i+1) ω) ∂source π := by
  let g (z : (State × Proposal) × ℝ) := potential R M (evolve R z.1.1 z.1.2 z.2)
  have hg : Measurable g := (measurable_potential R M).comp
    (measurable_evolve (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd)
  have hs := path_meas R N i
  obtain ⟨hint,he⟩ := fresh_integral (hs.prodMk (proposal_meas i)) (toss_meas i)
    (toss_law π i) (fresh_slot π i hs (path_prefix R N i)).2 hg (path_integrable hp hr N (i+1) M)
  have hh : Integrable (fun ω ↦ charge M (proposal i ω)) (source π) := by
    refine Integrable.comp_aemeasurable (g := charge M) ?_ (proposal_meas i).aemeasurable
    rw [proposal_law]
    exact charge_integrable hp M
  have hm : MeasurableSet (pending R N i) := measurable_active hs
  rw [← gain_integral π,← integral_add (path_integrable hp hr N i M)
    (hh.indicator hm)]
  refine le_trans ?_ he.ge
  refine integral_mono_ae ((path_integrable hp hr N i M).add
    (hh.indicator hm)) hint ?_
  filter_upwards [path_bounded hp hr N i,live_slot hp i] with ω hw hω
  classical
  simpa only [Pi.add_apply,Set.indicator,pending,Set.mem_ofPred_eq,g] using!
    evolve_gain hw.1 hr hω M

theorem duration (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (M : ℝ) (N n : ℕ) :
    (∫ p, charge M p ∂π) * (∑ i ∈ range n, (source π).real (pending R N i)) ≤
      M^2 + N*(R^2+M^2) := by
  have h (k : ℕ) :
      (∫ p, charge M p ∂π) * (∑ i ∈ range k, (source π).real (pending R N i)) ≤
      (∫ ω, potential R M (path R N k ω) ∂source π) + N*(R^2+M^2) := by
    induction k with
    | zero =>
      simp [path,potential,initial,charge,area]
    | succ k ih =>
      rw [sum_range_succ,mul_add]
      linarith only [ih,path_gain hp hr M N k]
  have hu := integral_mono_ae (path_integrable hp hr N n M)
    (integrable_const (M^2)) ((path_bounded hp hr N n).mono fun _ hs ↦ potential_upper hs.1 R M)
  rw [integral_const,probReal_univ,one_smul] at hu
  exact (h n).trans (add_le_add_left hu _)

theorem duration_linear (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, (∑ i ∈ range n, (source π).real (pending R N i)) ≤
      C * ((N:ℝ) + 1) := by
  obtain ⟨M,hm⟩ := positive_charge hp
  refine ⟨(R^2+M^2) / (∫ p, charge M p ∂π), by positivity, fun N n ↦ ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  linarith only [duration hp hr M N n,sq_nonneg R]

theorem terminates (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) :
    ∀ᵐ ω ∂source π, ∃ n, ¬ active (path R N n ω) := by
  obtain ⟨C,_,hC⟩ := duration_linear hp hr
  have ht := summable_of_sum_range_le (fun i ↦
    (measureReal_nonneg : 0 ≤ (source π).real (pending R N i))) (hC N)
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto ht.tendsto_atTop_zero
  refine Eventually.of_forall (fun n ↦ measureReal_mono ?_ (measure_ne_top (source π) _))
  exact fun _ hω ↦ Classical.byContradiction fun hn ↦ hω ⟨n,hn⟩

#print axioms duration_linear
#print axioms terminates
end
end KiwiLean.P5a.Crossing.Dual
