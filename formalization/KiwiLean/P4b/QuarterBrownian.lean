import KiwiLean.P4b.FBMQuarterLaw
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! The Brownian path read backwards from a fixed point a, followed after
time a by the original path, has the usual finite-dimensional law. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval NNReal
noncomputable section

variable (F : FBM (1/2)) {a T : ℝ}

lemma bm_cov {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cov[F.B s,F.B t;F.μ] = s := by
  simp only [covariance,F.centered,sub_zero]
  exact F.brownian_second hs hst

def reversed (a : ℝ) (s : ℝ≥0) : F.Ω → ℝ :=
  if (s:ℝ) ≤ a then fun ω ↦ F.B a ω - F.B (a-s) ω else F.B s

private lemma reversed_gaussian (a : ℝ) : IsGaussianProcess (F.reversed a) F.μ := by
  classical
  apply F.gaussian.of_isGaussianProcess
  intro t
  unfold reversed
  split
  · exact ⟨{a,a-t},
      { toFun x := x ⟨a,by simp⟩ - x ⟨a-t,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring }, by simp⟩
  exact ⟨{(t:ℝ)},
    { toFun x := x ⟨t,by simp⟩
      map_add' := by simp
      map_smul' := by simp },by simp⟩

private lemma reversed_cov (ha : 0 ≤ a) (s t : ℝ≥0) (hst : s ≤ t) :
    cov[F.reversed a s,F.reversed a t;F.μ] = s := by
  have hh (u : ℝ) := (F.gaussian.hasGaussianLaw_eval u).memLp_two
  have hst' : (s:ℝ) ≤ t := hst
  by_cases ht : (t:ℝ) ≤ a
  · rw [reversed,reversed,ite_eq_left ht,ite_eq_left (hst'.trans ht)]
    have hs : 0 ≤ a-s := by linarith
    have hu : 0 ≤ a-t := by linarith
    rw [covariance_fun_sub_left (hh _) (hh _) F.gaussian.hasGaussianLaw_fun_sub.memLp_two,
      covariance_fun_sub_right (hh _) (hh _) (hh _),
      covariance_fun_sub_right (hh _) (hh _) (hh _),
      F.bm_cov ha le_rfl,covariance_comm (X := F.B a),
      F.bm_cov hu (by linarith [NNReal.coe_nonneg t]), F.bm_cov hs (by linarith [NNReal.coe_nonneg s]),
      covariance_comm (X := F.B (a-s)),F.bm_cov hu (by linarith)]
    ring
  rw [reversed,reversed,ite_eq_right ht]
  by_cases hs : (s:ℝ) ≤ a
  · rw [ite_eq_left hs,covariance_fun_sub_left (hh _) (hh _) (hh _),
      F.bm_cov ha (by linarith),F.bm_cov (sub_nonneg.mpr hs) (by linarith [NNReal.coe_nonneg s])]
    ring
  rw [ite_eq_right hs]
  exact F.bm_cov s.2 hst'

theorem reversed_law (ha : 0 ≤ a) : IsPreBrownianReal (F.reversed a) F.μ := by
  refine (F.reversed_gaussian a).isPreBrownianReal_of_covariance ?_ (F.reversed_cov ha)
  intro t
  unfold reversed
  split
  · rw [integral_sub (F.gaussian.hasGaussianLaw_eval _).integrable
      (F.gaussian.hasGaussianLaw_eval _).integrable,F.centered,F.centered,sub_zero]
  exact F.centered _

theorem bm_map {X : ℝ≥0 → F.Ω → ℝ} (hx : IsPreBrownianReal X F.μ)
    (hm : ∀ t, Measurable (X t)) :
    F.μ.map (fun ω t ↦ X t ω) = F.μ.map (fun ω (t : ℝ≥0) ↦ F.B t ω) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq (X := X) (Y := fun t ↦ F.B t)
    (Measurable.of_eval hm).aemeasurable
    (Measurable.of_eval (fun t : ℝ≥0 ↦ F.measurable t)).aemeasurable).mpr ?_
  intro S
  exact (hx.hasLaw S).map_eq.trans (F.brownian.toIsPreBrownianReal.hasLaw S).map_eq.symm

#print axioms reversed_law
#print axioms bm_map
end
end KiwiLean.P4b.FBM
