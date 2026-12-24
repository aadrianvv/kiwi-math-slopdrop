import KiwiLean.R404.CompactTestLimits
import KiwiLean.R404.DensityUniqueness
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.DenselyOrdered

/-! Compact volume profiles converge uniformly if their interior tent
integrals converge. The limiting tent integrals identify the profile
without requiring a known continuous density beforehand. -/

open Filter Set Function MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

abbrev WindowTent (a b : ℝ) :=
  {z : ℝ × ℝ // 0 < z.2 ∧ Metric.closedBall z.1 z.2 ⊆ Ioo a b}

noncomputable def windowTentIntegral {a b : ℝ} (hab : a ≤ b) (z : WindowTent a b)
    (F : Icc a b →ᵇ ℝ) : ℝ :=
  ∫ x in Icc a b, tent z.1.1 z.1.2 x * F (projIcc a b hab x)

theorem windowTentIntegral_continuous {a b : ℝ} (hab : a ≤ b) (z : WindowTent a b) :
    Continuous (windowTentIntegral hab z) := by
  let C := (z.1.2 : ℝ) * volume.real (Icc a b)
  have C0 : 0 ≤ C := mul_nonneg z.2.1.le ENNReal.toReal_nonneg
  apply (LipschitzWith.of_dist_le_mul (K := ⟨C,C0⟩) ?_).continuous
  intro F G
  let P (F : Icc a b →ᵇ ℝ) (x : ℝ) := tent z.1.1 z.1.2 x * F (projIcc a b hab x)
  have Pc (F : Icc a b →ᵇ ℝ) : Continuous (P F) :=
    (tent_lipschitz _ _).continuous.mul (F.continuous.comp continuous_projIcc)
  have Pi (F : Icc a b →ᵇ ℝ) : IntegrableOn (P F) (Icc a b) :=
    (Pc F).continuousOn.integrableOn_compact isCompact_Icc
  rw [Real.dist_eq]
  change |(∫ x in Icc a b, P F x) - ∫ x in Icc a b, P G x| ≤ C * dist F G
  rw [← integral_sub (Pi F) (Pi G), ← Real.norm_eq_abs]
  calc
    _ ≤ (z.1.2 * dist F G) * volume.real (Icc a b) := by
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      intro x _
      rw [show P F x - P G x = tent z.1.1 z.1.2 x *
        (F (projIcc a b hab x)-G (projIcc a b hab x)) by simp only [P]; ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left ..), ← Real.dist_eq]
      exact mul_le_mul
        (max_le z.2.1.le (sub_le_self _ dist_nonneg))
        (BoundedContinuousFunction.dist_coe_le_dist (projIcc a b hab x)) dist_nonneg z.2.1.le
    _ = _ := by dsimp [C]; ring

theorem windowTentIntegral_separates {a b : ℝ} (hab : a < b)
    {F G : Icc a b →ᵇ ℝ} (ht : ∀ z, windowTentIntegral hab.le z F = windowTentIntegral hab.le z G) :
    F = G := by
  let f (x : ℝ) := F (projIcc a b hab.le x)
  let g (x : ℝ) := G (projIcc a b hab.le x)
  have cf : Continuous f := F.continuous.comp continuous_projIcc
  have cg : Continuous g := G.continuous.comp continuous_projIcc
  have same : EqOn f g (Ioo a b) := by
    apply continuous_eqOn_of_tent_tests isOpen_Ioo cf cg
    intro c r hr hin
    have reduce (h : ℝ → ℝ) : (∫ x in Icc a b, tent c r x * h x) =
        ∫ x, tent c r x * h x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have far : ¬ dist x c ≤ r := fun close => hx (Ioo_subset_Icc_self (hin (Metric.mem_closedBall.mpr close)))
      simp [tent, max_eq_left (sub_nonpos.mpr (le_of_not_ge far))]
    rw [← reduce f, ← reduce g]
    exact ht ⟨(c,r),hr,hin⟩
  ext x
  have hc : closure (Ioo a b) ⊆ {y | f y = g y} :=
    closure_minimal same (isClosed_eq cf cg)
  have hx : (x : ℝ) ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.2
  have he : f x = g x := hc hx
  simpa only [f,g,projIcc_of_mem _ x.2] using he

theorem window_tendsto_of_tent_limits {a b : ℝ} (hab : a < b)
    (u : ℕ → Icc a b →ᵇ ℝ) (hc : IsCompact (closure (range u)))
    (target : WindowTent a b → ℝ)
    (lim : ∀ z, Tendsto (windowTentIntegral hab.le z ∘ u) atTop (𝓝 (target z))) :
    ∃ F : Icc a b →ᵇ ℝ, TendstoUniformly (fun n (x : Icc a b) => u n x) F atTop ∧
      ∀ z, windowTentIntegral hab.le z F = target z := by
  obtain ⟨F, -, hF, vals⟩ := compact_tendsto_of_test_limits _ hc u
    (fun n => subset_closure (mem_range_self n)) (windowTentIntegral hab.le)
    (windowTentIntegral_continuous hab.le) target lim
    (by intro x y _ _ h; exact windowTentIntegral_separates hab h)
  exact ⟨F, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF, vals⟩

#print axioms window_tendsto_of_tent_limits

end KiwiLean.R404
