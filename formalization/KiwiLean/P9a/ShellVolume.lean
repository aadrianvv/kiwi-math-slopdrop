import KiwiLean.P9a.ShellInner
import KiwiLean.P9a.TranslationCount

/-! A shell of thickness of order s has volume bounded by a polynomial
factor times (s/R) times the volume of the normalized body. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory Module Metric
open scoped ENNReal Pointwise Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {P K : Set E} {s R r : ℝ} {o q : E}

theorem outer_volume (hD : 0 < finrank ℝ E) (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : closedBall q r ⊆ K) (hp : P ⊆ K) (h : R+s ≤ 1/(finrank ℝ E:ℝ)*r) :
    μ.real (outer P R s) ≤ Real.exp 1 * μ.real K := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hD
  have he : outer P R s ⊆ rescale q (1+1/(finrank ℝ E:ℝ)) K := by
    intro x hx
    obtain ⟨v, hv, c, hb, rfl⟩ := Set.mem_add.mp hx
    rw [mem_closedBall, dist_zero_right] at hb
    exact enlarge_mem hc hi (by positivity) (hp hv) (hb.trans h)
  refine (measureReal_mono he (rescale_compact hk _ _).measure_ne_top).trans ?_
  rw [rescale_volume μ q (by positivity)]
  exact mul_le_mul_of_nonneg_right (dilation_bound hD (by norm_num)) measureReal_nonneg

theorem shell_volume (hD : 0 < finrank ℝ E) (hk : IsCompact P) (hc : Convex ℝ P)
    (ho : o ∈ P) (hR : 0 < R) (hs : 0 < s) :
    ∃ B : Set E, MeasurableSet B ∧ μ B ≠ ⊤ ∧ (∀ v n, Supports P v n → capBall v n R s ⊆ B) ∧
      μ.real B ≤ ((finrank ℝ E:ℝ) * (3*s/R)) * μ.real (outer P R s) := by
  have hh := outer_compact hk R s
  have hd : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast hD
  by_cases ht : 3*s/R ≤ 1
  · have h₁ := inner_sub hc ho (sub_nonneg.mpr ht) (sub_le_self _ (by positivity))
      (show 0 ≤ R+s by positivity)
    have h₂ := (rescale_compact hh o (1-3*s/R)).measurableSet
    refine ⟨_, MeasurableSet.diff hh.measurableSet h₂, measure_ne_top_of_subset sdiff_subset hh.measure_ne_top,
      fun _ _ hv ↦ visible_shell hc ho hv hR hs ht, ?_⟩
    rw [measureReal_sdiff h₁ h₂ hh.measure_ne_top, rescale_volume μ o (sub_nonneg.mpr ht),
      ← one_sub_mul]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have hg := one_add_mul_le_pow (show (-2:ℝ) ≤ -(3*s/R) by linarith) (finrank ℝ E)
    rw [← sub_eq_add_neg] at hg
    linarith only [hg]
  refine ⟨_, hh.measurableSet, hh.measure_ne_top, fun _ _ hv ↦ visible_outer hv hR s, ?_⟩
  exact le_mul_of_one_le_left measureReal_nonneg (one_le_mul_of_one_le_of_one_le hd
    (le_of_not_ge ht))

theorem shell_incidence {I : Type} {U : Finset I} {x n : I → E}
    (hD : 0 < finrank ℝ E) (hk : IsCompact P) (hc : Convex ℝ P)
    (ho : o ∈ P) (hR : 0 < R) (hs : 0 < s) (hU : ∀ i ∈ U, Supports P (x i) (n i))
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ y, ((U.filter fun i ↦ y ∈ capBall (x i) (n i) R s).card : ℝ) ≤ M) :
    (U.card : ℝ) * (s ^ finrank ℝ E * μ.real (closedBall 0 1)) ≤
      M * (((finrank ℝ E:ℝ) * (3*s/R)) * μ.real (outer P R s)) := by
  obtain ⟨B, hB, hf, hb, hv⟩ := shell_volume μ hD hk hc ho hR hs
  have hi := real_incidence_bound (F := fun i ↦ capBall (x i) (n i) R s) hM hB
    (fun _ _ ↦ measurableSet_closedBall) (fun i hi ↦ hb _ _ (hU i hi)) hf (fun y _ ↦ hm y)
  refine le_trans ?_ (hi.trans (mul_le_mul_of_nonneg_left hv hM))
  simp only [capBall, Measure.addHaar_real_closedBall' μ _ hs.le, Finset.sum_const,
    nsmul_eq_mul, le_refl]

#print axioms outer_volume
#print axioms shell_incidence
end
end KiwiLean.P9a.Geometry
