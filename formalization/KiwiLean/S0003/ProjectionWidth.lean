import KiwiLean.S0003.ChartDensity
import KiwiLean.S0003.SampleJoint

/-! Uniform one-site decay for compact chart families.
A spanning tuple in the support forces a strictly positive
mean absolute projection in every nonzero direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

lemma breadth_singleton (x : Coord d) (f : Form d) :
    breadth {x} f = |f x| := by
  simp only [breadth,small,large,cluster,Finset.sup'_insert (Finset.singleton_nonempty x),
    Finset.inf'_insert (Finset.singleton_nonempty x),
    Finset.sup'_singleton,Finset.inf'_singleton,map_zero]
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonneg h,sub_zero]
  rw [max_eq_left h,min_eq_right h,abs_of_nonpos h,zero_sub]

lemma rows_injective {f : Fin d → Form d} (h : jac f ≠ 0) : Function.Injective (rows f) := by
  have E : IsUnit (LinearMap.det (rows f)) := isUnit_iff_ne_zero.mpr
    (fun p => h (by rw [jac,p,abs_zero]))
  exact LinearMap.ker_eq_bot.mp ((rows f).isUnit_iff_ker_eq_bot.mp
    ((rows f).isUnit_iff_isUnit_det.mpr E))

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def projected (A : Chart d) (x : Coord d) := ∫ θ, |F θ (A x)| ∂ν

omit [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [IsProbabilityMeasure ν] in
lemma projected_width (A : Chart d) (x : Coord d) :
    width ν (chartForms F A) {x} = projected ν F A x := by
  unfold width projected
  simp_rw [breadth_singleton]
  rfl

omit [TopologicalSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    [CompactSpace Θ] [IsProbabilityMeasure ν] in
lemma projected_smul (A : Chart d) (x : Coord d) (r : ℝ) :
    projected ν F A (r • x) = |r| * projected ν F A x := by
  unfold projected
  simp_rw [map_smul,smul_eq_mul,abs_mul,integral_const_mul]

variable (C : Continuous F)
include C

omit [SecondCountableTopology Θ] in
lemma projected_cont :
    Continuous (fun p : Chart d × Coord d => projected ν F p.1 p.2) := by
  let f := fun (p : Chart d × Coord d) θ => |F θ (p.1 p.2)|
  have H : Continuous f.uncurry := ((C.comp continuous_snd).clm_apply
    ((continuous_fst.comp continuous_fst).clm_apply (continuous_snd.comp continuous_fst))).abs
  simpa only [Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous (μ := ν) H isCompact_univ)

variable [Measure.IsOpenPosMeasure ν]
    (b : ∃ t : Fin d → Θ, jac (fun i => F (t i)) ≠ 0)
include b

omit [SecondCountableTopology Θ] in
lemma projected_pos {A : Chart d} (a : 0 < jacobian A) {x : Coord d} (h : x ≠ 0) :
    0 < projected ν F A x := by
  obtain ⟨t,g⟩ := b
  have P : ∃ θ, F θ (A x) ≠ 0 := by
    by_contra! p
    have I := rows_injective (f := fun i => (F (t i)).comp A) (by
      rw [jac_comp]
      exact mul_ne_zero g a.ne')
    apply h
    apply I
    rw [map_zero]
    exact funext fun i => p (t i)
  obtain ⟨θ,k⟩ := P
  have H : Continuous (fun t => |F t (A x)|) := (C.clm_apply continuous_const).abs
  exact H.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _) (abs_pos.mpr k).ne'

omit [SecondCountableTopology Θ] in
theorem projected_lower {K : Set (Chart d)} (k : IsCompact K)
    (a : ∀ A ∈ K, 0 < jacobian A) :
    ∃ r : ℝ, 0 < r ∧ ∀ A ∈ K, ∀ x, r * ‖x‖ ≤ projected ν F A x := by
  let S := K ×ˢ Metric.sphere (0:Coord d) 1
  have H : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, r ≤ projected ν F p.1 p.2 := by
    rcases S.eq_empty_or_nonempty with e|e
    · exact ⟨1,one_pos,by simp [e]⟩
    obtain ⟨p,hp,u⟩ := (k.prod (isCompact_sphere _ _)).exists_isMinOn e
      (projected_cont ν F C).continuousOn
    have B : p.2 ≠ 0 := fun h => by simpa [h] using hp.2
    exact ⟨_,projected_pos ν F C b (a _ hp.1) B,fun _ h => u h⟩
  obtain ⟨r,p,q⟩ := H
  refine ⟨r,p,fun A h x => ?_⟩
  by_cases e : x = 0
  · simp [projected,e]
  have L : (A,‖x‖⁻¹ • x) ∈ S := by
    refine ⟨h,?_⟩
    simp [norm_smul,norm_ne_zero_iff.mpr e]
  have R : r ≤ projected ν F A (‖x‖⁻¹ • x) := q _ L
  rw [projected_smul,abs_inv,abs_norm,inv_mul_eq_div] at R
  exact (le_div_iff₀ (norm_pos_iff.mpr e)).mp R

end Arrangement
end KiwiLean.S0003
