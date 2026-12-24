import Mathlib

/-! P6b §3. Transfer of a localized record inequality to the volume
ratio. No assumptions on rates of convergence or on intermediate graphs. -/
namespace KiwiLean.P6b.Deletion
open Filter
open scoped Topology
noncomputable section

/-- W/B is the deleted graph's score and V/A is the original score.
Both types of localization give this one-sided comparison. -/
def RecordComparison (V W A B : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 1 < t → ∀ᶠ i in atTop, W i/B i ≤ t*(V i/A i)

variable {V W A B t : ℕ → ℝ} {D : ℝ}

theorem record_of_factor (ht : Tendsto t atTop (𝓝 1))
    (hpos : ∀ᶠ i in atTop, 0 ≤ V i/A i)
    (hrec : ∀ᶠ i in atTop, W i/B i ≤ t i*(V i/A i)) :
    RecordComparison V W A B := by
  intro b hb
  filter_upwards [hpos,hrec,ht.eventually (gt_mem_nhds hb)] with i hi hri hti
  exact hri.trans (mul_le_mul_of_nonneg_right (le_of_lt hti) hi)

theorem record_of_score_upper
    (hpos : ∀ᶠ i in atTop, 0 < V i/A i)
    (hrec : ∀ b : ℝ, 1 < b → ∀ᶠ i in atTop, (W i/B i)/(V i/A i) ≤ b) :
    RecordComparison V W A B := by
  intro b hb
  filter_upwards [hpos,hrec b hb] with i hi hri
  exact (div_le_iff₀ hi).mp hri

/-- The order-theoretic version of the liminf conclusion; in particular
this statement does not need any a priori upper bound on V/W. -/
theorem volume_eventual_lower
    (hD : Tendsto (fun i ↦ A i/B i) atTop (𝓝 D))
    (hpos : ∀ᶠ i in atTop, 0 < A i ∧ 0 < B i ∧ 0 < W i)
    (hrec : RecordComparison V W A B) :
    ∀ a : ℝ, a < D → ∀ᶠ i in atTop, a < V i/W i := by
  intro a ha
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, 1 < b ∧ a*b < D := by
    by_cases h : 0 < a
    · refine ⟨(a+D)/(2*a),?_,?_⟩
      · rw [lt_div_iff₀ (by positivity)]
        linarith
      · have he : a*((a+D)/(2*a)) = (a+D)/2 := by field_simp
        rw [he]
        linarith
    · exact ⟨2,by norm_num,by linarith⟩
  filter_upwards [hpos,hrec b hb,hD.eventually (lt_mem_nhds hb')] with i hi hri hdi
  obtain ⟨hA,hB,hW⟩ := hi
  have hc : A i/B i ≤ b*(V i/W i) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hB hA] at hri
    rw [← mul_div_assoc,div_le_div_iff₀ hB hW,mul_comm (A i)]
    exact hri
  have hd : a*b < A i/B i := hdi
  by_contra! h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ b by linarith)
  linarith

/-- For graph volumes the projection/fiber bound supplies V ≤ W. This
also takes care of real-valued liminf's coboundedness hypothesis. -/
theorem volume_liminf
    (hD : Tendsto (fun i ↦ A i/B i) atTop (𝓝 D))
    (hpos : ∀ᶠ i in atTop, 0 < A i ∧ 0 < B i ∧ 0 < W i)
    (hrec : RecordComparison V W A B)
    (hproj : ∀ᶠ i in atTop, V i ≤ W i) :
    D ≤ liminf (fun i ↦ V i/W i) atTop := by
  have he := volume_eventual_lower hD hpos hrec
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ V i/W i) := by
    refine ⟨1,eventually_map.mpr ?_⟩
    filter_upwards [hpos,hproj] with i hi hu
    exact (div_le_one hi.2.2).mpr hu
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun i ↦ V i/W i) := by
    refine ⟨D-1,eventually_map.mpr ?_⟩
    filter_upwards [he (D-1) (by linarith)] with i hi
    exact hi.le
  exact (le_liminf_iff hhi.isCoboundedUnder_ge hlo).mpr he

#print axioms volume_eventual_lower
#print axioms volume_liminf
end
end KiwiLean.P6b.Deletion
