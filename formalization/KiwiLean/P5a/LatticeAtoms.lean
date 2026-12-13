import KiwiLean.P5a.LatticeReach

/-! A lattice law is carried by its atoms. The forward words therefore
come from atoms of strictly positive mass, even for infinite support. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup Set MeasureTheory Local
noncomputable section

def atoms (μ : Measure ℝ) (d : ℝ) : Set ℝ :=
  {x | x ∈ zmultiples d ∧ 0 < μ.real {x}}

theorem axis_meas (d : ℝ) : MeasurableSet (zmultiples d : Set ℝ) := by
  have he : (zmultiples d : Set ℝ) = Set.range (fun n : ℤ ↦ n • d) :=
    Set.ext fun _ ↦ mem_zmultiples_iff
  rw [he]
  exact (Set.countable_range _).measurableSet

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℝ}

theorem atom_ae (hl : ∀ᵐ x ∂μ, x ∈ zmultiples d) : ∀ᵐ x ∂μ, x ∈ atoms μ d := by
  have h (n : ℤ) : ∀ᵐ x ∂μ, n • d = x → 0 < μ.real {x} := by
    by_cases h₀ : μ {n • d} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀] with x hx
      exact fun he ↦ (hx (Set.mem_singleton_iff.mpr he.symm)).elim
    · filter_upwards with x
      intro he
      rw [← he]
      exact ENNReal.toReal_pos h₀ (measure_ne_top μ _)
  filter_upwards [hl,ae_all_iff.mpr h] with x hx h'
  obtain ⟨n,he⟩ := mem_zmultiples_iff.mp hx
  exact ⟨hx,h' n he⟩

theorem atom_span (hm : Moments μ) (hz : ∀ᵐ x ∂μ, x ≠ 0)
    (hd : 0 < d) (hl : ∀ᵐ x ∂μ, x ∈ zmultiples d) :
    ∃ h : ℝ, 0 < h ∧ Reach (atoms μ d) h ∧ Reach (atoms μ d) (-h) ∧
      ∀ᵐ x ∂μ, x ∈ zmultiples h := by
  have ha := atom_ae hl
  have hp : ∃ a ∈ atoms μ d, 0 < a := by
    by_contra! h
    have H : ∀ᵐ x ∂μ, 0 ≤ -x := ha.mono fun _ hx ↦ neg_nonneg.mpr (h _ hx)
    have he : (∫ x, -x ∂μ) = 0 := by rw [integral_neg,hm.mean,neg_zero]
    have he' : ∀ᵐ x ∂μ, -x = 0 := (integral_eq_zero_iff_of_nonneg_ae H hm.first.neg).mp he
    obtain ⟨x,hx,hx'⟩ := (hz.and he').exists
    exact hx (neg_eq_zero.mp hx')
  have hn : ∃ a ∈ atoms μ d, a < 0 := by
    by_contra! h
    have H : ∀ᵐ x ∂μ, 0 ≤ x := ha.mono fun _ hx ↦ h _ hx
    have he : ∀ᵐ x ∂μ, x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae H hm.first).mp hm.mean
    obtain ⟨x,hx,hx'⟩ := (hz.and he).exists
    exact hx hx'
  obtain ⟨h,hh,hh',hh'',hk⟩ := common_span hd (fun _ hx ↦ hx.1) hp hn
  exact ⟨h,hh,hh',hh'',ha.mono hk⟩

theorem walk_axis {h : ℝ} {w : ℕ → ℝ} (hw : ∀ i, w i ∈ zmultiples h) (i : ℕ) :
    walk w i ∈ zmultiples h := by
  unfold walk
  exact (zmultiples h).sum_mem fun j _ ↦ hw j

/-- Two observed values in the same half-open cell must agree. -/
theorem one_value {h x y s : ℝ} (hh : 0 < h) (hx : x ∈ zmultiples h)
    (hy : y ∈ zmultiples h) (ha : x-s ∈ Ico 0 h) (hb : y-s ∈ Ico 0 h) :
    x = y := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have := axis_gap hh (sub_pos.mpr hxy) ((zmultiples h).sub_mem hy hx)
    linarith [ha.1,hb.2]
  · exact hxy
  · have := axis_gap hh (sub_pos.mpr hxy) ((zmultiples h).sub_mem hx hy)
    linarith [hb.1,ha.2]

#print axioms atom_span
#print axioms one_value
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
