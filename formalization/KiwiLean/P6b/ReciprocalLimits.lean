import KiwiLean.P6b.ReciprocalFloor

/-! No phase loss at the reciprocal boundary. Rounding costs at most
t times the logarithmic gap of the unrounded masses in the exponent.
Both converge to the same positive number, so this cost vanishes. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ}

private theorem lower_product {A B C D S L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS : 0 < S) (hL : 0 < L) (h : C * D ≤ B) :
    A/B * (C/S) * (S*D/L) ≤ A/L := by
  calc
    _ = (A/B * (C*D)) / L := by
      rw [← mul_div_assoc,mul_assoc,← mul_assoc (C/S),div_mul_cancel₀ _ hS.ne']
    _ ≤ (A/B * B) / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (div_pos hA hB).le) hL.le
    _ = _ := by rw [div_mul_cancel₀ _ hB.ne']

theorem rounded_lower (h : Scalar.Profile H) (ht : 1 ≤ t) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 1) ∧ ∀ᶠ n in atTop, r n ≤ roundedRatio t n := by
  let u := upperMass t
  let v := lowerMass t
  have hp := pivot_pos t
  obtain ⟨hu,hv⟩ := shifted_masses t
  have hm : ∀ᶠ n in atTop, (t:ℝ)*u n + v n = 1 :=
    (shifted_interior ht).mono (fun _ q ↦ (mass_equations ht q.1 q.2).2.2.2.1)
  obtain ⟨hx,hy⟩ := floor_fractions hu hv hp hp hm
  let C := fun n ↦ floorCoeff t (u n) (v n) (fracBig n (u n)) (fracSmall t n (u n))
  have hC : Tendsto C atTop (𝓝 (scale t)) := by
    rw [← floorCoeff_pivot]
    have hlog := (hu.log hp.ne').sub (hv.log hp.ne')
    exact (((hx.sqrt.pow t).mul hy.sqrt).const_mul ((2*Real.pi)^((t:ℝ)/2))).mul
      ((hlog.const_mul (-(t : ℝ))).rexp)
  have hw := weight_mass_relative t u v hu hv hp hp hm
  have hbound := (hw.mul (hC.div_const (scale t))).mul (shifted_ratio h ht)
  rw [div_self (scale_pos t).ne',one_mul,one_mul] at hbound
  refine ⟨_,hbound,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),shifted_interior ht,
      hx.eventually_const_lt hp,hy.eventually_const_lt hp,hw.eventually_const_lt zero_lt_one]
    with n hn hq hx' hy' hw'
  have hA : 0 < (weight t n (u n):ℝ)/n.factorial := by unfold weight; positivity
  have hB := (div_pos_iff_of_pos_left hA).mp hw'
  obtain ⟨hb,hba,_,hs,_⟩ := mass_equations ht hq.1 hq.2
  rw [shifted_bulk h ht hq.1 hq.2]
  exact lower_product hA hB (scale_pos t) (leading_pos t hn)
    (floor_mass_lower hn hb hba hs hx' hy')

/-- All three limits are unconditional in the entropy profile. Here
k=t+1, the density is 1/k and the comparison cap is p+(1-p)/n. -/
theorem reciprocal_limits (ht : 1 ≤ t) :
    Tendsto (roundedRatio t) atTop (𝓝 1) ∧
    Tendsto (plusRatio t) atTop (𝓝 1) ∧ Tendsto (minusRatio t) atTop (𝓝 1) := by
  obtain ⟨H,h⟩ := Scalar.exists_profile
  obtain ⟨r,hr,hlo⟩ := rounded_lower h ht
  have hcmp := rounded_sides ht
  have hp : Tendsto (plusRatio t) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hr.eventually_const_lt ha,hlo,hcmp] with n hn h₁ h₂
      exact hn.trans_le (h₁.trans h₂.1)
    · intro b hb
      have he : 0 < (b-1)/2 := by linarith
      filter_upwards [sharp_sides h ht he] with n hn
      linarith only [hn.1,hb]
  have hw := tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hp hlo (hcmp.mono (fun _ hj ↦ hj.1))
  have hi := hw.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine ⟨hw,hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have he : 0 < (1-a)/2 := by linarith
    filter_upwards [sharp_sides h ht he] with n hn
    linarith only [hn.2,ha]
  · intro b hb
    filter_upwards [hi.eventually_lt_const hb,hcmp] with n hn h₁
    exact h₁.2.trans_lt hn

#print axioms rounded_lower
#print axioms reciprocal_limits
end
end KiwiLean.P6b.Reciprocal
