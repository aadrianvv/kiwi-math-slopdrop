import KiwiLean.P5d.SmoothDensity

/-! A local relative comparison on all central observations costs
only a single exponentially small additive error on arbitrary tests. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

variable {d : ℕ} {S A : Matrix (Fin d) (Fin d) ℝ}
  {μ ν G : ProbabilityMeasure (VectorD d)} {c M t s R B : ℝ} {f : VectorD d → ℝ}

def cut (R : ℝ) (f : VectorD d → ℝ) (z : VectorD d) :=
  if ‖z‖ ≤ R then f z else 0

theorem Test.truncate (h : Test B f) (R : ℝ) : Test B (Smooth.cut R f) := by
  have hb : 0 ≤ B := (h.nonneg 0).trans (h.le 0)
  refine ⟨Measurable.ite (measurableSet_le measurable_id.norm measurable_const) h.meas
    measurable_const,fun z ↦ ?_,fun z ↦ ?_⟩
  · unfold Smooth.cut; split; exact h.nonneg _; exact le_rfl
  · unfold Smooth.cut; split; exact h.le _; exact hb

theorem Test.shift (h : Test B f) (s : ℝ) (G : ProbabilityMeasure (VectorD d)) :
    Test B (fun x ↦ ∫ z, f (z+s • x) ∂(G : Measure (VectorD d))) :=
  (h.comp (g := fun w : VectorD d × VectorD d ↦ w.2+s • w.1) (by fun_prop)).average _

theorem Test.cut_le (h : Test B f) (s R : ℝ) :
    shiftMean μ G s (cut R f) ≤ shiftMean μ G s f := by
  refine integral_mono (((h.truncate R).shift s G).integrable _) ((h.shift s G).integrable _)
    (fun x ↦ ?_)
  refine integral_mono (((h.truncate R).comp (g := fun z ↦ z+s • x) (by fun_prop)).integrable _)
    ((h.comp (g := fun z ↦ z+s • x) (by fun_prop)).integrable _) (fun z ↦ ?_)
  unfold cut
  split
  · exact le_rfl
  · exact h.nonneg _

theorem Test.tail (h : Test B f) (hμ : Budget μ c M) (hG : Budget G c M)
    (hs : |s| ≤ 1) (R : ℝ) :
    shiftMean μ G s f ≤ shiftMean μ G s (cut R f) + B * exp (-(c*R)) * M^2 := by
  let D := B * exp (-(c*R))
  have hb := (h.nonneg 0).trans (h.le 0)
  have hd : 0 ≤ D := by unfold D; positivity
  have hm : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hpt (x z : VectorD d) :
      f (z+s • x) - cut R f (z+s • x) ≤ D * weight c x * weight c z := by
    have hu : 0 ≤ D * weight c x := mul_nonneg hd ((exp_pos _).le.trans (hμ.exp_le x))
    unfold cut
    split
    · rw [sub_self]
      exact mul_nonneg hu ((exp_pos _).le.trans (hG.exp_le z))
    · rename_i hz
      rw [sub_zero]
      have hR : R ≤ ‖x‖+‖z‖ := by
        have hn := norm_add_le z (s • x)
        rw [norm_smul,Real.norm_eq_abs] at hn
        linarith only [lt_of_not_ge hz,hn,mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
      refine (h.le _).trans (le_trans (b := D * exp (c*‖x‖) * exp (c*‖z‖)) ?_ ?_)
      · unfold D
        rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
        exact le_mul_of_one_le_right hb (one_le_exp_iff.mpr
          (by linarith only [mul_le_mul_of_nonneg_left hR hμ.pos.le]))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hμ.exp_le x) hd) (hG.exp_le z)
          (exp_pos _).le hu
  have hx (x : VectorD d) :
      (∫ z, f (z+s • x) ∂(G : Measure (VectorD d))) -
      (∫ z, cut R f (z+s • x) ∂(G : Measure (VectorD d))) ≤ D*M * weight c x := by
    have h₁ := (h.comp (g := fun z ↦ z+s • x) (by fun_prop)).integrable (G : Measure (VectorD d))
    have h₂ := ((h.truncate R).comp (g := fun z ↦ z+s • x) (by fun_prop)).integrable
      (G : Measure (VectorD d))
    rw [← integral_sub h₁ h₂]
    refine le_trans (integral_mono (h₁.sub h₂) (hG.mass.const_mul _) (hpt x)) ?_
    rw [integral_const_mul,mul_right_comm D M]
    exact mul_le_mul_of_nonneg_left hG.cost
      (mul_nonneg hd ((exp_pos _).le.trans (hμ.exp_le x)))
  have h₁ := (h.shift s G).integrable (μ : Measure (VectorD d))
  have h₂ := ((h.truncate R).shift s G).integrable (μ : Measure (VectorD d))
  unfold shiftMean
  rw [← sub_le_iff_le_add',← integral_sub h₁ h₂]
  refine le_trans (integral_mono (h₁.sub h₂) (hμ.mass.const_mul _) hx) ?_
  rw [integral_const_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hμ.cost (mul_nonneg hd hm)

theorem shift_price (h : Test B f) (hs : S.PosDef) (h₁ : Budget μ c M)
    (h₂ : Budget (stepLaw S) c M) (hu : |s| ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ z, ‖z‖ ≤ R → kernel μ (drift S⁻¹ s z) (tax S⁻¹ s) ≤
      C * kernel ν (drift S⁻¹ s z) (tax S⁻¹ s)) :
    shiftMean μ (stepLaw S) s f ≤ C * shiftMean ν (stepLaw S) s f +
      B * exp (-(c*R)) * M^2 := by
  refine (h.tail h₁ h₂ hu R).trans (add_le_add ?_ le_rfl)
  refine le_trans (b := C * shiftMean ν (stepLaw S) s (cut R f)) ?_
    (mul_le_mul_of_nonneg_left (h.cut_le _ _) hc)
  obtain ⟨hi,hx⟩ := tilt_average hs μ s (h.truncate R)
  obtain ⟨hj,hy⟩ := tilt_average hs ν s (h.truncate R)
  rw [hx,hy,← integral_const_mul]
  refine integral_mono hi (hj.const_mul C) fun z ↦ ?_
  rw [← mul_assoc]
  unfold cut
  split
  · rename_i hz
    exact mul_le_mul_of_nonneg_right (he z hz) (h.nonneg z)
  · simp

def size (A : Matrix (Fin d) (Fin d) ℝ) := 1 + ∑ j, ∑ i, |A i j|

theorem size_one (A : Matrix (Fin d) (Fin d) ℝ) : 1 ≤ size A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem bilinear_le (A : Matrix (Fin d) (Fin d) ℝ) (z x : VectorD d) :
    |z ⬝ᵥ A *ᵥ x| ≤ size A * ‖z‖ * ‖x‖ := by
  rw [dot_mulVec_eq_sum_sum]
  refine le_trans (b := (∑ j, ∑ i, |A i j|)*‖z‖*‖x‖) ?_
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
        (norm_nonneg _))
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_))
  rw [abs_mul,abs_mul,mul_comm |z i|]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _))
    (norm_le_pi_norm x j) (abs_nonneg _) (by positivity)

theorem shift_letter (h : Test B f) (hS : S.PosDef) (h₁ : Budget μ c M)
    (h₂ : Budget ν c M) (hG : Budget (stepLaw S) c M) (hm : Moments μ S)
    (hn : Moments ν S) (hu : |s| ≤ 1) (hR : 1 ≤ R) (ht : size S⁻¹ * R * |s| ≤ t)
    (hc : t ≤ c) (hs : t^2*M ≤ 1/2) :
    shiftMean μ (stepLaw S) s f ≤ (1+128*t^3*M) * shiftMean ν (stepLaw S) s f +
      B * exp (-(c*R)) * M^2 := by
  have hA := size_one S⁻¹
  have hP := zero_le_one.trans hA
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hR' := zero_le_one.trans hR
  have ht₀ := le_trans (by positivity : 0 ≤ size S⁻¹ * R * |s|) ht
  refine shift_price h hS h₁ hG hu (by positivity) fun z hz ↦
    central_ratio hm hn h₁ h₂ hS.inv.posSemidef ht₀ hc hs ?_ ?_
  · intro x
    rw [drift,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (bilinear_le S⁻¹ z x) (abs_nonneg _)) ?_
    rw [← mul_assoc,mul_comm |s|]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz hP) (abs_nonneg _)).trans ht) (norm_nonneg _)
  · intro x
    have hh := (le_abs_self _).trans (bilinear_le S⁻¹ x x)
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s^2/2)) ?_
    have hh' : size S⁻¹ * |s| ≤ t := (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hP hR) (abs_nonneg _)).trans ht
    have hx : |s| ≤ t := (le_mul_of_one_le_left (abs_nonneg _) hA).trans hh'
    have hz : size S⁻¹ * s^2 ≤ t^2 := by
      simpa only [mul_assoc,← sq,sq_abs] using mul_le_mul hh' hx (abs_nonneg _) ht₀
    rw [mul_pow t]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖x‖),
      mul_nonneg (sq_nonneg t) (sq_nonneg ‖x‖)]

#print axioms shift_price
#print axioms shift_letter
end
end KiwiLean.P5d.Smooth