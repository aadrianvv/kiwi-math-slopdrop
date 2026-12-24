import KiwiLean.P5d.SmoothTail
import KiwiLean.P5d.SmoothSparse

/-! Removing an auxiliary Gaussian smoothing on a single hidden
child sum costs only a polynomial factor in its number of observers,
not in the total dimension of the output space. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
  {G : ProbabilityMeasure (VectorD d)} {c M R D B a b : ℝ} {f : VectorD d → ℝ}

theorem Test.gaussian_jitter (h : Test B f) (hS : S.PosDef) (hG : Budget (stepLaw S) c M)
    (hu : 0 ≤ D) (hd : D ≤ R) (hs : 2*size S⁻¹*R*D ≤ 1) (v : VectorD d) (hv : ‖v‖ ≤ D) :
    (∫ z, f (z+v) ∂(stepLaw S : Measure (VectorD d))) ≤
      (1+4*size S⁻¹*R*D)*(∫ z, f z ∂(stepLaw S : Measure (VectorD d))) +
        B * exp (-(c*R)) * M := by
  let G := (stepLaw S : Measure (VectorD d))
  let p := 4*size S⁻¹*R*D
  have hB := (h.nonneg 0).trans (h.le 0)
  have hP := zero_le_one.trans (size_one S⁻¹)
  have hR := hu.trans hd
  have hp : 0 ≤ p := by unfold p; positivity
  have hr : exp (2*size S⁻¹*R*D) ≤ 1+p := by
    have hh := abs_exp_sub_one_le (x := 2*size S⁻¹*R*D)
      (by rw [abs_of_nonneg (by positivity)]; exact hs)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*size S⁻¹*R*D)] at hh
    unfold p
    linarith only [(abs_le.mp hh).2]
  let g := cut (2*R) f
  have hg := h.truncate (2*R)
  have ht (z : VectorD d) :
      f (z+v) - g (z+v) ≤ B * exp (-(c*R)) * weight c z := by
    unfold g cut
    split
    · rw [sub_self]
      exact mul_nonneg (by positivity) ((exp_pos _).le.trans (hG.exp_le _))
    · rename_i hz
      have hh : R ≤ ‖z‖ := by linarith only [norm_add_le z v,hv,hd,lt_of_not_ge hz]
      rw [sub_zero]
      refine (h.le _).trans (le_trans (b := B * exp (-(c*R)) * exp (c*‖z‖)) ?_ ?_)
      · rw [mul_assoc,← exp_add]
        exact le_mul_of_one_le_right hB (one_le_exp_iff.mpr
          (by linarith only [mul_le_mul_of_nonneg_left hh hG.pos.le]))
      · exact mul_le_mul_of_nonneg_left (hG.exp_le _) (by positivity)
  have ha : (∫ z, f (z+v) ∂G) - (∫ z, g (z+v) ∂G) ≤ B * exp (-(c*R)) * M := by
    have hi := (h.comp (g := fun z ↦ z+v) (by fun_prop)).integrable G
    have hj := (hg.comp (g := fun z ↦ z+v) (by fun_prop)).integrable G
    rw [← integral_sub hi hj]
    refine le_trans (integral_mono (hi.sub hj) (hG.mass.const_mul _) ht) ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hG.cost (by positivity)
  have hq : (∫ z, g (z+v) ∂G) ≤ (1+p)*(∫ z, f z ∂G) := by
    have he := gaussian_translate hS v 1 g
    simp only [one_smul] at he
    rw [show (∫ z, g (z+v) ∂G) = _ from he,← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦
      mul_nonneg (exp_pos _).le (hg.nonneg z)) ((h.integrable G).const_mul _) ?_
    refine Eventually.of_forall fun z ↦ ?_
    change exp (drift S⁻¹ 1 z v-tax S⁻¹ 1 v) * g z ≤ _
    unfold g cut
    split
    · rename_i hz
      refine mul_le_mul_of_nonneg_right ((exp_le_exp.mpr ?_).trans hr) (h.nonneg z)
      refine le_trans (sub_le_self _ (tax_nonneg hS.inv.posSemidef _ _)) ?_
      rw [drift,one_mul]
      exact ((le_abs_self _).trans (bilinear_le _ z v)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hz hP) hv (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (h.nonneg _)
  exact (sub_le_iff_le_add'.mp ha).trans (add_le_add hq le_rfl)

variable {I : Type} [Fintype I] {F : (I → VectorD d) → ℝ}

theorem sparse_jitter (h : Test B F) (hS : S.PosDef) (hG : Budget (stepLaw S) c M)
    (hu : 0 ≤ D) (hd : D ≤ R) (hs : 2*size S⁻¹*R*D ≤ 1)
    (v : I → VectorD d) (J : Finset I) (hj : ∀ i ∉ J, v i = 0)
    (hv : ∀ i, ‖v i‖ ≤ D) (hc : (J.card:ℝ)*(4*size S⁻¹*R*D) ≤ 1/2) :
    let P := productLaw (I := I) (stepLaw S)
    let p := 2*J.card*(4*size S⁻¹*R*D)
    let e := 2*J.card*(B * exp (-(c*R)) * M)
    (∫ z, F (z+v) ∂P) ≤ (1+p)*(∫ z, F z ∂P)+e ∧
    (∫ z, F z ∂P) ≤ (1+p)*(∫ z, F (z+v) ∂P)+e := by
  classical
  have hB := (h.nonneg 0).trans (h.le 0)
  have hR := hu.trans hd
  have hP := zero_le_one.trans (size_one S⁻¹)
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hstep := sparse_shift (I := I) (B := B) (stepLaw S)
    (by positivity : 0 ≤ 4*size S⁻¹*R*D) (by positivity : 0 ≤ B * exp (-(c*R)) * M) hu
    (fun u hv g hg h₀ h₁ ↦ (Test.mk hg h₀ h₁).gaussian_jitter hS hG hu hd hs u hv)
  refine ⟨hstep v J hj hv hc F h.meas h.nonneg h.le,?_⟩
  have hh := h.comp (g := fun z ↦ z+v) (by fun_prop)
  have hj' (i : I) (hi : i ∉ J) : (-v) i = 0 := by simp [hj i hi]
  have hv' (i : I) : ‖(-v) i‖ ≤ D := by simpa only [Pi.neg_apply,norm_neg] using hv i
  simpa only [neg_add_cancel_right] using
    hstep (-v) J hj' hv' hc _ hh.meas hh.nonneg hh.le

#print axioms Test.gaussian_jitter
#print axioms sparse_jitter
end
end KiwiLean.P5d.Smooth