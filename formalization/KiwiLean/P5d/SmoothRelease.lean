import KiwiLean.P5d.SmoothJitter
import KiwiLean.P5d.SmoothPair

/-! Add or remove the auxiliary smoothing on the hidden sum.
All estimates are uniform in the prior distribution of that sum. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

variable {α : Type} [MeasurableSpace α] {B C e c M R w D : ℝ} {d : ℕ}
    {μ G : ProbabilityMeasure (VectorD d)} {S : Matrix (Fin d) (Fin d) ℝ}
    {I : Type} [Fintype I] {F : (I → VectorD d) → ℝ} {ε : I → ℝ}

theorem average_bound {f g : α → ℝ} (P : Measure α) [IsProbabilityMeasure P]
    (hf : Test B f) (hg : Test B g) (h : ∀ x, f x ≤ C * g x + e) :
    (∫ x, f x ∂P) ≤ C * (∫ x, g x ∂P) + e := by
  have hh : (∫ x, f x ∂P) ≤ ∫ x, C * g x + e ∂P :=
    integral_mono (hf.integrable _) (((hg.integrable _).const_mul C).add (integrable_const e)) h
  rw [integral_add ((hg.integrable _).const_mul C) (integrable_const e),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  exact hh

theorem average_good {f g : VectorD d → ℝ} (hf : Test B f) (hg : Test B g)
    (hG : Budget G c M) (hc : 0 ≤ C) (he : 0 ≤ e)
    (h : ∀ x, ‖x‖ ≤ R → f x ≤ C * g x + e) :
    (∫ x, f x ∂(G : Measure (VectorD d))) ≤
      C * (∫ x, g x ∂(G : Measure (VectorD d))) + e + B * exp (-(c*R)) * M := by
  let L := B * exp (-(c*R))
  have hb := (hf.nonneg 0).trans (hf.le 0)
  have hl : 0 ≤ L := by unfold L; positivity
  have hs : ∀ x, f x ≤ C * g x + e + L * weight c x := by
    intro x
    have hu := mul_le_mul_of_nonneg_left (hG.exp_le x) hl
    by_cases hz : ‖x‖ ≤ R
    · exact (h x hz).trans (le_add_of_nonneg_right ((mul_nonneg hl (exp_pos _).le).trans hu))
    · have ht : B ≤ L * exp (c*‖x‖) := by
        unfold L
        rw [mul_assoc,← exp_add]
        exact le_mul_of_one_le_right hb (one_le_exp_iff.mpr
          (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hz) hG.pos.le]))
      exact ((hf.le _).trans (ht.trans hu)).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg hc (hg.nonneg _)) he))
  have hi : Integrable (fun x ↦ C * g x + e) (G : Measure (VectorD d)) :=
    ((hg.integrable _).const_mul _).add (integrable_const _)
  have hh : (∫ x, f x ∂(G : Measure (VectorD d))) ≤
      ∫ x, C * g x + e + L * weight c x ∂(G : Measure (VectorD d)) :=
    integral_mono (hf.integrable _) (hi.add (hG.mass.const_mul L)) hs
  rw [integral_add hi (hG.mass.const_mul L),
    integral_add ((hg.integrable _).const_mul C) (integrable_const e),
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_const_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG.cost hl))

def observe (G : ProbabilityMeasure (VectorD d)) (w : ℝ) (ε : I → ℝ)
    (F : (I → VectorD d) → ℝ) (y : VectorD d) :=
  ∫ z : I → VectorD d, F (fun i ↦ ε i • y + w^2 • z i)
    ∂Measure.pi (fun _ : I ↦ (G : Measure (VectorD d)))

theorem test_observe (h : Test B F) (G : ProbabilityMeasure (VectorD d))
    (w : ℝ) (ε : I → ℝ) : Test B (observe G w ε F) := by
  have ht := h.comp (g := fun a : VectorD d × (I → VectorD d) ↦
    fun i ↦ ε i • a.1 + w^2 • a.2 i) (by fun_prop)
  exact ht.average (Measure.pi (fun _ : I ↦ (G : Measure (VectorD d))))

theorem observe_shift (h : Test B F) (hS : S.PosDef) (hG : Budget (stepLaw S) c M)
    (hw : 1 ≤ w) (hR : 0 ≤ R) (hd : D = R/w) (hs : 2*size S⁻¹*R*D ≤ 1)
    (J : Finset I) (hj : ∀ i ∉ J, ε i = 0) (hh : ∀ i, |ε i| ≤ 1)
    (hc : (J.card:ℝ)*(4*size S⁻¹*R*D) ≤ 1/2)
    (y x : VectorD d) (hx : ‖x‖ ≤ R) :
    let g := observe (stepLaw S) w ε F
    let p := 2*J.card*(4*size S⁻¹*R*D)
    let e := 2*J.card*(B * exp (-(c*R)) * M)
    g (y+w • x) ≤ (1+p)*g y + e ∧ g y ≤ (1+p)*g (y+w • x) + e := by
  have hw₀ := zero_lt_one.trans_le hw
  have hu : 0 ≤ D := by rw [hd]; positivity
  have hd' : D ≤ R := by rw [hd]; exact div_le_self hR hw
  let v (i : I) := (ε i / w) • x
  have hj' (i : I) (hi : i ∉ J) : v i = 0 := by simp [v,hj i hi]
  have hv (i : I) : ‖v i‖ ≤ D := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hw₀,hd,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (hh i)).trans hx) hw₀.le
  let U (z : I → VectorD d) := F (fun i ↦ ε i • y + w^2 • z i)
  have ht : Test B U := h.comp (by fun_prop)
  have he (z : I → VectorD d) :
      U (z+v) = F (fun i ↦ ε i • (y+w • x) + w^2 • z i) := by
    apply congrArg F
    funext i
    dsimp only [Pi.add_apply,v]
    rw [smul_add,smul_add,smul_smul,smul_smul,
      show w^2 * (ε i / w) = ε i * w by field_simp]
    abel
  have hl := sparse_jitter ht hS hG hu hd' hs v J hj' hv hc
  dsimp only at hl
  simp_rw [he] at hl
  exact hl

theorem observe_closeness (h : Test B F) (hS : S.PosDef) (hG : Budget (stepLaw S) c M)
    (hw : 1 ≤ w) (hR : 0 ≤ R) (hd : D = R/w) (hs : 2*size S⁻¹*R*D ≤ 1)
    (J : Finset I) (hj : ∀ i ∉ J, ε i = 0) (hh : ∀ i, |ε i| ≤ 1)
    (hc : (J.card:ℝ)*(4*size S⁻¹*R*D) ≤ 1/2) (y : VectorD d) :
    let g := observe (stepLaw S) w ε F
    let p := 2*J.card*(4*size S⁻¹*R*D)
    let e := (2*J.card+1)*(B * exp (-(c*R)) * M)
    blur (stepLaw S) w g y ≤ (1+p)*g y + e ∧
    g y ≤ (1+p)*blur (stepLaw S) w g y + e := by
  let g := observe (stepLaw S) w ε F
  have hg := test_observe h (stepLaw S) w ε
  have ht : Test B (fun x ↦ g (y+w • x)) := hg.comp (by fun_prop)
  have hu : Test B (fun _ : VectorD d ↦ g y) :=
    ⟨measurable_const,fun _ ↦ hg.nonneg _,fun _ ↦ hg.le _⟩
  have hw₀ := zero_lt_one.trans_le hw
  have hD : 0 ≤ D := by rw [hd]; positivity
  have hA := zero_le_one.trans (size_one S⁻¹)
  have hB := (h.nonneg 0).trans (h.le 0)
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hp : 0 ≤ 1+2*J.card*(4*size S⁻¹*R*D) := by positivity
  have he : 0 ≤ 2*J.card*(B * exp (-(c*R)) * M) := by positivity
  have hz := observe_shift h hS hG hw hR hd hs J hj hh hc y
  have hl := average_good ht hu hG hp he (R := R) (fun x hx ↦ (hz x hx).1)
  have hr := average_good hu ht hG hp he (R := R) (fun x hx ↦ (hz x hx).2)
  rw [integral_const,probReal_univ,one_smul] at hl hr
  dsimp only
  rw [add_mul (2*J.card:ℝ) 1,one_mul,← add_assoc,← add_assoc]
  exact ⟨hl,hr⟩

#print axioms observe_shift
#print axioms observe_closeness
end
end KiwiLean.P5d.Smooth