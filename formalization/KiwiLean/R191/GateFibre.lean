import KiwiLean.R191.GateTest

/-!
# R191: variance test estimates by integration in the tip coordinate

Since both tip masses are normalized to u, a unit separation of the two
values gives response at least u. Against a second test on D, one can
subtract its value at a fixed point outside D: this changes no integral.
The resulting integrand vanishes outside C ∩ D and has magnitude at most 2.
-/

set_option autoImplicit false
open MeasureTheory Finset

noncomputable section

namespace KiwiLean.R191.GatePack

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C D : Set E} {d m : ℕ} {u : ℝ}
  (P : GatePack μ C d u)

/-- Integrating one tip label, with the other m points fixed. -/
def fibre (j : Fin (m+1)) (Y : (Fin (m+1) → E) → ℝ) (y : Fin m → E) :=
  ∫ x, Y (j.insertNth (α := fun _ => E) x y) *
    P.term j (j.insertNth (α := fun _ => E) x y) ∂μ

theorem fibre_occupied (j : Fin (m+1)) (Y : (Fin (m+1) → E) → ℝ)
    {y : Fin m → E} (h : P.occupied y) :
    P.fibre j Y y = ∫ x, Y (j.insertNth (α := fun _ => E) x y) * P.charge x ∂μ := by
  simp [fibre,term,h]

theorem fibre_empty (j : Fin (m+1)) (Y : (Fin (m+1) → E) → ℝ)
    {y : Fin m → E} (h : ¬P.occupied y) : P.fibre j Y y = 0 := by
  simp [fibre,term,h]

variable [IsProbabilityMeasure μ]

theorem term_memLp (hu : 0 < u) (j : Fin (m+1)) : MemLp (P.term j) 2 (iid μ (m+1)) :=
  MemLp.of_bound (P.term_measurable j).aestronglyMeasurable 1
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using P.term_abs hu j y)

theorem fibre_integral (hu : 0 < u) (j : Fin (m+1)) {Y : (Fin (m+1) → E) → ℝ}
    (hY : MemLp Y 2 (iid μ (m+1))) :
    Integrable (P.fibre j Y) (iid μ m) ∧
    (∫ z, Y z * P.term j z ∂iid μ (m+1)) = ∫ y, P.fibre j Y y ∂iid μ m := by
  have hp := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (m+1) => E) (fun _ => μ) j).symm _
  have hi := hp.integrable_comp_of_integrable (hY.integrable_mul (P.term_memLp hu j))
  have he := hp.integral_comp' (Y * P.term j)
  exact ⟨hi.integral_prod_right,he.symm.trans (integral_prod_symm _ hi)⟩

theorem test_integral (hu : 0 < u) {Y : (Fin (m+1) → E) → ℝ}
    (hY : MemLp Y 2 (iid μ (m+1))) :
    (∫ z, Y z * P.test m z ∂iid μ (m+1)) = ∑ j : Fin (m+1), ∫ y, P.fibre j Y y ∂iid μ m := by
  simp only [test,mul_sum]
  rw [integral_finsetSum _ (f := fun j z => Y z * P.term j z)
    (fun j _ => hY.integrable_mul (P.term_memLp hu j))]
  exact sum_congr rfl fun j _ => (P.fibre_integral hu j hY).2

theorem charge_gap (hu : 0 < u) {H : E → ℝ} (hi : Integrable H μ)
    (hgap : ∀ᵐ x ∂μ, x ∈ P.plus → ∀ w ∈ P.minus, H w + 1 ≤ H x) :
    u ≤ ∫ x, H x * P.charge x ∂μ := by
  have hp := hu.trans_le P.plus_mass
  have hm := hu.trans_le P.minus_mass
  let b := (∫ w in P.minus, H w ∂μ) / μ.real P.minus
  have hpoint : ∀ᵐ x ∂μ.restrict P.plus, b + 1 ≤ H x := by
    rw [ae_restrict_iff' P.measurable_plus]
    filter_upwards [hgap] with x hx hx'
    have h := setIntegral_mono_on hi.integrableOn
      (integrable_const (H x - 1)) P.measurable_minus
      (fun w hw => le_sub_iff_add_le.mpr (hx hx' w hw))
    rw [setIntegral_const,smul_eq_mul] at h
    exact le_sub_iff_add_le.mp ((div_le_iff₀' hm).mpr h)
  have he := integral_mono_ae (integrable_const (b+1)) hi.integrableOn hpoint
  rw [setIntegral_const,smul_eq_mul] at he
  have hf (x : E) : H x * P.charge x =
      P.plus.indicator (fun y => H y * (u / μ.real P.plus)) x -
      P.minus.indicator (fun y => H y * (u / μ.real P.minus)) x := by
    rw [charge,mul_sub,Set.indicator_mul_right P.plus H (fun _ => u / μ.real P.plus),
      Set.indicator_mul_right P.minus H (fun _ => u / μ.real P.minus)]
  simp only [hf]
  rw [integral_sub ((hi.mul_const _).indicator P.measurable_plus)
    ((hi.mul_const _).indicator P.measurable_minus),
    integral_indicator P.measurable_plus,integral_indicator P.measurable_minus,
    integral_mul_const,integral_mul_const]
  refine le_sub_iff_add_le.mpr (le_trans ?_
    (mul_le_mul_of_nonneg_right he (div_nonneg hu.le hp.le)))
  unfold b
  exact le_of_eq (by field_simp; ring)

theorem charge_cross (hu : 0 < u) {H : E → ℝ} (hh : MemLp H 2 μ) (hb : ∀ x, |H x| ≤ 1)
    (hD : MeasurableSet D) {a : E}
    (he : ∀ x, x ∉ D → H x = H a) :
    (∫ x, H x * P.charge x ∂μ) ≤ 2 * μ.real (C ∩ D) := by
  have hχ := P.charge_memLp hu
  have hi : Integrable (fun x => (H x - H a) * P.charge x) μ :=
    (hh.sub (memLp_const (H a))).integrable_mul hχ
  have h₀ : (∫ x, (H x - H a) * P.charge x ∂μ) = ∫ x, H x * P.charge x ∂μ := by
    simp only [sub_mul]
    rw [integral_sub (f := fun x => H x * P.charge x) (hh.integrable_mul hχ) ((hχ.integrable one_le_two).const_mul _),
      integral_const_mul,P.charge_mean hu,mul_zero,sub_zero]
  have hcap := P.measurable_cap.inter hD
  rw [← h₀,mul_comm (2:ℝ),← smul_eq_mul,← integral_indicator_const _ hcap]
  refine integral_mono hi ((integrable_const _).indicator hcap) (fun x => ?_)
  by_cases hx : x ∈ C ∩ D
  · rw [Set.indicator_of_mem hx]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (P.charge_abs hu x)).trans
      ((abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by norm_num)))
  rw [Set.indicator_of_notMem hx]
  by_cases hx' : x ∈ C
  · rw [he x (fun h => hx ⟨hx',h⟩),sub_self,zero_mul]
  · rw [P.charge_zero hx',mul_zero]

end KiwiLean.R191.GatePack
