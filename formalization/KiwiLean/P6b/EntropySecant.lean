import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The deletion multiplier for a profile with one smaller mass.
The entropy derivative is the secant of log between the two masses. -/
namespace KiwiLean.P6b
open Real Finset
noncomputable section

def slope (a b : ℝ) : ℝ := (Real.log a - Real.log b) / (a-b)

def deletionMultiplier (a b z : ℝ) : ℝ :=
  Real.exp (Real.log a + slope a b * (z-a))

theorem slope_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) : 0 < slope a b :=
  div_pos (sub_pos.mpr (Real.strictMonoOn_log hb (hb.trans hab) hab)) (sub_pos.mpr hab)

theorem deletionMultiplier_strictMono {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    StrictMono (deletionMultiplier a b) := by
  intro x y h
  exact Real.exp_lt_exp.mpr
    (by linarith only [mul_lt_mul_of_pos_left (sub_lt_sub_right h a) (slope_pos hb hab)])

theorem deletionMultiplier_top {a b : ℝ} (ha : 0 < a) :
    deletionMultiplier a b a = a := by
  simp [deletionMultiplier,Real.exp_log ha]

theorem deletionMultiplier_bottom {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    deletionMultiplier a b b = b := by
  unfold deletionMultiplier slope
  rw [show Real.log a + (Real.log a-Real.log b)/(a-b)*(b-a) = Real.log b by
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring]
  exact Real.exp_log hb

/-- Beyond the large mass the secant exponential strictly exceeds the
identity. This excludes every larger closed nondegree in §3. -/
theorem lt_deletionMultiplier_of_gt {a b z : ℝ} (hb : 0 < b) (hab : b < a) (hz : a < z) :
    z < deletionMultiplier a b z := by
  have ha := hb.trans hab
  have hz₀ := ha.trans hz
  have hlo := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlo
  have h₁ : 1/a ≤ slope a b := by
    unfold slope
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    calc
      _ = 1 - b/a := by field_simp
      _ ≤ _ := by linarith
  have hz' := Real.log_lt_sub_one_of_pos (div_pos hz₀ ha)
    (by intro h; exact (ne_of_gt hz) ((div_eq_iff ha.ne').mp h |>.trans (one_mul a)))
  rw [Real.log_div hz₀.ne' ha.ne'] at hz'
  have h₂ : z/a-1 ≤ slope a b * (z-a) := by
    calc
      _ = (1/a)*(z-a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hz.le)
  unfold deletionMultiplier
  nth_rewrite 1 [← Real.exp_log hz₀]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The deletion inequality forces one distinguished part, and the
nondegree equals its limiting mass. -/
theorem deletion_rigidity {I : Type*} [DecidableEq I] {a b z : ℝ}
    (hb : 0 < b) (hab : b < a) (small : I) (J : Finset I)
    (low : deletionMultiplier a b z ≤ ∑ j ∈ J, if j = small then b else a)
    (high : (∑ j ∈ J, if j = small then b else a) ≤ z) :
    ∃ j, J = {j} ∧ z = (if j = small then b else a) := by
  let v (i : I) := if i=small then b else a
  change deletionMultiplier a b z ≤ ∑ j ∈ J, v j at low
  change (∑ j ∈ J, v j) ≤ z at high
  have ha := hb.trans hab
  have nz (i : I) : 0 ≤ v i := by
    unfold v
    split <;> positivity
  have hza : z ≤ a := by
    by_contra! h
    exact (lt_deletionMultiplier_of_gt hb hab h).not_ge (low.trans high)
  have he : J.Nonempty := by
    by_contra! h
    have H := h
    rw [H,Finset.sum_empty] at low
    exact (Real.exp_pos _).not_ge low
  obtain ⟨i,hi⟩ := he
  have hsingle : J = {i} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj ↦ ?_,fun h ↦ h.symm ▸ hi⟩
    by_contra! hji
    have hs : ({j,i} : Finset I) ⊆ J :=
      Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr hi⟩
    have H := Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ ↦ nz k)
    rw [Finset.sum_insert (by simpa using hji),Finset.sum_singleton] at H
    have hsum : a < v j + v i := by
      unfold v
      split_ifs with hjs his
      · exact False.elim (hji (hjs.trans his.symm))
      · linarith
      · linarith
      · linarith
    exact (hsum.trans_le (H.trans (high.trans hza))).false
  refine ⟨i,hsingle,?_⟩
  rw [hsingle, Finset.sum_singleton] at low high
  have hval : deletionMultiplier a b (v i) = v i := by
    unfold v
    split
    · exact deletionMultiplier_bottom hb hab
    · exact deletionMultiplier_top ha
  have hh : z ≤ v i := by
    by_contra! h
    have H := (deletionMultiplier_strictMono hb hab) h
    rw [hval] at H
    exact H.not_ge low
  exact hh.antisymm high

/-- Substitute the exact entropy profile in the deletion normalizer.
The same formula applies to the two-deletion limit by multiplicativity. -/
theorem deletion_normalizer_profile {t a b p H H' : ℝ} (_hb : 0 < b) (hab : b < a)
    (hm : t*a + b = 1) (hp : t*a^2 + b^2 = p)
    (hH : H = -(t*a*Real.log a + b*Real.log b)) (hd : -2*H' = slope a b)
    (z : ℝ) :
    Real.exp (-H + (2*p-2*z)*H') = deletionMultiplier a b z := by
  unfold deletionMultiplier
  congr 1
  have he : p-a = b*(b-a) := by
    linear_combination -hp + a*hm
  have hlog : Real.log b - Real.log a = slope a b*(b-a) := by
    unfold slope
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  linear_combination -hH + (z-p)*hd - slope a b*he + Real.log a*hm + b*hlog

theorem deletion_normalizer_two {t a b p H H' : ℝ} (hb : 0 < b) (hab : b < a)
    (hm : t*a + b = 1) (hp : t*a^2+b^2=p)
    (hH : H= -(t*a*Real.log a + b*Real.log b)) (hd : -2*H'=slope a b)
    (z₁ z₂ : ℝ) :
    Real.exp (-2*H + (4*p-2*(z₁+z₂))*H') =
      deletionMultiplier a b z₁ * deletionMultiplier a b z₂ := by
  rw [← deletion_normalizer_profile hb hab hm hp hH hd z₁,
    ← deletion_normalizer_profile hb hab hm hp hH hd z₂, ← Real.exp_add]
  congr 1
  ring

#print axioms deletion_normalizer_profile
#print axioms deletion_normalizer_two

#print axioms deletion_rigidity

#print axioms deletionMultiplier_strictMono
#print axioms deletionMultiplier_bottom
#print axioms lt_deletionMultiplier_of_gt
end
end KiwiLean.P6b
