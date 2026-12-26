import KiwiLean.S0003.GumbelLaw
import KiwiLean.S0003.TailMoments

/-! Identification of the limiting absolute moments with those of the Gumbel law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Gumbel
open Set Filter Real MeasureTheory Tail
open scoped Topology

lemma left_tail {s : ℝ}  : law.real (side true value s) ≤ exp (-s) := by
  change law.real {t | value t ≤ -s} ≤ _
  rw [cdf, gumbelCDF, neg_neg]
  exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp s])

lemma right_tail (s : ℝ) : law.real (side false value s) ≤ exp (-s) := by
  have E : side false value s = {t | value t ≤ s}ᶜ := by ext; simp [side]
  rw [E,measureReal_compl (measurableSet_le measurable measurable_const),
    probReal_univ,cdf,gumbelCDF]
  linarith [Real.add_one_le_exp (-exp (-s))]

def tail (left : Bool) (s : ℝ) :=
  if left then gumbelCDF (-s) else 1 - gumbelCDF s

lemma part_moment (left : Bool) {p : ℝ} (hp : 0 < p) :
    Integrable (fun w => part left (value w) ^ p) law ∧
    (∫ w, part left (value w) ^ p ∂law) = ∫ t in Ioi (0:ℝ), tail left (t ^ p⁻¹) := by
  have e := power_limit (l := (atTop : Filter ℕ)) (Q := fun _ => law)
    (X := fun _ => value) left (C := 1) hp zero_lt_one (fun _ => measurable) (F := tail left)
    (by
      refine Eventually.of_forall fun _ s hs => ?_
      simp only [one_mul]
      apply le_add_of_le_of_nonneg _ (by positivity)
      cases left
      · exact right_tail s
      · exact left_tail)
    (by
      intro s _
      cases left
      · exact right_limit (Q := fun _ : ℕ => law) (X := fun _ => value)
          (F := gumbelCDF) (fun _ => measurable) (fun t => by rw [← cdf]; exact tendsto_const_nhds) s
      · change Tendsto (fun _ : ℕ => law.real {w | value w ≤ -s}) atTop (𝓝 (gumbelCDF (-s)))
        simp only [cdf]
        exact tendsto_const_nhds)
  exact ⟨e.1.exists.choose_spec, tendsto_nhds_unique tendsto_const_nhds e.2⟩

theorem absolute {p : ℝ} (hp : 0 < p) :
    Integrable (fun w => |value w| ^ p) law ∧
    (∫ w, |value w| ^ p ∂law) = Tail.moment gumbelCDF p := by
  obtain ⟨hl,el⟩ := part_moment true hp
  obtain ⟨hr,er⟩ := part_moment false hp
  have E : (fun w => |value w| ^ p) =
      (fun w => part true (value w) ^ p + part false (value w) ^ p) := by
    funext w
    rcases le_total 0 (value w) with h | h
    · simp [part,abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),
        Real.zero_rpow hp.ne']
    · simp [part,abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),
        Real.zero_rpow hp.ne']
  rw [E, integral_add hl hr, el, er]
  exact ⟨hl.add hr,rfl⟩

#print axioms absolute
end KiwiLean.S0003.Gumbel
