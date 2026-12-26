import KiwiLean.R007.UniformDurfeeLimit
import KiwiLean.R007.ExactWingTail

/-! # A positive proportion of the exact fiber has central Durfee side

We test the dequantized local limit by a compact triangular cutoff, then
return to a count of the actual integer configurations.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real Finset SideCLT BlockFourier YoungDiagram
open scoped ENNReal Topology

local instance centralSpace (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤
local instance centralDiscrete (n : ℕ) : DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)

theorem side_as_sum (n d : ℕ) :
    uniformSideMass n d = (∑ u : atArea n, if u.val.d = d then (1:ℝ) else 0) / partCount n := by
  classical
  let s := {p : Nat.Partition n | side (ofPartition p) = d}
  have fin : s.Finite := s.toFinite
  have cnt : Measure.count s = (Nat.card s:ℝ≥0∞) := by
    rw [Measure.count_apply_finite s fin,Nat.card_coe_set_eq,s.ncard_eq_toFinset_card fin]
  have he : Nat.card s = Nat.card {u : atArea n // u.val.d = d} :=
    Nat.card_congr ((codesAtSize n).subtypeEquiv
      (p:=fun p => side (ofPartition p) = d) (q:=fun u : atArea n => u.val.d = d) (fun _ => Iff.rfl))
  change (uniformOn (Set.univ : Set (Nat.Partition n)) s).toReal = _
  rw [uniformOn_univ,cnt,he,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    partCount,Nat.card_eq_fintype_card (α:=Nat.Partition n),Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem uniform_test (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∫ x, uniformSideDensity n x * f (indexedSide (temperature n) x)) =
      (∑ u : atArea n, f u.val.d) / partCount n := by
  classical
  let s := sqrt (temperature n)
  have hs : 0 < s := sqrt_pos.mpr (temperature_pos n)
  let p (d : ℕ) := s * uniformSideMass n d * f d
  let D := univ.image (fun u : atArea n => u.val.d)
  have p0 (d : ℕ) : 0 ≤ p d := mul_nonneg (mul_nonneg hs.le measureReal_nonneg) (hf d)
  have ps (d : ℕ) (h : d ∉ D) : p d = 0 := by
    have hu (u : atArea n) : u.val.d ≠ d := fun he => h (mem_image.mpr ⟨u,mem_univ _,he⟩)
    simp [p,side_as_sum,hu]
  let g := (Set.Ici (0:ℝ)).indicator (fun z : ℝ => p ⌊z*s⌋₊)
  have he (x : ℝ) : uniformSideDensity n x * f (indexedSide (temperature n) x) =
      g (x+b*s) := by
    by_cases h : x+b*s ∈ Set.Ici (0:ℝ)
    · unfold uniformSideDensity g
      rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      rfl
    · unfold uniformSideDensity g
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]
  simp_rw [he]
  rw [integral_add_right_eq_self,show (∫ x, g x) = (∑' d, p d)/s from
    positive_step_integral hs p p0 (summable_of_ne_finset_zero ps),tsum_eq_sum ps]
  have hd (d : ℕ) : p d = ∑ u : atArea n, if u.val.d = d then s * f d / partCount n else 0 := by
    unfold p
    rw [side_as_sum,mul_div_assoc',div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
    exact sum_congr rfl fun u _ => by split <;> simp
  simp_rw [hd]
  rw [sum_comm]
  have ha (u : atArea n) :
      (∑ d ∈ D, if u.val.d = d then s * f d / partCount n else 0) = s * f u.val.d / partCount n := by
    have hu : u.val.d ∈ D := mem_image_of_mem _ (mem_univ u)
    simp [hu]
  simp_rw [ha]
  rw [← sum_div,← mul_sum,div_right_comm,mul_div_cancel_left₀ _ hs.ne']

def central (n d : ℕ) : Prop := |loc (temperature n) d| ≤ 1

open Classical in
def centralCard (n : ℕ) : ℝ :=
  ∑ u : atArea n, if central n u.val.d then (1:ℝ) else 0

def tent (x : ℝ) := max 0 (1 - |x|)
theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left ..
theorem tent_bound (x : ℝ) : ‖tent x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (tent_nonneg _)]
  exact max_le zero_le_one (sub_le_self _ (abs_nonneg _))

theorem central_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * partCount n ≤ centralCard n := by
  classical
  let a := posteriorSlope b (clock b)
  have ha : 0 < a := posteriorSlope_pos b (clock_positive (Real.log_pos (by norm_num)))
  let g (x : ℝ) := exp (-a * x^2) / sqrt (π/a)
  have hg : Integrable g := (integrable_exp_neg_mul_sq ha).div_const _
  have ht : Continuous tent := by unfold tent; fun_prop
  have hpos : 0 < ∫ x, g x * tent x := by
    apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℝ))
    · exact (show Continuous g by unfold g; fun_prop).mul ht
    · exact hg.mul_bdd ht.aestronglyMeasurable (ae_of_all _ tent_bound)
    · exact fun x => mul_nonneg (by unfold g; positivity) (tent_nonneg _)
    · simp [tent,g,Real.sqrt_ne_zero'.mpr (show 0 < π/a by positivity)]
  have hi (n : ℕ) : Integrable (uniformSideDensity n) := by
    have he := uniform_test n (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,area_count_eq,div_self (partCount_pos n).ne'] at he
    exact Integrable.of_integral_ne_zero (he ▸ one_ne_zero)
  let F (n : ℕ) (x : ℝ) := tent (loc (temperature n) (indexedSide (temperature n) x))
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (ht.measurable.comp ((measurable_of_countable (loc (temperature n))).comp (indexedSide_meas (temperature n)))).aestronglyMeasurable
  have hf (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (tent x)) :=
    ht.continuousAt.tendsto.comp (indexedSide_loc _ temperature_pos temperature_large x)
  have hl := moving_weighted_density uniformSideDensity g hi hg uniform_durfee_L1 F tent hm
    (ae_of_all _ hf) (K:=1) (.of_forall fun _ => ae_of_all _ fun _ => tent_bound _)
  refine ⟨_,half_pos hpos,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hpos))] with n hn
  have he := uniform_test n (fun d => tent (loc (temperature n) d)) (fun _ => tent_nonneg _)
  refine ((lt_div_iff₀ (partCount_pos n)).mp (hn.trans_eq he)).le.trans ?_
  apply sum_le_sum
  intro u _
  by_cases hu : central n u.val.d
  · rw [ite_eq_left hu]
    exact le_trans (le_abs_self _) (tent_bound _)
  · rw [ite_eq_right hu]
    exact max_le le_rfl (sub_nonpos.mpr (le_of_not_ge hu))

#print axioms central_mass
end KiwiLean.R007.Switch
