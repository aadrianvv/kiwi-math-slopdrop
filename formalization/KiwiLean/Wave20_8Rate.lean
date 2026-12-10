import KiwiLean.Wave20_8Cube
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The quantitative ternary case of Ku's Conjecture 5.6. A layer of binary
words gives the lower bound. The central coefficient is at least the average
binomial coefficient, so Stirling's formula is unnecessary. -/
namespace KiwiLean.Wave20_8Cube
open Finset Filter
open scoped Topology

private def binaryWord (s : Finset (Fin d)) : Word d := fun i => if i ∈ s then 1 else 0

private theorem binary_injective : Function.Injective (@binaryWord d) := by
  intro s t eq
  ext i
  have h := congrFun eq i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [binaryWord]

def middleLayer (d : ℕ) : Finset (Word d) :=
  ((univ : Finset (Fin d)).powersetCard (d/2)).image binaryWord

private theorem mid_eq {a b c : Word d} (hm : Mid a b c) (hab : a = b) : a = c := by
  subst b
  funext i
  apply Fin.ext
  have := hm i
  omega

private theorem endpoint_mid {a b c : Word d} (hm : Mid a b c) (hne : a ≠ c) :
    ¬ (a ∈ middleLayer d ∧ b ∈ middleLayer d) := by
  rintro ⟨ha,hb⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  have sub : s ⊆ t := by
    intro i hi
    by_contra no
    have := hm i
    simp [binaryWord,hi,no] at this
  have eq := eq_of_subset_of_card_le sub (show t.card ≤ s.card by
    rw [(mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2])
  exact hne (mid_eq hm (congrArg binaryWord eq))

theorem middle_layer_witness (d : ℕ) :
    Feasible (middleLayer d) ∧ (middleLayer d).card = d.choose (d/2) := by
  refine ⟨?_,by simp [middleLayer,card_image_of_injective _ binary_injective]⟩
  intro a b c hne hm
  have rev : Mid c b a := fun i => by simpa [Nat.add_comm] using hm i
  refine ⟨endpoint_mid hm hne, ?_, fun h => endpoint_mid rev hne.symm h.symm⟩
  rintro ⟨ha,hc⟩
  obtain ⟨s,_,rfl⟩ := mem_image.mp ha
  obtain ⟨t,_,rfl⟩ := mem_image.mp hc
  apply hne
  funext i
  have h := hm i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [binaryWord] <;> omega

private theorem exists_best (d : ℕ) :
    ∃ S : Finset (Word d), Feasible S ∧ ∀ T : Finset (Word d), Feasible T → T.card ≤ S.card := by
  classical
  let all := (univ : Finset (Finset (Word d))).filter Feasible
  have nonempty : all.Nonempty := ⟨middleLayer d,by simp [all,(middle_layer_witness d).1]⟩
  obtain ⟨S,hS,hm⟩ := all.exists_max_image Finset.card nonempty
  exact ⟨S,(mem_filter.mp hS).2,fun T ht => hm T (by simp [all,ht])⟩

private noncomputable def best (d : ℕ) := Classical.choose (exists_best d)

/-- Maximum occupied fraction, attained by a saturated configuration. -/
noncomputable def ternaryDensity (d : ℕ) : ℝ := ((best d).card : ℝ) / 3^d

theorem ternaryDensity_isGreatest (d : ℕ) :
    IsGreatest {x : ℝ | ∃ S : Finset (Word d), Maximal Feasible S ∧
      x = (S.card : ℝ) / Fintype.card (Word d)} (ternaryDensity d) := by
  have hs := Classical.choose_spec (exists_best d)
  have hc : Fintype.card (Word d) = 3^d := by simp [Word]
  have hm : Maximal Feasible (best d) :=
    ⟨hs.1,fun t ht sub => (eq_of_subset_of_card_le sub (hs.2 t ht)).ge⟩
  constructor
  · exact ⟨best d,hm,by simp [ternaryDensity,hc]⟩
  · rintro _ ⟨T,ht,rfl⟩
    simp only [ternaryDensity,hc,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs.2 T ht.1) (by positivity)

theorem ternary_density_bounds (d : ℕ) :
    (d.choose (d/2) : ℝ) / 3^d ≤ ternaryDensity d ∧ ternaryDensity d ≤ (2/3 : ℝ)^d := by
  have hs := Classical.choose_spec (exists_best d)
  obtain ⟨hm,hc⟩ := middle_layer_witness d
  have low := hs.2 _ hm
  rw [hc] at low
  have up := ternary_bound _ hs.1
  simp only [ternaryDensity,div_pow]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · exact_mod_cast low
  · exact_mod_cast up

private theorem central_average (d : ℕ) : 2^d ≤ (d+1)*d.choose (d/2) := by
  calc
    2^d = ∑ j ∈ range (d+1), d.choose j := (Nat.sum_range_choose d).symm
    _ ≤ ∑ _j ∈ range (d+1), d.choose (d/2) := sum_le_sum fun j _ => Nat.choose_le_middle j d
    _ = _ := by simp

theorem ternary_density_root_limit :
    Tendsto (fun d : ℕ => ternaryDensity d ^ ((d : ℝ)⁻¹)) atTop (𝓝 (2/3 : ℝ)) := by
  have growth : Tendsto (fun d : ℕ => (d : ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have factor : Tendsto (fun d : ℕ => ((d : ℝ)+1)^((d : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def,one_div] using
      (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp growth
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun d : ℕ =>
    (2/3 : ℝ) / (((d : ℝ)+1)^((d : ℝ)⁻¹))) (h := fun _ => (2/3 : ℝ))
    (by simpa [Pi.div_def] using tendsto_const_nhds.div factor (by norm_num : (1:ℝ) ≠ 0)) tendsto_const_nhds
  all_goals filter_upwards [eventually_gt_atTop 0] with d hd
  · have av : (2:ℝ)^d ≤ ((d:ℝ)+1) * (d.choose (d/2) : ℝ) := by exact_mod_cast central_average d
    have low := (ternary_density_bounds d).1
    have h₁ : (2/3 : ℝ)^d / ((d:ℝ)+1) ≤ ternaryDensity d := by
      apply le_trans _ low
      rw [div_pow,div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using av)
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ (d : ℝ)⁻¹)
    rwa [Real.div_rpow (by positivity) (by positivity),Real.pow_rpow_inv_natCast (by norm_num) hd.ne'] at h₂
  · have low := (ternary_density_bounds d).1
    have pos : 0 ≤ ternaryDensity d := le_trans (by positivity) low
    have h := Real.rpow_le_rpow pos (ternary_density_bounds d).2 (by positivity : 0 ≤ (d:ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) hd.ne'] at h

theorem ternary_density_limit : Tendsto ternaryDensity atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ => (0 : ℝ)) (h := fun d : ℕ => (2/3 : ℝ)^d) tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · intro d
    exact le_trans (by positivity) (ternary_density_bounds d).1
  · exact fun d => (ternary_density_bounds d).2

#print axioms ternary_density_limit
#print axioms middle_layer_witness
#print axioms ternaryDensity_isGreatest
#print axioms ternary_density_bounds
#print axioms ternary_density_root_limit
end KiwiLean.Wave20_8Cube
