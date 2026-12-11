import KiwiLean.PermutationCompression.Wave42_6Main

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "E" => EuclideanSpace ℝ α

noncomputable def supportDiff (a b : α) : E := EuclideanSpace.single a 1 - EuclideanSpace.single b 1

noncomputable def supportSpace (s : Finset α) (b : α) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun a : ↥(s.erase b) => supportDiff (a:α) b))

omit [Fintype α] in
theorem supportDiff_apply (a b c : α) :
    supportDiff a b c = (if c=a then (1:ℝ) else 0) - (if c=b then 1 else 0) := by
  simp [supportDiff,EuclideanSpace.single]

omit [Fintype α] in
theorem supportDiff_linearIndependent (s : Finset α) (b : α) :
    LinearIndependent ℝ (fun a : ↥(s.erase b) => supportDiff (a:α) b) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg i hi
  have H := congrArg (fun x : E => x i.val) hg
  simp only [sum_coord,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,supportDiff_apply] at H
  have hiB : i.val ≠ b := (Finset.mem_erase.mp i.prop).1
  simp only [ite_eq_right hiB,sub_zero] at H
  rw [Finset.sum_eq_single i] at H
  · simpa using H
  · intro j _ hj
    have HJ : i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [HJ]
  · exact fun h => (h hi).elim

omit [Fintype α] in
theorem supportSpace_dim {s : Finset α} {b : α} (hb : b∈s) :
    Module.finrank ℝ (supportSpace s b)=s.card-1 := by
  rw [supportSpace,finrank_span_eq_card (supportDiff_linearIndependent s b)]
  rw [Fintype.card_coe,Finset.card_erase_of_mem hb]

theorem supportSpace_centered (s : Finset α) (b : α) :
    supportSpace s b ≤ (ℝ ∙ (onesVector : E))ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜:=ℝ)
    (u:=(onesVector : E)) (v:=supportDiff i b)).mpr
  rw [PiLp.inner_apply]
  simp [onesVector,supportDiff_apply,Finset.sum_sub_distrib]

omit [Fintype α] in
theorem supportDiff_mem_base {s : Finset α} {a b : α} (ha : a∈s) :
    supportDiff a b∈supportSpace s b := by
  by_cases H : a=b
  · subst a
    simp [supportDiff]
  · exact Submodule.subset_span (Set.mem_range_self (⟨a,Finset.mem_erase.mpr ⟨H,ha⟩⟩ : ↥(s.erase b)))

omit [Fintype α] in
theorem supportDiff_mem {s : Finset α} {a c b : α} (ha : a∈s) (hc : c∈s) :
    supportDiff a c∈supportSpace s b := by
  have H := (supportSpace s b).sub_mem (supportDiff_mem_base ha) (supportDiff_mem_base hc)
  have HI : supportDiff a b-supportDiff c b=supportDiff a c := by unfold supportDiff; abel
  rwa [HI] at H

noncomputable def supportUnit (a b : α) : E := (Real.sqrt 2)⁻¹ • supportDiff a b

theorem supportUnit_norm {a b : α} (h : a≠b) : ‖supportUnit a b‖=1 := by
  have H : ‖supportDiff a b‖^2=2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [supportDiff,inner_sub_left,inner_sub_right,EuclideanSpace.inner_single_left]
    norm_num [EuclideanSpace.single, h,Ne.symm h]
  have N : ‖supportDiff a b‖=Real.sqrt 2 := by rw [← H,Real.sqrt_sq (norm_nonneg _)]
  rw [supportUnit,norm_smul,N,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem permCoord_supportUnit (σ : Equiv.Perm α) (a b : α) :
    permCoord σ (supportUnit a b) = supportUnit (σ a) (σ b) := by
  unfold supportUnit supportDiff
  simp only [map_smul,map_sub,permCoord,EuclideanSpace.piLpCongrLeft_single]

theorem supportSpace_full_norm_of_two_overlap (s : Finset α) (b : α) (σ : Equiv.Perm α)
    (h : 2≤(overlap s σ).card) : ‖compression (supportSpace s b) σ‖=1 := by
  rw [← compressionSize_eq_norm]
  apply le_antisymm (compressionSize_le_one _ _)
  obtain ⟨a,ha,c,hc,hne⟩ := Finset.one_lt_card.mp h
  have Ha : a∈s ∧ σ a∈s := Finset.mem_filter.mp ha
  have Hc : c∈s ∧ σ c∈s := Finset.mem_filter.mp hc
  let V := supportSpace s b
  have hy : supportUnit a c∈V := V.smul_mem _ (supportDiff_mem Ha.1 Hc.1)
  have hx : supportUnit (σ a) (σ c)∈V := V.smul_mem _ (supportDiff_mem Ha.2 Hc.2)
  have hyN := supportUnit_norm hne
  have hxN := supportUnit_norm (σ.injective.ne hne)
  have H := inner_le_compressionSize σ hx hy hxN hyN
  rw [permCoord_supportUnit,real_inner_self_eq_norm_sq,hxN,one_pow,abs_one] at H
  exact H

#print axioms supportSpace_full_norm_of_two_overlap
end KiwiLean.Wave42_6
