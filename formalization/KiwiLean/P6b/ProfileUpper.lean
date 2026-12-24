import KiwiLean.P6b.MultipartiteAsymptotic
import KiwiLean.P6b.EntropyPrefactor
import KiwiLean.P6b.BranchStability
import KiwiLean.P6b.DeletionProfile
import KiwiLean.P6b.DeletionShift

/-! Compare the part-size entropy with the branch entropy at the actual
graph density, before letting n grow. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Real Filter
open scoped Topology
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] [DecidableEq I]

omit [DecidableEq V] [Nonempty V] in
theorem collision_le_of_independent (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → I) (hind : ∀ x y, G.Adj x y → c x ≠ c y) :
    (∑ i, partMass c i ^ 2) ≤ density G := by
  have H (x : V) : partMass c (c x) ≤ nonadjFrac G x := by
    unfold partMass nonadjFrac TightLaw.absent
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← sum_boole]
    apply sum_le_sum
    intro y _
    by_cases h : c y = c x
    · have hnot : ¬G.Adj x y := fun hxy ↦ (hind x y hxy) h.symm
      simp [h,hnot]
    · by_cases h' : G.Adj x y <;> simp [h,h']
  have he : density G = (∑ x, nonadjFrac G x) / Fintype.card V := by
    simp only [density,nonadjFrac,TightLaw.absent,← sum_boole,Fintype.sum_prod_type,← sum_mul,
      sq,div_eq_mul_inv,mul_inv,mul_assoc]
  have hc : (∑ i, partMass c i ^ 2) = (∑ x, partMass c (c x)) / Fintype.card V := by
    simpa only [sq] using partMass_sum_mul c (partMass c)
  rw [hc,he]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ ↦ H x)) (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem part_entropy_le (G : SimpleGraph V) [DecidableRel G.Adj] {H : ℝ → ℝ}
    (h : Scalar.Profile H) (c : V → I) (hind : ∀ x y, G.Adj x y → c x ≠ c y)
    (hpos : 0 < ∑ i, partMass c i ^ 2) :
    (∑ i, partMass c i * Real.log (partMass c i)) ≤ -H (density G) := by
  have hb := collision_le_of_independent G c hind
  have hd := density_range G
  have hE := h.entropy (partMass c) (partMass_nonneg c) (partMass_sum c)
  have hh := h.anti ⟨hpos,hb.trans hd.2⟩ ⟨hpos.trans_le hb,hd.2⟩ hb
  linarith only [hE,hh]

theorem sqrt_power (n t : ℕ) :
    Real.sqrt (2*(n:ℝ)*Real.pi)^t =
      (2*Real.pi)^((t:ℝ)/2) * (n:ℝ)^((t:ℝ)/2) := by
  rw [show 2*(n:ℝ)*Real.pi = (2*Real.pi)*(n:ℝ) by ring,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity),
    show (1/2:ℝ)*t = (t:ℝ)/2 by ring,Real.mul_rpow (by positivity) (by positivity)]

def massConstant (t : ℕ) {I : Type} [Fintype I] (x : I → ℝ) : ℝ :=
  (2*Real.pi)^((t:ℝ)/2) * ∏ i, Real.sqrt (x i)

theorem massPrefactor_factor {I : Type} [Fintype I] (t : ℕ)
    (ht : Fintype.card I = t+1) (m : I → ℕ) (n : ℕ) :
    massPrefactor m n =
      normalizer (fun _ ↦ massConstant t (fun i ↦ (m i : ℝ)/(n:ℝ)))
        (fun _ ↦ -(∑ i, ((m i : ℝ)/(n:ℝ)) * Real.log ((m i : ℝ)/(n:ℝ))))
        ((t:ℝ)/2) n 0 := by
  unfold massPrefactor normalizer massConstant
  rw [ht,Nat.add_sub_cancel,sqrt_power]
  rw [neg_mul,mul_neg,neg_neg]
  ring

theorem massConstant_branch {I : Type} [Fintype I] [DecidableEq I] (t : ℕ)
    (ht : Fintype.card I = t+1) (q : ℝ) (i₀ : I) (ha : 0 ≤ largeMass t q)
    (_hb : 0 ≤ smallMass t q) : massConstant t (branchMass t q i₀) = prefactor t q := by
  classical
  unfold massConstant prefactor
  congr 1
  rw [← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  rw [show branchMass t q i₀ i₀ = smallMass t q by simp [branchMass]]
  have He : (∏ i ∈ (univ : Finset I).erase i₀, Real.sqrt (branchMass t q i₀ i)) =
      (Real.sqrt (largeMass t q))^t := by
    calc
      _ = ∏ _i ∈ (univ : Finset I).erase i₀, Real.sqrt (largeMass t q) := by
        apply prod_congr rfl
        intro i hi
        simp only [branchMass,ite_eq_right (ne_of_mem_erase hi)]
      _ = _ := by simp [Finset.card_erase_of_mem,ht]
  rw [He,Real.sqrt_mul (pow_nonneg ha _)]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha]
  ring_nf

theorem tendsto_massConstant {I : Type} [Fintype I] (t : ℕ)
    (x : ℕ → I → ℝ) (y : I → ℝ)
    (hx : ∀ i, Tendsto (fun j ↦ x j i) atTop (𝓝 (y i))) :
    Tendsto (fun j ↦ massConstant t (x j)) atTop (𝓝 (massConstant t y)) := by
  unfold massConstant
  exact (tendsto_finsetProd univ (fun i _ ↦ Real.continuous_sqrt.continuousAt.tendsto.comp
    (hx i))).const_mul _

#print axioms massConstant_branch

#print axioms collision_le_of_independent
#print axioms part_entropy_le
end
end KiwiLean.P6b
