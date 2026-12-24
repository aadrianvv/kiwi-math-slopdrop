import KiwiLean.R007.BitCorrelation

/-! # Simultaneous ballot and nonnegative slope on the exact area fiber -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {d m w N : ℕ} {M A : ℝ}

def joint (a : Fin d → ℕ) (x : ℝ) :=
  {v : ArrayPair d | v ∈ ballot a x ∧ 0 ≤ tiltSum v}

theorem bit_joint (a : Fin d → ℕ) (x : ℝ) (v : ArrayPair d) :
    (∑ b, yes (spin b v ∈ ballot a x)) ≤ 2 * ∑ b, yes (spin b v ∈ joint a x) := by
  let f (b : Fin d → Bool) := yes (spin b v ∈ ballot a x)
  let g (b : Fin d → Bool) := yes (upBits v b)
  let r (i : Fin d) (t : Bool) := signStep ((v.2 i:ℤ)-v.1 i) t
  have he (b : Fin d → Bool) (i : Fin d) :
      ((spin b v).2 i:ℤ) - (spin b v).1 i = r i (b i) := by
    cases h : b i <;> simp [spin,spins,r,h,signStep]
  have hf (b c : Fin d → Bool) (h : ∀ i, r i (b i) ≤ r i (c i)) : f b ≤ f c := by
    apply yes_mono
    intro hb z hz hm hu
    apply le_trans (hb z hz hm hu)
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hz i)
    apply Int.cast_le.mpr
    rw [balStep,balStep,he,he]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  have hg (b c : Fin d → Bool) (h : ∀ i, r i (b i) ≤ r i (c i)) : g b ≤ g c := by
    apply yes_mono
    intro hb
    apply le_trans hb
    apply sum_le_sum
    intro i _
    rw [he,he]
    exact h i
  have hi (b : Fin d → Bool) : f b*g b = yes (spin b v ∈ joint a x) := by
    by_cases h : spin b v ∈ ballot a x <;> by_cases ht : 0 ≤ tiltSum (spin b v) <;>
      simp [f,g,yes,joint,h,upBits,ht]
  have hc := bit_correlation r f g hf hg
  simp_rw [hi] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^d by positivity)
  apply (mul_le_mul_of_nonneg_right (slope_count v)
    (sum_nonneg (fun _ _ => yes_nonneg _))).trans
  rw [mul_assoc,mul_comm (∑ b, yes (upBits v b)),mul_left_comm ((2:ℝ)^d)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem joint_price (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (ha : 0 < A) (n : ℕ) (u : ArrayPair m)
    {x : ℝ} (hx : 2 ≤ x) (hb : 2*x ≤ A) :
    let q := boltzTilt M hM
    (completion q m w n u - 2*(ticketCap N * (48*M^2*w / A^2))) * (x/(16*A)) ≤
      (tailPairLaw q m w).real (finishes n u w ∩ joint (highStep m) x) := by
  intro q
  have hp : 0 ≤ x := by linarith
  apply (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (tail_good hM hN hw hm ha n u))
    (by positivity : 0 ≤ x/(16*A))).trans
  apply orbit_mass (tail_spin_law q m)
  intro v hv
  have hu := (ballot_count _ v ha hx hb hv.2).trans (bit_joint _ _ v)
  have hs : (2:ℝ)^w * (x/(16*A)) ≤ ∑ b, yes (spin b v ∈ joint (highStep m) x) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    exact le_trans (le_of_eq (by ring)) hu
  apply hs.trans
  apply sum_le_sum
  intro b _
  apply yes_mono
  intro h
  refine ⟨?_,h⟩
  have hs' := hv.1
  simp only [finishes,Set.mem_ofPred,append_size] at hs' ⊢
  have he : blockCharge (m+1) (spin b v).1 + blockCharge (m+1) (spin b v).2 =
      blockCharge (m+1) v.1 + blockCharge (m+1) v.2 := by
    unfold blockCharge
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h' : b i <;> simp [spin,spins,h',add_comm]
  omega

#print axioms joint_price
end KiwiLean.R007.Switch.Low
