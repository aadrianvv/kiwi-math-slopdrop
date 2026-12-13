import KiwiLean.P6c.StructureMaximal
import KiwiLean.P6c.AffineParameters
import Mathlib.Tactic

/-! The affine extension rate in normalized form. The upper bound holds
for all admissible posets, not only maximizers. -/
namespace KiwiLean.P6c.Structure
noncomputable section

def extensionRatio (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] : ℝ :=
  (KiwiLean.P6a.extensions V : ℝ) / (Fintype.card V).factorial

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

theorem ratio_le_of_count {r G : ℕ} (hn : 0 < Fintype.card V)
    (hu : (Fintype.card V)^r * KiwiLean.P6a.extensions V ≤
      G*(Fintype.card V).factorial) :
    extensionRatio V ≤ (G:ℝ) / (Fintype.card V:ℝ)^r := by
  unfold extensionRatio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm (KiwiLean.P6a.extensions V : ℝ)]
  exact_mod_cast hu

theorem Core.ratio_le {r q K B : ℕ} {C : Finset V} (h : Core r q K C)
    (hpos : 0 < Fintype.card V) (hn : Fintype.card V ≤ 4*B*q) :
    extensionRatio V ≤ ((4*B:ℕ):ℝ)^r / (Fintype.card V:ℝ)^r := by
  rw [← Nat.cast_pow]
  exact ratio_le_of_count hpos (h.upper hn)

/-- Below the extraction threshold the bound is automatic; above it
the disjoint-star estimate applies. No upper bound on a is needed. -/
theorem affine_upper_all (r : ℕ) (a b : ℚ) (hr : 0 < r) (ha : (r:ℚ)-1 < a) :
    ∃ (G : ℝ) (n₀ : ℕ), 0 < G ∧ 0 < n₀ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W → (comparisonCount W : ℚ) = a*Fintype.card W+b →
        extensionRatio W ≤ G / (Fintype.card W:ℝ)^r := by
  obtain ⟨B,K,M,hB,_,H⟩ := affine_structure r 1 a b hr ha
  refine ⟨(((4*B)^r : ℕ):ℝ),M+1,by positivity,by omega,?_⟩
  intro W _ _ _ hn hm
  apply ratio_le_of_count (by omega)
  by_cases he : (Fintype.card W).factorial ≤ (Fintype.card W)^r * KiwiLean.P6a.extensions W
  · obtain ⟨q,C,_,hq,hC⟩ := H W (by omega) hm (by rw [one_mul]; exact he)
    exact hC.upper hq
  · exact (le_of_not_ge he).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem affine_ratio_rate (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r:ℚ)-1 < a) (hhi : a ≤ (r:ℚ)) :
    ∃ (c G : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < G ∧ 0 < n₀ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W → (comparisonCount W : ℚ) = a*Fintype.card W+b →
        MaximalAtCount W →
        c / (Fintype.card W:ℝ)^r ≤ extensionRatio W ∧
        extensionRatio W ≤ G / (Fintype.card W:ℝ)^r := by
  obtain ⟨F,M,hF,H⟩ := affine_lower r a b hhi
  obtain ⟨G,L,hG,hL,H'⟩ := affine_upper_all r a b hr hlo
  refine ⟨1/(F:ℝ),G,max M L,by positivity,hG,hL.trans_le (le_max_right _ _),?_⟩
  intro W _ _ _ hn hm hmax
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  refine ⟨?_,H' W hn₂ hm⟩
  have hn' := hL.trans_le hn₂
  rw [← div_mul_eq_div_div, extensionRatio]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,mul_comm (KiwiLean.P6a.extensions W : ℝ)]
  exact_mod_cast H W hn₁ hm hmax

theorem real_affine_ratio_rate (r : ℕ) {a b : ℝ} (hr : 0 < r)
    (hlo : (r:ℝ)-1 < a) (hhi : a ≤ (r:ℝ))
    (hadm : Set.Infinite {n : ℕ | ∃ m : ℕ, (m:ℝ) = a*n+b}) :
    ∃ (c G : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < G ∧ 0 < n₀ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W → (comparisonCount W : ℝ) = a*Fintype.card W+b →
        MaximalAtCount W →
        c / (Fintype.card W:ℝ)^r ≤ extensionRatio W ∧
        extensionRatio W ≤ G / (Fintype.card W:ℝ)^r := by
  obtain ⟨A,B,hA,_,H⟩ := infinite_admissible_rational hadm
  rw [← hA] at hlo hhi
  obtain ⟨c,G,M,hc,hG,hM,h⟩ := affine_ratio_rate r A B hr
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  refine ⟨c,G,M,hc,hG,hM,?_⟩
  intro W _ _ _ hn hm hmax
  exact h W hn ((H _ _).mp hm) hmax

#print axioms real_affine_ratio_rate
#print axioms Core.ratio_le
#print axioms affine_upper_all
#print axioms affine_ratio_rate
end
end KiwiLean.P6c.Structure
