import KiwiLean.S0003.GreenScale
import KiwiLean.S0003.GreenDuality

/-! A weak Green equation for the local laws suffices for both
directions of the variational representation. Only the equilibrium
charge must be represented by a mixture of local laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Rayleigh
open scoped RealInnerProductSpace

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Form F} {K : Submodule ℝ F}
    {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {G : (∀ i, Ω i) → ι → ι → ℝ} {D : F →ₗ[ℝ] H}

structure Potentials (T : Trace Q K) (D : F →ₗ[ℝ] H)
    (G : (∀ i, Ω i) → ι → ι → ℝ) where
  gradient : ∀ f, Q.energy f = ‖D f‖^2
  ν : ∀ i, Ω i → F →ₗ[ℝ] ℝ
  mass : ∀ i v, ν i v Q.one = 1
  positive : ∀ i v f, T.positive f → 0 ≤ ν i v f
  support : ∀ i v f, f ∈ K → ν i v f = 0
  u : ∀ i, Ω i → F
  mean : ∀ i v, Q.mean (u i v) = 0
  weak : ∀ i v f, Q.mean f = 0 → ⟪D (u i v), D f⟫ = ν i v f
  kernel : ∀ w i j, ν i (w i) (u j (w j)) = G w i j

namespace Potentials

variable {T : Trace Q K} (P : Potentials T D G) (s : Split ι) (w : ∀ i, Ω i)

def law : F →ₗ[ℝ] ℝ := ∑ i, s.p i • P.ν i (w i)
def potential : F := ∑ i, s.p i • P.u i (w i)

lemma law_apply (f : F) : P.law s w f = ∑ i, s.p i * P.ν i (w i) f := by
  simp only [law,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma zero_mean : Q.mean (P.potential s w) = 0 := by
  simp [potential,map_sum,P.mean]

lemma equation (f : F) (hf : Q.mean f = 0) :
    ⟪D (P.potential s w), D f⟫ = P.law s w f := by
  rw [P.law_apply,potential,map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,real_inner_smul_left,P.weak i _ f hf]

lemma identity : P.law s w (P.potential s w) = mix s (G w) := by
  rw [P.law_apply,mix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [potential,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,P.kernel w i j,mul_assoc]

lemma exact_energy : Q.energy (P.potential s w) = mix s (G w) := by
  rw [P.gradient,←real_inner_self_eq_norm_sq,P.equation s w _ (P.zero_mean s w),
    P.identity]

end Potentials
end KiwiLean.S0003.Green
