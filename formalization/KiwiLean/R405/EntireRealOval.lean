import KiwiLean.R405.FiniteValentEnd
import KiwiLean.R405.PolarPolynomial
import KiwiLean.R405.AntiAffineJordan
import KiwiLean.R405.SchwarzAnalyticTrace
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # The real germ surface cannot uniformize to the whole plane
An antiholomorphic involution of the entire plane is necessarily anti-affine:
its conjugate and the inverse conjugate have polynomial extension at infinity,
and their actual degrees multiply to one. The fixed set cannot contain a Jordan
circle. This is independent of the forward map and of its dynamics. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial Complex
open scoped ComplexConjugate Polynomial

theorem entire_polynomial_of_injective {f : ℂ → ℂ} (ha : Differentiable ℂ f)
    (hi : Injective f) : ∃ P : ℂ[X], ∀ z, f z=P.eval z := by
  have H := (finite_valent_affine_and_reciprocal (f:=f) (fun z _ => ha.analyticAt z)
    (fun y => ((finite_singleton y).preimage hi.injOn).subset inter_subset_right)).2
  obtain ⟨n,hn⟩ := H
  let g (z:ℂ) := z^n*f z⁻¹
  have hg : AnalyticAt ℂ g 0 := by simpa only [g,sub_zero,smul_eq_mul] using hn
  obtain ⟨P,_,hP⟩ := polynomial_of_polar_end n ha hg (Eventually.of_forall fun _ => rfl)
  exact ⟨P,hP⟩

theorem plane_anti_involution_affine {j : ℂ → ℂ} (hi : Involutive j)
    (hj : ∀ z : ℂ, AnalyticAt ℂ (fun w => conj (j w)) z) :
    ∃ a b : ℂ, ∀ z, j z=a*conj z+b := by
  let F (z:ℂ) := conj (j z)
  let G (z:ℂ) := j (conj z)
  have hF : Differentiable ℂ F := fun z => (hj z).differentiableAt
  have hG : Differentiable ℂ G := by
    intro z
    have H : AnalyticAt ℂ (mirror F) (conj (conj z)) := analytic_mirror (hj (conj z))
    have he : mirror F=G := funext fun w => by simp [mirror,F,G]
    rw [he,conj_conj] at H
    exact H.differentiableAt
  have hFG (z:ℂ) : F (G z)=z := by simp [F,G,hi (conj z)]
  have hGF (z:ℂ) : G (F z)=z := by simp [F,G,hi z]
  obtain ⟨P,hP⟩ := entire_polynomial_of_injective hF (show LeftInverse G F from hGF).injective
  obtain ⟨Q,hQ⟩ := entire_polynomial_of_injective hG (show LeftInverse F G from hFG).injective
  have E : P.comp Q=X := Polynomial.funext fun z => by
    rw [eval_comp,eval_X,←hQ z,←hP]; exact hFG z
  have hprod := congrArg natDegree E
  rw [natDegree_comp,natDegree_X] at hprod
  have hn : P.natDegree=1 := Nat.eq_one_of_dvd_one ⟨Q.natDegree,hprod.symm⟩
  obtain ⟨a,b,he⟩ := exists_eq_X_add_C_of_natDegree_le_one hn.le
  refine ⟨conj a,conj b,fun z => ?_⟩
  have hz := congrArg conj (hP z)
  simpa [F,he] using hz

theorem no_plane_real_jordan {j : ℂ → ℂ} (hi : Involutive j)
    (hj : ∀ z : ℂ, AnalyticAt ℂ (fun w => conj (j w)) z)
    {K : Circle → ℂ} (hK : Continuous K) (hKi : Injective K) :
    ¬∀ z, j (K z)=K z := by
  obtain ⟨a,b,hab⟩ := plane_anti_involution_affine hi hj
  exact fun H => anti_affine_not_fix_jordan hK hKi a b (fun z => (hab (K z)).symm.trans (H z))

#print axioms plane_anti_involution_affine
#print axioms no_plane_real_jordan
end KiwiLean.R405
