module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

noncomputable def rationalRealPair (p : V → ℝ) : (V → ℚ) →ₗ[ℚ] ℝ where
  toFun a := ∑ v, (a v : ℝ)*p v
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,RingHom.id_apply,
      Rat.smul_def,Finset.mul_sum,mul_assoc]

theorem rationalRealPair_injective (w : V → ℝ) (hw : LinearIndependent ℚ w) :
    Function.Injective (rationalRealPair w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have H := (Fintype.linearIndependent_iff.mp hw) x
  funext i
  apply H _ i
  simpa only [rationalRealPair,LinearMap.coe_mk,AddHom.coe_mk,Rat.smul_def] using hx

theorem rationalRealPair_add_point (p w : V → ℝ) (a : V → ℚ) :
    rationalRealPair (p+w) a = rationalRealPair p a + rationalRealPair w a := by
  simp [rationalRealPair,mul_add,Finset.sum_add_distrib]

/-- At a feasible point, independent rational families constrained to
vanish at p and p+w respectively cannot share a nontrivial dependence
when the coordinates of w are rationally independent. -/
theorem affine_active_families_independent
    (a : I → V → ℚ) (b : J → V → ℚ)
    (ha : LinearIndependent ℚ a) (hb : LinearIndependent ℚ b)
    (p w : V → ℝ) (hw : LinearIndependent ℚ w)
    (za : ∀ i, rationalRealPair p (a i) = 0)
    (zb : ∀ j, rationalRealPair (p+w) (b j) = 0) :
    LinearIndependent ℚ (Sum.elim a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  let A := ∑ i, c (Sum.inl i) • a i
  let B := ∑ j, c (Sum.inr j) • b j
  change A + B = 0 at hc
  have hA : rationalRealPair p A = 0 := by
    simp [A,za]
  have hAB : rationalRealPair p A + rationalRealPair p B = 0 := by
    rw [← map_add,hc,map_zero]
  have hB : rationalRealPair (p+w) B = 0 := by
    simp [B,zb]
  rw [rationalRealPair_add_point] at hB
  have hBw : rationalRealPair w B = 0 := by linarith
  have Bzero : B=0 := rationalRealPair_injective w hw (hBw.trans (map_zero _).symm)
  have Azero : A=0 := by rw [Bzero,add_zero] at hc; exact hc
  intro i
  cases i with
  | inl i => exact Fintype.linearIndependent_iff.mp ha _ Azero i
  | inr j => exact Fintype.linearIndependent_iff.mp hb _ Bzero j

#print axioms affine_active_families_independent
end KiwiLean.Speyer.Structure.Cells
