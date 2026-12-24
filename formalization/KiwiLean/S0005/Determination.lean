import KiwiLean.S0005.Harmonic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! S0005. A bounded injective complex coordinate and its conjugate
generate a measure-determining algebra. The coordinate used for planar
occupation will be z ↦ ‖z‖ z on a compact support. -/
namespace KiwiLean.S0005
open MeasureTheory BoundedContinuousFunction
set_option autoImplicit false

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : E →ᵇ ℂ}

private def Agree (μ ν : Measure E) (X f : E →ᵇ ℂ) :=
  ∀ p q : ℕ, ∫ x, f x * (X x)^p * (star (X x))^q ∂μ =
    ∫ x, f x * (X x)^p * (star (X x))^q ∂ν

private theorem Agree.add {f g : E →ᵇ ℂ} (hf : Agree μ ν X f) (hg : Agree μ ν X g) :
    Agree μ ν X (f+g) := by
  intro p q
  have I (ρ : Measure E) [IsFiniteMeasure ρ] (u : E →ᵇ ℂ) :
      Integrable (fun x => u x * (X x)^p * (star (X x))^q) ρ := by
    convert (u * X^p * (star X)^q).integrable ρ using 1
    funext x
    simp only [mul_apply,BoundedContinuousFunction.pow_apply,star_apply]
  simp only [BoundedContinuousFunction.add_apply,add_mul]
  rw [integral_add (I μ f) (I μ g),integral_add (I ν f) (I ν g),hf p q,hg p q]

omit [BorelSpace E] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem Agree.scale {f : E →ᵇ ℂ} (hf : Agree μ ν X f)
    {G : E →ᵇ ℂ} (z : ℂ) (h : ∀ x, G x = z) : Agree μ ν X (G*f) := by
  intro p q
  simp only [mul_apply,h,mul_assoc]
  rw [integral_const_mul,integral_const_mul]
  simpa only [mul_assoc] using congrArg (z * ·) (hf p q)

private theorem extends_to_algebra {g : E →ᵇ ℂ} (hg : g ∈ StarAlgebra.adjoin ℂ ({X} : Set (E →ᵇ ℂ))) :
    ∀ f, Agree μ ν X f → Agree μ ν X (g*f) ∧ Agree μ ν X (star g*f) := by
  induction hg using StarAlgebra.adjoin_induction with
  | mem u hu =>
    obtain rfl : u = X := hu
    intro f h
    constructor
    · intro p q
      convert h (p+1) q using 1 <;> apply integral_congr_ae <;> filter_upwards with x <;>
        simp only [mul_apply,pow_succ] <;> ring
    intro p q
    convert h p (q+1) using 1 <;> apply integral_congr_ae <;> filter_upwards with x <;>
      simp only [mul_apply,star_apply,pow_succ] <;> ring
  | algebraMap r =>
    intro f h
    exact ⟨h.scale r (fun _ => rfl),h.scale (star r) (fun _ => rfl)⟩
  | add x y _ _ l r =>
    intro f h
    rw [add_mul,star_add,add_mul]
    exact ⟨(l f h).1.add (r f h).1,(l f h).2.add (r f h).2⟩
  | mul x y _ _ l r =>
    intro f h
    rw [mul_assoc,star_mul,mul_assoc]
    exact ⟨(l _ (r f h).1).1,(r _ (l f h).2).2⟩
  | star x _ ih =>
    intro f h
    rw [star_star]
    exact (ih f h).symm

theorem measure_eq_of_monomials [PolishSpace E]
    (inj : Function.Injective X)
    (h : ∀ p q : ℕ, ∫ x, X x ^ p * star (X x) ^ q ∂μ =
      ∫ x, X x ^ p * star (X x) ^ q ∂ν) : μ = ν := by
  let A := StarAlgebra.adjoin ℂ ({X} : Set (E →ᵇ ℂ))
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A)
  · intro x y ne
    use X
    simp only [StarSubalgebra.coe_toSubalgebra,StarSubalgebra.coe_map,Set.mem_image,
      SetLike.mem_coe,exists_exists_and_eq_and,ne_eq]
    exact ⟨⟨X,StarAlgebra.subset_adjoin _ _ (Set.mem_singleton X),rfl⟩,fun h => ne (inj h)⟩
  intro g hg
  have one : Agree μ ν X 1 := by simpa [Agree] using h
  have b := (extends_to_algebra hg _ one).1
  simpa using b 0 0

#print axioms measure_eq_of_monomials
end KiwiLean.S0005
