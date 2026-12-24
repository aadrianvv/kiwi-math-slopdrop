module

public import KiwiLean.R420.Column
public import KiwiLean.P26a.CanonicalQuotient

public section

/-! # Rescaling descends to the generic Artinian reduction -/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V F K A : Type*} [Field F] [Field K] [CommRing A] [Algebra K A]

/-- A degree-preserving derivation varying l in direction u. The
derivation need only be additive over the prime field. -/
@[expose] def CanVary (U : Submodule K A) (l u : A) :=
  ∃ D : A →+ A, D l = u ∧ (∀ a b, D (a*b) = D a*b + a*D b) ∧
    ∀ n : ℕ, ∀ a ∈ U ^ n, D a ∈ U ^ n

/-- The available directions suffice to test annihilation by U. -/
@[expose] def FullVariation (U : Submodule K A) (l : A) :=
  ∀ a : A, (∀ u, CanVary U l u → u*a = 0) → ∀ u ∈ U, u*a = 0

variable [Fintype V] {d : ℕ} (Δ : Complex V) (θ : Fin d → V → K)

theorem descend_direction [Algebra F K] [DecidableEq V] (i : V) (D : Derivation F K K)
    (fixed : ∀ j, Column.delta D i (form (θ j)) = 0) :
    CanVary (linear Δ θ) (∑ j, vertex Δ θ j) (vertex Δ θ i) := by
  let ψ := Canonical.project Δ θ
  have sur : Function.Surjective ψ := Ideal.Quotient.mkₐ_surjective _ _
  let f (a : Canonical.Ring Δ θ) := ψ (Column.delta D i (sur a).choose)
  have on_proj (p : MvPolynomial V K) : f (ψ p) = ψ (Column.delta D i p) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply Column.preserves D i Δ fixed
    exact Ideal.Quotient.eq.mp (sur (ψ p)).choose_spec
  let g : Canonical.Ring Δ θ →+ Canonical.Ring Δ θ := {
    toFun := f
    map_zero' := by simpa using on_proj 0
    map_add' := by
      intro a b
      obtain ⟨p,rfl⟩ := sur a
      obtain ⟨q,rfl⟩ := sur b
      rw [← map_add,on_proj,on_proj,on_proj,map_add,map_add] }
  have eq (p : MvPolynomial V K) : g (ψ p) = ψ (Column.delta D i p) := on_proj p
  refine ⟨g,?_,?_,?_⟩
  · change g (∑ j, ψ (X j)) = ψ (X i)
    simp only [map_sum,eq,Column.on_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      rw [ite_eq_right (Ne.symm h),map_zero]
    · simp
  · intro a b
    obtain ⟨p,rfl⟩ := sur a
    obtain ⟨q,rfl⟩ := sur b
    rw [← map_mul,eq,eq,eq,Column.leibniz,map_add,map_mul,map_mul]
  intro n
  rw [← component]
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,Column.homogeneous D i hp,(eq p).symm⟩

theorem generic_variation (d : ℕ) (F : Type*) [Field F] :
    FullVariation (linear Δ (parameters d V F)) (∑ j, vertex Δ (parameters d V F) j) := by
  classical
  intro a test u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨D,fixed⟩ := Column.generic d F i
    exact test _ (descend_direction _ _ i D fixed)
  | zero => rw [zero_mul]
  | add x y _ _ hx hy => rw [add_mul,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_mul_assoc,hx,smul_zero]

#print axioms generic_variation
end KiwiLean.R420
