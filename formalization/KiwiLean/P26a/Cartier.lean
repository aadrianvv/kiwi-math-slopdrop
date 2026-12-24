module

public import KiwiLean.P26a.FaceReduction

public section

/-!
# Detecting squares in characteristic two

Given any functional D, define a linear functional by reading only the
even monomials, halving their exponents, applying D and squaring its
value. A square factor in the input can then be moved through the
halving operation. The coefficients of the new functional are squares.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Cartier

noncomputable section

open MvPolynomial

variable {V K : Type*} [Field K] (D : MvPolynomial V K →ₗ[K] K)

open Classical in
@[expose] def weight (m : V →₀ ℕ) : K :=
  if h : ∃ a : V →₀ ℕ, m = a+a then (D (monomial h.choose 1)) ^ 2 else 0

@[expose] def read : MvPolynomial V K →ₗ[K] K :=
  (basisMonomials V K).constr K (weight D)

theorem read_monomial (m : V →₀ ℕ) (c : K) :
    read D (monomial m c) = c * weight D m := by
  have eq := (basisMonomials V K).constr_basis K (weight D) m
  rw [coe_basisMonomials] at eq
  have scale : monomial m c = c • monomial m 1 := by rw [smul_monomial,smul_eq_mul,mul_one]
  rw [read,scale,map_smul,eq,smul_eq_mul]

theorem weight_even (m : V →₀ ℕ) : weight D (m+m) = (D (monomial m 1)) ^ 2 := by
  have even : ∃ a : V →₀ ℕ, m+m = a+a := ⟨m,rfl⟩
  have eq : even.choose = m := by
    ext v
    have e := DFunLike.congr_fun even.choose_spec v
    simp only [Finsupp.add_apply] at e
    omega
  rw [weight,dite_eq_left even,eq]

theorem weight_odd {m : V →₀ ℕ} (h : ¬∃ a : V →₀ ℕ, m = a+a) :
    weight D m = 0 := by rw [weight,dite_eq_right h]

variable [CharP K 2]

theorem read_square (p : MvPolynomial V K) : read D (p ^ 2) = D p ^ 2 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [CharTwo.add_sq,map_add,hp,hq,map_add,CharTwo.add_sq]
  | monomial m c =>
    have scale : monomial m c = c • monomial m 1 := by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [sq,monomial_mul_monomial,read_monomial,weight_even,scale,map_smul,smul_eq_mul,mul_pow,sq c]

theorem read_odd (p : MvPolynomial V K) {m : V →₀ ℕ} (h : ¬∃ a : V →₀ ℕ, m = a+a) :
    read D (p ^ 2 * monomial m 1) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [CharTwo.add_sq,add_mul,map_add,hp,hq,add_zero]
  | monomial n c =>
    rw [sq,monomial_mul_monomial,monomial_mul_monomial,read_monomial,weight_odd,mul_zero]
    rintro ⟨a,ha⟩
    apply h
    refine ⟨a-n,?_⟩
    ext v
    have e := DFunLike.congr_fun ha v
    simp only [Finsupp.add_apply] at e
    rw [Finsupp.add_apply,Finsupp.tsub_apply]
    omega

theorem read_product (p : MvPolynomial V K) (m : V →₀ ℕ) :
    read D (p ^ 2 * monomial m 1) =
      weight (D.comp (LinearMap.mul K _ p)) m := by
  by_cases h : ∃ a : V →₀ ℕ, m = a+a
  · obtain ⟨a,rfl⟩ := h
    rw [weight_even,LinearMap.comp_apply]
    change _ = D (p * monomial a 1) ^ 2
    rw [← read_square,mul_pow,
      sq (monomial a _),monomial_mul_monomial,mul_one]
  · rw [read_odd D p h,weight_odd _ h]

theorem read_vertex (p : MvPolynomial V K) [Fintype V] (v : V) :
    read D (p ^ 2 * X v * ∑ w, X w) = D (p * X v) ^ 2 := by
  classical
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single v]
  · rw [mul_assoc,← sq,← mul_pow,read_square]
  · intro w _ ne
    rw [mul_assoc,X,X,monomial_mul_monomial,mul_one]
    apply read_odd
    rintro ⟨a,ha⟩
    have e := DFunLike.congr_fun ha w
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne ne,Finsupp.single_eq_same] at e
    omega
  · simp

#print axioms read_product
#print axioms read_vertex

end

end KiwiLean.P26a.FaceRing.Cartier
