module

public import KiwiLean.P26a.Cartier
public import KiwiLean.P26a.StarIdeal

public section

/-!
# Multiplication by the parameter product

On a parameter multiple the product introduces two copies of that
parameter. On a nonface the support is still a nonface after halving
even exponents. Thus multiplying by the parameter product before
reading the even coefficients gives a functional on the quotient.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Cartier

open MvPolynomial

variable {V K : Type*} [Field K] (D : MvPolynomial V K →ₗ[K] K)

theorem read_nonface {Δ : Complex V} (ann : ∀ p ∈ Δ.ideal K, D p = 0)
    {p : MvPolynomial V K} (hp : p ∈ Δ.ideal K) : read D p = 0 := by
  classical
  rw [← Stars.ideal_empty] at hp ann
  rw [p.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [read_monomial]
  suffices weight D m = 0 by rw [this,mul_zero]
  by_cases h : ∃ a : V →₀ ℕ, m = a+a
  · obtain ⟨a,rfl⟩ := h
    have bad : ¬ Δ.face (∅ ∪ a.support) := by
      intro hf
      apply mem_support_iff.mp hm
      exact hp _ (by rwa [Finsupp.support_add_eq_union,Finset.union_idempotent])
    have mem : monomial a 1 ∈ Stars.ideal Δ K ∅ := by
      intro n hn
      rw [coeff_monomial,ite_eq_right (show a ≠ n from fun eq => bad (eq.symm ▸ hn))]
    rw [weight_even,ann _ mem,sq,zero_mul]
  · exact weight_odd D h

variable [CharP K 2]

theorem read_relation {p : MvPolynomial V K} (ann : ∀ q, D (p*q) = 0)
    (q : MvPolynomial V K) : read D (p ^ 2 * q) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr => rw [mul_add,map_add,hq,hr,add_zero]
  | monomial m c =>
    have scale : monomial m c = c • monomial m 1 := by rw [smul_monomial,smul_eq_mul,mul_one]
    rw [scale,mul_smul_comm,map_smul,read_product]
    by_cases h : ∃ a : V →₀ ℕ, m = a+a
    · obtain ⟨a,rfl⟩ := h
      rw [weight_even,LinearMap.comp_apply, show (LinearMap.mul K _ p) (monomial a 1) =
        p * monomial a 1 from rfl, ann,sq,zero_mul,smul_zero]
    · rw [weight_odd _ h,smul_zero]

variable [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → K}

theorem read_reduced (ann : ∀ p ∈ Δ.reduced θ, D p = 0)
    {p : MvPolynomial V K} (hp : p ∈ Δ.reduced θ) :
    read D ((∏ i, form (θ i)) * p) = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
  have zero : read D ((∏ i, form (θ i)) * a) = 0 :=
    read_nonface D (Δ := Δ) (fun x hx => ann x (Submodule.mem_sup_left hx))
      ((Δ.ideal K).mul_mem_left _ ha)
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial V K)).mp hb
  rw [mul_add,map_add,zero,zero_add,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_prod_erase _ _ hi,smul_eq_mul,
    show ∀ a b x : MvPolynomial V K, a*b*(x*a) = a^2*(b*x) from fun a b x => by ring]
  apply read_relation
  intro q
  exact ann _ ((Δ.reduced θ).mul_mem_right q
    (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))))

#print axioms read_reduced

end KiwiLean.P26a.FaceRing.Cartier
