module

public import KiwiLean.P26a.CartierIdeal

public section

/-!
# Differentiating a product of generic linear parameters

Call a linear functional constant for a derivation if its value on
each monomial is killed by that derivation. Multiplying the input by
a polynomial with constant coefficients preserves this condition.
In characteristic two all squares and the coefficients of the Cartier
functional are constant, so a derivative can pick out just one vertex
in a single parameter row.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Cartier

noncomputable section

open MvPolynomial

variable {V F K : Type*} [Field F] [Field K] [Algebra F K] (d : Derivation F K K)

abbrev Functional (V K : Type*) [Field K] := MvPolynomial V K →ₗ[K] K

@[expose] def Constant (f : Functional V K) : Prop :=
  ∀ m : V →₀ ℕ, d (f (monomial m 1)) = 0

@[expose] def shift (f : Functional V K) (p : MvPolynomial V K) : Functional V K :=
  f.comp (LinearMap.mul K _ p)

theorem shift_apply (f : Functional V K) (p q : MvPolynomial V K) :
    shift f p q = f (p*q) := rfl

@[expose] def Fixed (p : MvPolynomial V K) : Prop :=
  ∀ f : Functional V K, Constant d f → Constant d (shift f p)

variable {d} {p q : MvPolynomial V K} {f : Functional V K}

theorem Fixed.apply (hp : Fixed d p) (hf : Constant d f) : d (f p) = 0 := by
  have h := hp f hf 0
  rwa [shift_apply,monomial_zero',map_one,mul_one] at h

theorem Fixed.of_monomial (m : V →₀ ℕ) {c : K} (hc : d c = 0) : Fixed d (monomial m c) := by
  intro f hf n
  have scale : monomial (m+n) c = c • monomial (m+n) 1 := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [shift_apply,monomial_mul_monomial,mul_one,scale,map_smul,smul_eq_mul,d.leibniz,hc,hf,
    smul_zero,smul_zero,zero_add]

theorem fixed_X (d : Derivation F K K) (v : V) : Fixed d (X v) :=
  Fixed.of_monomial _ d.map_one_eq_zero

theorem Fixed.mul (hp : Fixed d p) (hq : Fixed d q) : Fixed d (p*q) := by
  intro f hf m
  rw [shift_apply,mul_assoc]
  exact hq _ (hp f hf) m

theorem Fixed.add (hp : Fixed d p) (hq : Fixed d q) : Fixed d (p+q) := by
  intro f hf m
  rw [shift_apply,add_mul,map_add,map_add]
  exact add_eq_zero_iff_eq_neg.mpr ((hp f hf m).trans (by rw [← shift_apply,hq _ hf m,neg_zero]))

theorem fixed_sum {ι : Type*} {s : Finset ι} {g : ι → MvPolynomial V K}
    (h : ∀ i ∈ s, Fixed d (g i)) : Fixed d (∑ i ∈ s, g i) := by
  intro f hf m
  rw [shift_apply,Finset.sum_mul,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi f hf m

theorem fixed_prod {ι : Type*} {s : Finset ι} {g : ι → MvPolynomial V K}
    (h : ∀ i ∈ s, Fixed d (g i)) : Fixed d (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro f hf m
    rw [shift_apply,one_mul,hf]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fixed_form [Fintype V] {x : V → K} (h : ∀ v, d (x v) = 0) : Fixed d (form x) := by
  apply fixed_sum
  intro v _
  rw [← C_mul']
  exact (Fixed.of_monomial _ (h v)).mul (fixed_X d v)

theorem pick [Fintype V] (hf : Constant d f) (hp : Fixed d p)
    {x : V → K} {v : V} (hv : d (x v) = 1) (hz : ∀ w, w ≠ v → d (x w) = 0) :
    d (f (form x * p)) = f (X v * p) := by
  classical
  rw [form,Finset.sum_mul,map_sum,map_sum,Finset.sum_eq_single v]
  · rw [smul_mul_assoc,map_smul,smul_eq_mul,d.leibniz,hv,((fixed_X d v).mul hp).apply hf,
      smul_zero,zero_add,smul_eq_mul,mul_one]
  · intro w _ ne
    rw [smul_mul_assoc,map_smul,smul_eq_mul,d.leibniz,hz w ne,((fixed_X d w).mul hp).apply hf,
      smul_zero,smul_zero,add_zero]
  · simp

variable [CharP K 2]

theorem square_zero (d : Derivation F K K) (x : K) : d (x^2) = 0 := by
  rw [sq,d.leibniz,CharTwo.add_self_eq_zero]

theorem constant_read (d : Derivation F K K) (D : Functional V K) : Constant d (read D) := by
  intro m
  rw [read_monomial,one_mul,weight]
  split
  · exact square_zero _ _
  · exact map_zero _

theorem fixed_square (d : Derivation F K K) (p : MvPolynomial V K) : Fixed d (p^2) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [sq,monomial_mul_monomial,← sq]
    exact Fixed.of_monomial _ (square_zero d c)
  | add p q hp hq => rw [CharTwo.add_sq]; exact hp.add hq

#print axioms pick
#print axioms fixed_square

end

end KiwiLean.P26a.FaceRing.Cartier
