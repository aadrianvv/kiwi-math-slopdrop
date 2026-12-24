module

public import KiwiLean.P26a.CartierDirections
public import KiwiLean.P26a.ParameterPivots

public section

/-!
# Five independent rows

Applying one partial derivative per parameter row replaces the five
linear forms by arbitrary variables. Choosing the first four variables
in equal pairs leaves the last vertex to pair with the sum of variables.
This detects every cubic multiple of the original quadratic.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Cartier

noncomputable section

open MvPolynomial PencilBridge Stars

variable {V F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K 2]
    [Fintype V] {θ : Fin 5 → V → K}

@[expose] def Directions (F : Type*) [Field F] [Algebra F K] (θ : Fin 5 → V → K) : Prop :=
  ∀ i v, ∃ d : Derivation F K K, d (θ i v) = 1 ∧
    (∀ w, w ≠ v → d (θ i w) = 0) ∧ (∀ j, j ≠ i → ∀ w, d (θ j w) = 0)

theorem generic_directions (F V : Type*) [Field F] : Directions F (generic F V) := by
  intro i v
  let L := FractionRing (MvPolynomial (Fin 5 × V) F)
  refine ⟨Fractions.extend L (pderiv (i,v)), ?_, ?_, ?_⟩
  · rw [generic,Fractions.extend_apply,pderiv_X_self,map_one]
  · intro w ne
    rw [generic,Fractions.extend_apply,pderiv_X_of_ne (by simp [ne]),map_zero]
  · intro j ne w
    rw [generic,Fractions.extend_apply,pderiv_X_of_ne (by simp [ne]),map_zero]

theorem pick_all (dirs : Directions F θ) (D : Functional V K) (a : Fin 5 → V)
    (s : Finset (Fin 5)) (p : MvPolynomial V K) (fixed : ∀ d : Derivation F K K, Fixed d p)
    (zero : read D ((∏ i ∈ s, form (θ i)) * p) = 0) :
    read D ((∏ i ∈ s, X (a i)) * p) = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simpa only [Finset.prod_empty] using zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_comm (X _),mul_assoc]
    apply ih (X (a i) * p) (fun d => (fixed_X d _).mul (fixed d))
    obtain ⟨d,hv,hz,other⟩ := dirs i (a i)
    have prod : Fixed d (∏ j ∈ s, form (θ j)) :=
      fixed_prod fun j hj => fixed_form (other j (fun e => hi (e ▸ hj)))
    rw [Finset.prod_insert hi,mul_assoc] at zero
    rw [← mul_assoc,mul_comm _ (X _),mul_assoc,
      ← pick (constant_read d D) (prod.mul (fixed d)) hv hz,zero,map_zero]

theorem triple_zero (dirs : Directions F θ) {Δ : Complex V} {q : MvPolynomial V K}
    (mem : q^2 * ∑ v, X v ∈ Δ.reduced θ) (a b c : V) :
    X c * (X b * (X a * q)) ∈ Δ.reduced θ := by
  by_contra bad
  obtain ⟨D,ne,ker⟩ := Submodule.exists_le_ker_of_notMem
    (K := K) (p := (Δ.reduced θ).restrictScalars K) bad
  have zero := read_reduced D (Δ := Δ) (θ := θ)
    (fun p hp => LinearMap.mem_ker.mp (ker hp)) mem
  have picked := pick_all dirs D ![a,a,b,b,c] Finset.univ _
    (fun d => (fixed_square d q).mul (fixed_sum (fun v _ => fixed_X d v))) zero
  have prod : (∏ i, (X (![a,a,b,b,c] i) : MvPolynomial V K)) =
      X a * (X a * (X b * (X b * X c))) := by simp [Fin.prod_univ_succ]
  rw [prod, show X a * (X a * (X b * (X b * X c))) * (q ^ 2 * ∑ v, X v) =
    (X b * (X a * q)) ^ 2 * X c * ∑ v, X v by ring, read_vertex,
    mul_comm _ (X c)] at picked
  exact ne (sq_eq_zero_iff.mp picked)

#print axioms generic_directions
#print axioms triple_zero

end

end KiwiLean.P26a.FaceRing.Cartier
