import SingleDirection
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
namespace KiwiLean.P3a
open scoped BigOperators

/-- Clearing the factor along the distinguished lattice direction is
algebraic: after projecting to the quotient lattice it becomes the total
number of monomials times the identity monomial. Every coefficient in
the projected nonnegative sum is therefore divisible by that total. -/
theorem coset_constant_of_unit_projection {ι A Q : Type*} [Fintype ι] [Monoid A] [Monoid Q]
    (π : A →* Q) (v : ι→A) (L K : MonoidAlgebra ℤ A)
    (hfactor : (∑ i, MonoidAlgebra.single (v i) (1:ℤ))=L*K)
    (hL : MonoidAlgebra.mapDomainRingHom ℤ π L =
      MonoidAlgebra.single (1:Q) (Fintype.card ι : ℤ)) :
    ∀ i j, π (v i)=π (v j) := by
  classical
  let f := MonoidAlgebra.mapDomainRingHom ℤ π
  have H := congrArg f hfactor
  have Eq : (∑ i, MonoidAlgebra.single (π (v i)) (1:ℤ)) =
      MonoidAlgebra.single (1:Q) (Fintype.card ι : ℤ) * f K := by
    simpa only [map_sum,map_mul,f,MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapDomainRingHom_apply,hL] using H
  apply coset_constant_of_full_divisibility (fun i=>π (v i))
  intro q
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(f K).coeff q,?_⟩
  have E := congrArg (fun x : MonoidAlgebra ℤ Q=>x.coeff q) Eq
  simp only [MonoidAlgebra.coeff_sum,MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single_one_mul] at E
  rw [←E,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,←Finset.sum_filter]
  simp [eq_comm]

theorem mapDomain_eq_scalar_of_support {A Q : Type*} [Monoid A] [Monoid Q]
    (π : A →* Q) (L : MonoidAlgebra ℤ A)
    (hL : ∀ a ∈ L.coeff.support, π a=1) :
    MonoidAlgebra.mapDomainRingHom ℤ π L =
      MonoidAlgebra.single (1:Q) (∑ a ∈ L.coeff.support, L.coeff a) := by
  classical
  conv_lhs => rw [←MonoidAlgebra.sum_coeff_single L]
  simp only [Finsupp.sum, map_sum, MonoidAlgebra.mapDomainRingHom_apply,MonoidAlgebra.mapDomain_single]
  calc
    _ = ∑ a ∈ L.coeff.support, MonoidAlgebra.single (1:Q) (L.coeff a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hL a ha]
    _ = _ := (map_sum (MonoidAlgebra.singleAddHom (1:Q)) (fun a=>L.coeff a) L.coeff.support).symm

/-- The factor containing all the nonunit-at-one denominator factors may
be read in the Laurent group ring; no division by a primitive direction
or any rational-plane hypotheses are needed in this final step. -/
theorem valuation_powers_of_single_direction_factor {ι σ : Type*} [Fintype ι] [Nonempty ι]
    (v : ι→σ→ℤ) (u : σ→ℤ)
    (hu : ∀ s, 0≤u s) (hv : ∀ i s, 0≤v i s) (hgcd : ∀ s, ∃ i,v i s=0)
    (L K : MonoidAlgebra ℤ (Multiplicative (σ→ℤ)))
    (hf : (∑ i, MonoidAlgebra.single (Multiplicative.ofAdd (v i)) (1:ℤ))=L*K)
    (hl : ∀ a∈L.coeff.support, Multiplicative.toAdd a∈AddSubgroup.zmultiples u)
    (hmass : (∑ a∈L.coeff.support,L.coeff a)=(Fintype.card ι:ℤ)) :
    ∃ (i0 : ι) (k : ι→ℕ), k i0=0 ∧ ∀ i s,v i s=(k i:ℤ)*u s := by
  classical
  let U := AddSubgroup.zmultiples u
  let f := QuotientAddGroup.mk' U
  let π : Multiplicative (σ→ℤ) →* Multiplicative ((σ→ℤ) ⧸ U) :=
    { toFun := fun a=>Multiplicative.ofAdd (f (Multiplicative.toAdd a))
      map_one' := map_zero f
      map_mul' := fun a b=>map_add f (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  have hs (a : Multiplicative (σ→ℤ)) (ha : a∈L.coeff.support) : π a=1 := by
    change f (Multiplicative.toAdd a)=0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hl a ha)
  have he := mapDomain_eq_scalar_of_support π L hs
  rw [hmass] at he
  have hc := coset_constant_of_unit_projection π (fun i=>Multiplicative.ofAdd (v i)) L K hf he
  let j : ι := Classical.choice inferInstance
  have deg (i : ι) : ∃ t : ℤ,t • u=v i-v j := by
    have e : (v i : (σ→ℤ) ⧸ U)=v j := hc i j
    exact AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
  choose t ht using deg
  refine affine_valuations_are_forward_powers v u (v j) t hu hv hgcd ?_
  intro i s
  have eq := congrFun (ht i) s
  simp only [Pi.smul_apply,zsmul_eq_mul,Pi.sub_apply] at eq
  change t i * u s = v i s - v j s at eq
  omega

#print axioms coset_constant_of_unit_projection
#print axioms valuation_powers_of_single_direction_factor
end KiwiLean.P3a
