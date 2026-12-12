import ExactEulerSubquadratic
import EulerDisjointRaySeries

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

/-- Eventual positive-constant ordered representation counts force the exact
normalized Euler coefficients to live on finitely many constant-valued rays. -/
theorem normalized_counts_Euler_ray_series {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U : Polynomial ℤ)
      (S : Finset ℕ) (R : Finset ((S→ℕ) × (S→ℕ))) (Q : MvPolynomial S ℤ),
      U.coeff 0=1 ∧ characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧
      (∀ n, ¬n.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      (weightMvPolynomial S w : MvPowerSeries S ℤ)*
        eulerMvSeries S (integralEulerExponent (formalUnitOfSeries B hB))=Q ∧
      MvPolynomial.eval (fun _ => (1:ℤ)) Q= -1 ∧
      (∃ f : (S→ℕ)→ℝ, (∀ v, -((Fintype.card ι : ℝ)⁻¹)≤f v) ∧
        ∀ v, (∑ i,f (v-valuationVector S (w i))) = (polynomialOrthantTail v Q:ℝ)) ∧
      (let e := integralEulerExponent (formalUnitOfSeries B hB)
       eulerMvSeries S e =
          ∑ ray∈R,weightedEulerRay (Finsupp.equivFunOnFinite.symm ray.1)
            (Finsupp.equivFunOnFinite.symm ray.2) (e (valuationProduct S ray.1))) := by
  obtain ⟨B,hB,U,S,L,P,Q,hU,hAB,hS,hwS,hL,heS,heq,hW,hQ,hRad,⟨M,hM⟩,hs⟩ :=
    normalized_counts_Euler_subquadratic w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  let f (x : S→ℕ) := e (valuationProduct S x)
  have he (x : S→ℕ) : f x=MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm x) (eulerMvSeries S e) := by
    change e (valuationProduct S x)=e (valuationProduct S (Finsupp.equivFunOnFinite.symm x))
    have hx : (fun i => (Finsupp.equivFunOnFinite.symm x) i)=x :=
      Finsupp.equivFunOnFinite.apply_symm_apply x
    rw [←hx]
    rfl
  obtain ⟨R,hR,hr,hdisj⟩ := euler_binomial_support_is_disjoint_rays (eulerMvSeries S e) f he L hL P heq M (fun x => hM _) hs
  have hseries := Euler_eq_disjointRaySeries (eulerMvSeries S e) f he R hR hr hdisj
  exact ⟨B,hB,U,S,R,Q,hU,hAB,hS,hwS,heS,hW,hQ,hRad,hseries⟩

#print axioms normalized_counts_Euler_ray_series
end KiwiLean.P3a
