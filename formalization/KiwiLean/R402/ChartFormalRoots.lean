module

public import KiwiLean.R402.LocalizedFormalChart
public import KiwiLean.R402.CoprimeFactorSpecialization
public import KiwiLean.R402.FormalSplitFactorization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section

/-!
# Actual common root labels and multiplicities for all formal directions

At a base where the chosen denominator is nonzero, take the
specialized roots of the supplied monic derivative-coprime factors.
Over an algebraically closed field they are a complete finite set
of simple roots. Bézout disjointness makes the labels jointly
distinct across factors. The same labels apply to every formal
line centered there; the actual root lifts give the prescribed
powered factorization and the exact original multiplicities.

This is an algebraic per-direction statement under supplied local
factorization and coprimality, not analytic root labeling or a
differential-rank theorem.
-/

namespace KiwiLean.R402.ChartFormalRoots

open scoped BigOperators
open Polynomial
open R402.GrassmannianSquareZero R402.LocalizedFormalChart R402.CoprimeFactorSpecialization
open R402.FormalRootMotion R402.FormalSplitFactorization

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] {J : Type*} [Fintype J]
variable {q : ChartRing (K:=K)} {base : Chart → K}

def factorAtBase (opened : MvPolynomial.eval base q ≠ 0)
    (f : Polynomial (Localization.Away q)) : Polynomial K :=
  f.map (specializeAt base opened)

def rootsFinset (f : Polynomial K) : Finset K :=
  @Multiset.toFinset K (Classical.decEq K) f.roots

abbrev Label (opened : MvPolynomial.eval base q ≠ 0)
    (f : J → Polynomial (Localization.Away q)) :=
  Σ j, ↥(rootsFinset (factorAtBase opened (f j)))

def liftedRoot (opened : MvPolynomial.eval base q ≠ 0)
    (f : J → Polynomial (Localization.Away q)) (A : Chart → K) (i : Label opened f) : PowerSeries K :=
  formalRoot ((f i.1).map (formalAt base A opened)) i.2.val

/-- For each formal direction, the entire actual polynomial splits
with the same labelled closed-fiber roots and exactly the supplied
multiplicities. -/
theorem chart_powered_formal_labels (opened : MvPolynomial.eval base q ≠ 0)
    (p : Polynomial (Localization.Away q)) (f : J → Polynomial (Localization.Away q)) (m : J → ℕ)
    (factors : p = ∏ j, f j ^ m j)
    (monic : ∀ j, (f j).Monic)
    (simple : ∀ j, IsCoprime (f j) (f j).derivative)
    (disjoint : ∀ i j, i≠j → IsCoprime (f i) (f j)) (A : Chart → K) :
    (p.map (formalAt base A opened) =
      ∏ i : Label opened f, (X-C (liftedRoot opened f A i)) ^ m i.1) ∧
    (∀ i : Label opened f, PowerSeries.constantCoeff (liftedRoot opened f A i) = i.2.val) ∧
    (∀ i : Label opened f, rootMultiplicity (liftedRoot opened f A i) (p.map (formalAt base A opened)) = m i.1) := by
  classical
  let F := factorAtBase opened ∘ f
  let I : J → Type _ := fun j => ↥(rootsFinset (F j))
  let center (j : J) (u : I j) : K := u.val
  let Amap := formalAt base A opened
  let G := fun j => (f j).map Amap
  have specialization := specialize_coprime_factors (specializeAt base opened) f simple disjoint
  have sep (j : J) : (F j).Separable := specialization.1 j
  have localMonic (j : J) : (F j).Monic := (monic j).map _
  have centers (j : J) (i : I j) : (F j).eval (center j i) = 0 :=
    (Polynomial.mem_roots (localMonic j).ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  have jointlyDistinct : Function.Injective (fun i : Σ j, I j => center i.1 i.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    change center i a = center j b at same
    by_cases eq : i=j
    · subst j
      have parts : a=b := Subtype.ext same
      rw [parts]
    · exfalso
      obtain ⟨u,v,certificate⟩ := specialization.2 i j eq
      have equality := congrArg (Polynomial.eval (center i a)) certificate
      change (u*(F i)+v*(F j)).eval (center i a) = (1 : Polynomial K).eval (center i a) at equality
      rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
        centers i a,same,centers j b,mul_zero,mul_zero,add_zero,Polynomial.eval_one] at equality
      exact zero_ne_one equality
  have exactBase (j : J) : (G j).map (PowerSeries.constantCoeff (R:=K)) = F j :=
    formal_polynomial_specialization base A opened (f j)
  have degree (j : J) : ((G j).map (PowerSeries.constantCoeff (R:=K))).natDegree = Fintype.card (I j) := by
    change ((G j).map (PowerSeries.constantCoeff (R:=K))).natDegree = Fintype.card ↥(rootsFinset (F j))
    rw [Fintype.card_coe,exactBase]
    unfold rootsFinset
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (sep j)),IsAlgClosed.card_roots_eq_natDegree]
  have root (j) (i : I j) : ((G j).map (PowerSeries.constantCoeff (R:=K))).eval (center j i) = 0 := by
    rw [exactBase]
    exact centers j i
  have derivative (j) (i : I j) : baseSlope (G j) (center j i) ≠ 0 := by
    rw [baseSlope,exactBase]
    exact (sep j).eval₂_derivative_ne_zero (RingHom.id K) (centers j i)
  exact powered_formal_roots (p.map Amap) G m
    (formal_polynomial_factorization base A opened p f m factors) (fun j => (monic j).map _)
    center jointlyDistinct degree root derivative

end

end KiwiLean.R402.ChartFormalRoots
