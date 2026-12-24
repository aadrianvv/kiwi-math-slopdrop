module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualQuadraticGlobal

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial
open scoped Classical BigOperators Polynomial

noncomputable def filteredRoots {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (q : I) : ℝ[X] :=
  ∏ i, if b i = true ∨ i=q then 1 else 1+C (x i)*X

noncomputable def allQuotientRoots {I : Type*} [Fintype I] (b : I → Bool) (x : I → ℝ) : ℝ[X] :=
  ∏ i, if b i then 1 else 1+C (x i)*X

theorem filteredRoots_insert_omit_old {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ) (q : Fin n)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    filteredRoots B w (k.succAbove q) =
      (if B k then 1 else 1+C (w k)*X)*filteredRoots b x q := by
  unfold filteredRoots
  rw [Fin.prod_univ_succAbove _ k]
  have hk : k ≠ k.succAbove q := (Fin.succAbove_ne k q).symm
  simp only [hb,hx,Fin.succAbove_right_injective.eq_iff,hk,or_false]

theorem filteredRoots_insert_omit_mark {n : ℕ} (k : Fin (n+1)) (B : Fin (n+1) → Bool)
    (w : Fin (n+1) → ℝ) (b : Fin n → Bool) (x : Fin n → ℝ)
    (hb : ∀ i, B (k.succAbove i) = b i) (hx : ∀ i, w (k.succAbove i) = x i) :
    filteredRoots B w k = allQuotientRoots b x := by
  unfold filteredRoots allQuotientRoots
  rw [Fin.prod_univ_succAbove _ k]
  simp only [hb,hx,or_true,ite_true,one_mul,Fin.succAbove_ne,or_false]

theorem filteredRoots_remove_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (p q : I) (hp : b p=false) :
    filteredRoots b x q =
      (if p=q then 1 else 1+C (x p)*X)*filteredRoots (addBasisAt b p) x q := by
  let f (i : I) : ℝ[X] := if b i = true ∨ i=q then 1 else 1+C (x i)*X
  let g (i : I) : ℝ[X] := if addBasisAt b p i = true ∨ i=q then 1 else 1+C (x i)*X
  change (∏ i,f i) = _*(∏ i,g i)
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p),
    ←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ p)]
  have H : (∏ i ∈ Finset.univ.erase p,f i) = ∏ i ∈ Finset.univ.erase p,g i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f,g,addBasisAt,(Finset.mem_erase.mp hi).1]
  rw [H]
  simp [f,g,addBasisAt,hp]

theorem allQuotientRoots_eq_filtered_times_last {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (q : I) :
    allQuotientRoots b x =
      (if b q then 1 else 1+C (x q)*X)*filteredRoots b x q := by
  let f (i : I) : ℝ[X] := if b i then 1 else 1+C (x i)*X
  let g (i : I) : ℝ[X] := if b i=true ∨ i=q then 1 else 1+C (x i)*X
  change (∏ i,f i) = _*(∏ i,g i)
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ q),
    ←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ q)]
  have H : (∏ i ∈ Finset.univ.erase q,f i) = ∏ i ∈ Finset.univ.erase q,g i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f,g,(Finset.mem_erase.mp hi).1]
  rw [H]
  simp [f,g]

theorem filtered_linear_mult_coeff_two (P : ℝ[X]) (a : ℝ) :
    ((1+C a*X)*P).coeff 2 = P.coeff 2+a*P.coeff 1 := by
  rw [add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul]

#print axioms filteredRoots_remove_basis
#print axioms filtered_linear_mult_coeff_two
end KiwiLean.Speyer

namespace KiwiLean.Speyer
open Polynomial
open scoped Classical BigOperators Polynomial

theorem cubic_local_difference_algebra (P a b t q₁ q₂ d : ℝ) :
    P*a*(q₂+t*q₁)/d - P*(a-t*b)*q₂/d - (t*P)*b*(q₂+t*q₁)/d =
      (t*P)*(a-t*b)*q₁/d := by ring

#print axioms cubic_local_difference_algebra
end KiwiLean.Speyer
