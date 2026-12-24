import MannMonomialCollision
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem monomialSlice_coefficient_of_injOn {σ K : Type*} [Fintype σ] [CommRing K]
    (w : σ→ℕ) (V : MvPolynomial σ K) (hV : Set.InjOn (splineDegree w) ↑V.support)
    (a : σ→₀ℕ) (ha : a∈V.support) :
    (monomialSlice w V).coeff (splineDegree w a)=V.coeff a := by
  classical
  rw [monomialSlice_as_sum,finsetSum_coeff,Finset.sum_eq_single a]
  · simp
  · intro b hb hne
    have H : splineDegree w b≠splineDegree w a := fun h => hne (hV hb ha h)
    rw [coeff_monomial,ite_eq_right H]
  · exact fun h => (h ha).elim

theorem monomialSlice_support_card_le {σ K : Type*} [Fintype σ] [CommRing K]
    (w : σ→ℕ) (V : MvPolynomial σ K) :
    (monomialSlice w V).support.card≤V.support.card := by
  classical
  have H : (monomialSlice w V).support ⊆ V.support.image (splineDegree w) := by
    intro n hn
    by_contra ht
    have h := mem_support_iff.mp hn
    rw [monomialSlice_as_sum,finsetSum_coeff] at h
    apply h
    refine Finset.sum_eq_zero fun a ha => ?_
    have H : splineDegree w a≠n := fun he => ht (Finset.mem_image.mpr ⟨a,ha,he⟩)
    rw [coeff_monomial,ite_eq_right H]
  exact (Finset.card_le_card H).trans Finset.card_image_le

theorem splineDegree_option (n B N : ℕ) (a : Option (Fin n)→₀ℕ) :
    splineDegree (fun i : Option (Fin n) => i.elim N (fun j => B^j.val)) a =
      N*a none+radixExponent n B (fun i => a (some i)) := by
  unfold splineDegree radixExponent
  rw [Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,mul_comm (B^_)]

theorem option_monomialSlice_degree_growth {K : Type*} [Field K]
    (n B N : ℕ) (hB : 0<B) (hN : 0<N)
    (V : MvPolynomial (Option (Fin n)) K)
    (hLow : ∀ a∈V.support,∀ i,a (some i)<B)
    (hHigh : ∀ a∈V.support, radixExponent n B (fun i => a (some i))<N)
    (a : Option (Fin n)→₀ℕ) (ha : a∈V.support) (ha0 : 0<a none) :
    N≤(monomialSlice (fun i : Option (Fin n) => i.elim N (fun j => B^j.val)) V).natDegree := by
  let w (i : Option (Fin n)) : ℕ := i.elim N (fun j => B^j.val)
  have HI : Set.InjOn (splineDegree w) ↑V.support := by
    intro a ha b hb he
    have ha' : a ∈ V.support := ha
    have hb' : b ∈ V.support := hb
    have Ha := hHigh a ha'
    have Hb := hHigh b hb'
    dsimp only [w] at he
    rw [splineDegree_option,splineDegree_option] at he
    have Hm (x y : ℕ) (hy : y<N) : (N*x+y)%N=y := by
      rw [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hy]
    have H := congrArg (fun x : ℕ => x % N) he
    rw [Hm _ _ Ha,Hm _ _ Hb] at H
    have H' := radixExponent_injective_bounded n B hB _ _ (hLow a ha') (hLow b hb') H
    rw [H] at he
    have H'' := Nat.eq_of_mul_eq_mul_left hN (Nat.add_right_cancel he)
    ext i
    cases i with
    | none => exact H''
    | some j => exact congrFun H' j
  have H := monomialSlice_coefficient_of_injOn w V HI a ha
  have hn := Polynomial.le_natDegree_of_ne_zero (show (monomialSlice w V).coeff (splineDegree w a)≠0 by
    rw [H]; exact MvPolynomial.mem_support_iff.mp ha)
  dsimp only [w] at hn
  rw [splineDegree_option] at hn
  exact (Nat.le_mul_of_pos_right _ ha0).trans ((Nat.le_add_right _ _).trans hn)

#print axioms option_monomialSlice_degree_growth
end KiwiLean.P3a
