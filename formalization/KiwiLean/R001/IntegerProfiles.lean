import KiwiLean.R001.ExactIndices
import Mathlib.Algebra.Polynomial.Roots

/-! Integer-periodic coefficient profiles of the nonsymmetric realization.
A periodic polynomial presentation is uniquely determined by its evaluations
at positive integer dilations. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Polynomial
noncomputable section

/-- Rational fractional part of r*k/m, also for negative k. -/
def integerFacetFraction (m r : ℕ) (k : ℤ) : ℚ :=
  ((((r:ℤ)*k) % (m:ℤ) : ℤ):ℚ)/(m:ℚ)

theorem integerFacetFraction_nat (m r k : ℕ) :
    integerFacetFraction m r (k:ℤ) = facetFraction m r k := by
  unfold integerFacetFraction facetFraction
  rw [← Int.natCast_mul,← Int.natCast_emod,Int.cast_natCast]

private theorem lift_nat_period {A : Type*} {F : ℤ → A} {p : ℕ}
    (h : Function.Periodic F (p:ℤ)) : Function.Periodic (fun k : ℕ ↦ F (k:ℤ)) p := by
  intro k
  change F ((k+p:ℕ):ℤ) = F (k:ℤ)
  rw [Int.natCast_add,h]

/-- Equality of evaluated counts on every positive integer determines the
entire integer-periodic family, not just its individual evaluations. -/
theorem periodic_polynomials_unique (p : ℕ) (hp : 0 < p) (F G : ℤ → ℚ[X])
    (hF : Function.Periodic F (p:ℤ)) (hG : Function.Periodic G (p:ℤ))
    (h : ∀ k : ℕ, 0 < k → (F (k:ℤ)).eval (k:ℚ) = (G (k:ℤ)).eval (k:ℚ)) : F = G := by
  funext k
  let r := k % (p:ℤ)
  have he : r + (k/(p:ℤ)) • (p:ℤ) = k := by
    simpa [r] using Int.emod_add_ediv_mul k (p:ℤ)
  have Fk : F r = F k := he ▸ ((hF.zsmul (k/(p:ℤ))) r).symm
  have Gk : G r = G k := he ▸ ((hG.zsmul (k/(p:ℤ))) r).symm
  have hr : 0 ≤ r := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne')
  let a (n : ℕ) := r.toNat + (n+1)*p
  have ap (n : ℕ) : 0 < a n := by
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos n) hp)
  have ai : Function.Injective (fun n ↦ (a n:ℚ)) := by
    intro x y heq
    change (a x:ℚ) = (a y:ℚ) at heq
    have hh : a x = a y := by exact_mod_cast heq
    dsimp [a] at hh
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel hh))
  apply (F k).eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective ai).mono
  rintro _ ⟨n,rfl⟩
  have hcast : (a n:ℤ) = r + (n+1) • (p:ℤ) := by
    simp [a,Int.toNat_of_nonneg hr]
  have hfn : F (a n:ℤ) = F k := by rw [hcast,(hF.nsmul (n+1)) r,Fk]
  have hgn : G (a n:ℤ) = G k := by rw [hcast,(hG.nsmul (n+1)) r,Gk]
  exact hfn ▸ hgn ▸ h (a n) (ap n)

/-- An all-integer periodic polynomial family is the normalized presentation
of the positive-dilation lattice count. -/
def EhrhartPresentation {J : Type*} [Fintype J] (K : Set (J → ℝ)) (p : ℕ) (E : ℤ → ℚ[X]) : Prop :=
  Function.Periodic E (p:ℤ) ∧ ∀ k : ℕ, 0 < k →
    (E (k:ℤ)).eval (k:ℚ) = (dilatedLattice k K).ncard

/-- The nonsymmetric existence result in integer-periodic coefficient form.
The centered coefficient at any integer argument, including a negative
representative, is exactly the prescribed scaled fluctuation. -/
theorem integer_convex_prescription_mode (b : Bool) (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (htop : m (d+1) = 1)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : ℕ → ℤ → ℚ) (hperiod : ∀ j, Function.Periodic (target j) (m j:ℤ))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Finset.Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k : ℤ, target d k = -∑ r ∈ Finset.Ico 1 (m d), c r * integerFacetFraction (m d) r k)
    (hactive : ((Finset.Ico 1 (m d)).filter (fun r ↦ 0 < c r)).lcm
      (fun r ↦ m d / (m d).gcd r) = m d) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (b = true → ∃ w : HostAxis (d-1) → ℤ, centralReflect (2 • w) '' K = K) ∧
      EhrhartPresentation K (m 0) E ∧
      (∀ j ≤ d, ∀ k : ℤ, (E k).coeff j - (E 0).coeff j = (N:ℚ) * target j k) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice K i k ↔ m i ∣ k) := by
  let f (j : ℕ) (k : ℕ) := target j (k:ℤ)
  have hz : ∀ j, f j 0 = 0 := hzero
  have hh : ∀ j, d < j → f j = 0 := fun j hj ↦ funext fun k ↦ congrFun (hhigh j hj) (k:ℤ)
  have hf (k : ℕ) : f d k =
      -∑ r ∈ Finset.Ico 1 (m d), c r * facetFraction (m d) r k := by
    simpa only [integerFacetFraction_nat] using hfacet (k:ℤ)
  obtain ⟨K,B,N,hK,hcv,hi,hN,hsym,hcount,hind⟩ :=
    convex_prescription_exact_indices_mode b d hd m hm htop chain f
      (fun j ↦ lift_nat_period (hperiod j)) hz hh c hc hf hactive
  let E (k : ℤ) := B + ∑ j ∈ Finset.range (d+1), monomial j ((N:ℚ) * target j k)
  refine ⟨K,E,N,hK,hcv,hi,hN,hsym,⟨?_,?_⟩,?_,hind⟩
  · intro k
    unfold E
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨a,ha⟩ := chain 0 j (Nat.zero_le _)
    have hpa : ((m 0:ℕ):ℤ) = a • (m j:ℤ) := by
      rw [ha]
      simp [mul_comm]
    rw [hpa,(hperiod j).nsmul a k]
  · intro k hk
    simp only [E,eval_add,eval_finsetSum,eval_monomial]
    rw [hcount k hk,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change _ = (N:ℚ) * ((k:ℚ)^j * target j (k:ℤ))
    ring
  · intro j hj k
    have hor (t : ℤ) : (E t).coeff j = B.coeff j + (N:ℚ)*target j t := by
      rw [show (E t).coeff j = _ from coeff_add ..,finsetSum_coeff]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ hne
        simp [coeff_monomial,hne]
      · intro hj'
        exact False.elim (hj' (Finset.mem_range.mpr (by omega)))
    rw [hor,hor,hzero,mul_zero,add_zero,add_sub_cancel_left]

/-- The all-integer non-symmetry mode. -/
theorem integer_convex_prescription_exact_indices (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (htop : m (d+1) = 1)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : ℕ → ℤ → ℚ) (hperiod : ∀ j, Function.Periodic (target j) (m j:ℤ))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Finset.Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k : ℤ, target d k = -∑ r ∈ Finset.Ico 1 (m d), c r * integerFacetFraction (m d) r k)
    (hactive : ((Finset.Ico 1 (m d)).filter (fun r ↦ 0 < c r)).lcm
      (fun r ↦ m d / (m d).gcd r) = m d) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      EhrhartPresentation K (m 0) E ∧
      (∀ j ≤ d, ∀ k : ℤ, (E k).coeff j - (E 0).coeff j = (N:ℚ) * target j k) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice K i k ↔ m i ∣ k) := by
  obtain ⟨K,E,N,hK,hcv,hi,hN,_,hE,hcoeff,hidx⟩ :=
    integer_convex_prescription_mode false d hd m hm htop chain target hperiod hzero hhigh c hc hfacet hactive
  exact ⟨K,E,N,hK,hcv,hi,hN,hE,hcoeff,hidx⟩

#print axioms integer_convex_prescription_mode
#print axioms periodic_polynomials_unique
#print axioms integer_convex_prescription_exact_indices
end
end KiwiLean.R001
