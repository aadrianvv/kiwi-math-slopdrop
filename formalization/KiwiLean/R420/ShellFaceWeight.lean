import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! Face-weight identity for a decomposition into shelling intervals. Works
over any commutative ring, including the integer polynomial ring. -/
namespace KiwiLean.R420.Wall
open scoped BigOperators
set_option autoImplicit false
variable {V I K : Type*} [DecidableEq V] [CommRing K]

theorem powerset_weight (C : Finset V) (x : K) :
    ∑ S ∈ C.powerset, x^S.card * (1-x)^(C.card-S.card) = 1 := by
  have e := Finset.prod_add (fun _ : V => x) (fun _ => 1-x) C
  have z : x + (1-x) = 1 := by simp
  rw [show (∏ i ∈ C, (x + (1-x))) = 1 by rw [z]; simp] at e
  calc
    _ = ∑ S ∈ C.powerset, (∏ i ∈ S, x) * ∏ i ∈ C \ S, (1-x) := by
      apply Finset.sum_congr rfl
      intro S hs
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hs)]
    _ = 1 := e.symm

theorem interval_weight {A R : Finset V} (h : R⊆A) (x : K) :
    ∑ T ∈ A.powerset.filter (fun T => R⊆T), x^T.card*(1-x)^(A.card-T.card) = x^R.card := by
  let C := A\R
  have dis (S : Finset V) (hs : S∈C.powerset) : Disjoint S R :=
    Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hs) hx)).2 hr)
  have size (S : Finset V) (hs : S∈C.powerset) : (S∪R).card=S.card+R.card :=
    Finset.card_union_of_disjoint (dis S hs)
  calc
    _ = ∑ S ∈ C.powerset, x^(S∪R).card * (1-x)^(A.card-(S∪R).card) := by
      symm
      refine Finset.sum_bij (fun S _ => S∪R) ?_ ?_ ?_ ?_
      · intro S hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset_iff.mpr ⟨(Finset.mem_powerset.mp hs).trans Finset.sdiff_subset,h⟩),
          Finset.subset_union_right⟩
      · intro S hs T ht eq
        exact (Finset.union_sdiff_cancel_right (dis S hs)).symm.trans
          ((congrArg (fun Z => Z\R) eq).trans (Finset.union_sdiff_cancel_right (dis T ht)))
      · intro T ht
        obtain ⟨ta,rt⟩ := Finset.mem_filter.mp ht
        exact ⟨T\R,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp ta) le_rfl),
          Finset.sdiff_union_of_subset rt⟩
      · intros
        rfl
    _ = ∑ S ∈ C.powerset, x^R.card * (x^S.card*(1-x)^(C.card-S.card)) := by
      apply Finset.sum_congr rfl
      intro S hs
      rw [size S hs, pow_add,show A.card-(S.card+R.card)=C.card-S.card by
        dsimp [C]; rw [Finset.card_sdiff_of_subset h]; omega]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum,powerset_weight,mul_one]

theorem shell_weight (F : Finset I) (face : Finset (Finset V))
    (d : ℕ) (A R : I → Finset V)
    (sub : ∀ i∈F, R i⊆A i) (dim : ∀ i∈F, (A i).card=d)
    (cover : ∀ T, T∈face ↔ ∃ i∈F, R i⊆T ∧ T⊆A i)
    (uniq : ∀ T i j, i∈F → j∈F → R i⊆T → T⊆A i → R j⊆T → T⊆A j → i=j)
    (x : K) :
    ∑ T ∈ face, x^T.card*(1-x)^(d-T.card) = ∑ i ∈ F, x^(R i).card := by
  let cell (i : I) := (A i).powerset.filter (fun T => R i⊆T)
  calc
    _ = ∑ it ∈ F.sigma cell, x^it.2.card*(1-x)^(d-it.2.card) := by
      symm
      refine Finset.sum_bij (fun it _ => it.2) ?_ ?_ ?_ ?_
      · intro it hit
        obtain ⟨hi,ht⟩ := Finset.mem_sigma.mp hit
        obtain ⟨ta,rt⟩ := Finset.mem_filter.mp ht
        exact (cover _).mpr ⟨it.1,hi,rt,Finset.mem_powerset.mp ta⟩
      · intro p hp q hq eq
        obtain ⟨hpi,hpt⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hqi,hqt⟩ := Finset.mem_sigma.mp hq
        obtain ⟨pa,rp⟩ := Finset.mem_filter.mp hpt
        obtain ⟨qa,rq⟩ := Finset.mem_filter.mp hqt
        have h := uniq p.2 p.1 q.1 hpi hqi rp (Finset.mem_powerset.mp pa)
          (eq ▸ rq) (eq ▸ Finset.mem_powerset.mp qa)
        exact Sigma.ext h (heq_of_eq eq)
      · intro T ht
        obtain ⟨i,hi,rt,ta⟩ := (cover T).mp ht
        exact ⟨⟨i,T⟩,Finset.mem_sigma.mpr ⟨hi,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ta,rt⟩⟩,rfl⟩
      · intros
        rfl
    _ = _ := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← dim i hi]
      exact interval_weight (sub i hi) x

/-- All proper faces containing a prescribed simplex inside a circuit of d+1 vertices. -/
theorem proper_interval_weight {A R : Finset V} (h : R⊆A) {d : ℕ}
    (size : A.card=d+1) (x : K) :
    (1-x) * (∑ T ∈ (A.powerset.filter (fun T => R⊆T)).erase A,
        x^T.card*(1-x)^(d-T.card)) = x^R.card - x^(d+1) := by
  let S := A.powerset.filter (fun T => R⊆T)
  have mem : A∈S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩
  have eq := interval_weight h x
  rw [size] at eq
  have split := Finset.sum_erase_add S (fun T => x^T.card*(1-x)^(d+1-T.card)) mem
  rw [size,Nat.sub_self,pow_zero,mul_one,eq] at split
  apply eq_sub_of_add_eq
  rw [Finset.mul_sum]
  have lift : ∑ T ∈ S.erase A, (1-x)*(x^T.card*(1-x)^(d-T.card)) =
      ∑ T ∈ S.erase A, x^T.card*(1-x)^(d+1-T.card) := by
    apply Finset.sum_congr rfl
    intro T ht
    have le := Finset.card_le_card (Finset.mem_powerset.mp
      (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1)
    have ne := (Finset.mem_erase.mp ht).1
    have lt : T.card<A.card := by
      by_contra! cl
      exact ne (Finset.eq_of_subset_of_card_le
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1) cl)
    rw [size] at lt
    rw [show d+1-T.card=(d-T.card)+1 by omega,pow_succ]
    ac_rfl
  change (∑ T ∈ S.erase A, (1-x)*(x^T.card*(1-x)^(d-T.card))) + x^(d+1) = _
  rw [lift]
  exact split

theorem flip_weight {A D M : Finset V} (hD : D⊆A) (hM : M⊆A) {d : ℕ}
    (size : A.card=d+1) (x : K) :
    (1-x)*((∑ T ∈ (A.powerset.filter (fun T => D⊆T)).erase A,
      x^T.card*(1-x)^(d-T.card)) -
      (∑ T ∈ (A.powerset.filter (fun T => M⊆T)).erase A,
      x^T.card*(1-x)^(d-T.card))) = x^D.card-x^M.card := by
  rw [mul_sub,proper_interval_weight hD size,proper_interval_weight hM size]
  simp [sub_sub_sub_cancel_right]
  
/-- The proper-face difference across the circuit is exactly a run of monomials. -/
theorem flip_polynomial {A D M : Finset V} (hD : D⊆A) (hM : M⊆A) {d : ℕ}
    (size : A.card=d+1) (le : D.card ≤ M.card) :
    (∑ T ∈ (A.powerset.filter (fun T => D⊆T)).erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)) -
      (∑ T ∈ (A.powerset.filter (fun T => M⊆T)).erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)) =
      (Polynomial.X : Polynomial ℤ)^D.card *
        ∑ k ∈ Finset.range (M.card-D.card), (Polynomial.X : Polynomial ℤ)^k := by
  let X : Polynomial ℤ := Polynomial.X
  have ne : 1-X ≠ 0 := by
    intro he
    have e := congrArg (fun p : Polynomial ℤ => p.coeff 1) he
    simp [X,Polynomial.coeff_one] at e
  apply mul_left_cancel₀ ne
  rw [flip_weight hD hM size]
  rw [show (1-X)*(X^D.card*∑ k ∈ Finset.range (M.card-D.card), X^k) =
     X^D.card*((1-X)*∑ k ∈ Finset.range (M.card-D.card),X^k) by ring,
     mul_neg_geom_sum, mul_sub,mul_one,← pow_add,Nat.add_sub_of_le le]

/-- At each degree, only the interval from the smaller circuit side to the larger
one contributes to the h-vector change. -/
theorem flip_coefficient {A D M : Finset V} (hD : D⊆A) (hM : M⊆A) {d j : ℕ}
    (size : A.card=d+1) (le : D.card ≤ M.card) :
    ((∑ T ∈ (A.powerset.filter (fun T => D⊆T)).erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)) -
      (∑ T ∈ (A.powerset.filter (fun T => M⊆T)).erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card))).coeff j =
      if D.card ≤ j ∧ j<M.card then 1 else 0 := by
  rw [flip_polynomial hD hM size le, Polynomial.coeff_X_pow_mul']
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases a : D.card ≤ j
  · have b : j-D.card<M.card-D.card ↔ j<M.card := by omega
    simp [a,b]
  · simp [a]

theorem shell_coefficient (F : Finset I) (face : Finset (Finset V))
    (d j : ℕ) (A R : I → Finset V)
    (sub : ∀ i∈F, R i⊆A i) (dim : ∀ i∈F, (A i).card=d)
    (cover : ∀ T, T∈face ↔ ∃ i∈F, R i⊆T ∧ T⊆A i)
    (uniq : ∀ T i j, i∈F → j∈F → R i⊆T → T⊆A i → R j⊆T → T⊆A j → i=j) :
    (∑ T ∈ face, (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)).coeff j =
      ((F.filter (fun i => (R i).card=j)).card : ℤ) := by
  rw [shell_weight F face d A R sub dim cover uniq, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow,eq_comm (a:=j)]
  rw [← Finset.sum_filter]
  simp

/-- Actual face-set flip, expressed through the coefficients of the two face sums.
Combined with shell_coefficient these are the dimensions of the two graded pieces. -/
theorem face_flip_step {A D M : Finset V} (hD : D⊆A) (hM : M⊆A) {d j : ℕ}
    (size : A.card=d+1) (le : D.card ≤ M.card)
    (G H : Finset (Finset V))
    (gain : G\H = (A.powerset.filter (fun T => D⊆T)).erase A)
    (loss : H\G = (A.powerset.filter (fun T => M⊆T)).erase A) :
    (∑ T ∈ G, (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)).coeff j =
    (∑ T ∈ H, (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)).coeff j +
      (if D.card ≤ j ∧ j<M.card then 1 else 0) := by
  let w (T : Finset V) := (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)
  have eg := Finset.sum_inter_add_sum_sdiff G H w
  have eh := Finset.sum_inter_add_sum_sdiff H G w
  rw [Finset.inter_comm H G] at eh
  have diff : (∑ T ∈ G, w T) - (∑ T ∈ H, w T) =
      (∑ T ∈ G\H, w T) - (∑ T ∈ H\G, w T) := by
    rw [← eg, ← eh]
    ring
  rw [gain,loss] at diff
  have c := congrArg (fun p : Polynomial ℤ => p.coeff j) diff
  change _ = (((∑ T ∈ (A.powerset.filter (fun T => D⊆T)).erase A,
     (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)) -
     (∑ T ∈ (A.powerset.filter (fun T => M⊆T)).erase A,
     (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card))).coeff j) at c
  rw [flip_coefficient hD hM size le, Polynomial.coeff_sub] at c
  exact eq_add_of_sub_eq' c

/-- All proper faces of a (d+1)-vertex simplex give one h-vector entry in
every degree 0,...,d. -/
theorem simplex_face_polynomial (A : Finset V) {d : ℕ} (size : A.card=d+1) :
    ∑ T ∈ A.powerset.erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card) =
    ∑ k ∈ Finset.range (d+1), (Polynomial.X : Polynomial ℤ)^k := by
  let X : Polynomial ℤ := Polynomial.X
  have ne : 1-X ≠ 0 := by
    intro he
    have e := congrArg (fun p : Polynomial ℤ => p.coeff 1) he
    simp [X,Polynomial.coeff_one] at e
  apply mul_left_cancel₀ ne
  rw [mul_neg_geom_sum]
  have h := proper_interval_weight (R:=(∅ : Finset V)) (Finset.empty_subset A) size X
  simpa only [Finset.empty_subset,Finset.filter_true_of_mem (fun _ _ => True.intro),
    Finset.card_empty,pow_zero] using h

theorem simplex_face_coefficient (A : Finset V) {d j : ℕ} (size : A.card=d+1) :
    (∑ T ∈ A.powerset.erase A,
      (Polynomial.X : Polynomial ℤ)^T.card*(1-Polynomial.X)^(d-T.card)).coeff j =
      if j≤d then 1 else 0 := by
  rw [simplex_face_polynomial A size,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  simp only [Nat.lt_succ_iff]

#print axioms simplex_face_coefficient
#print axioms face_flip_step
#print axioms shell_weight
#print axioms shell_coefficient
#print axioms flip_coefficient
#print axioms flip_polynomial
#print axioms flip_weight
end KiwiLean.R420.Wall
