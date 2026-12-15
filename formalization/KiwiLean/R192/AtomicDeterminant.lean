module

public import KiwiLean.R192.MixedDiscriminantExpansion

@[expose] public section

/-! # Determinant of a finite weighted rank-one sum is multi-affine -/

namespace KiwiLean.R192.AtomicDeterminant

open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ} {ι : Type*} [Fintype ι]

def atoms (V : Matrix (Fin n) ι R) : Matrix (Fin n) (Fin n) (MvPolynomial ι R) :=
  fun i j => ∑ k, X k * C (V i k * V j k)

def chosen (V : Matrix (Fin n) ι R) (g : Fin n → ι) : Matrix (Fin n) (Fin n) R :=
  fun i j => V j (g i)

theorem atomic_det_expansion [DecidableEq ι] (V : Matrix (Fin n) ι R) :
    (atoms V).det =
      ∑ g ∈ Finset.univ.filter (fun g : Fin n → ι => Function.Injective g),
        (∏ i, (X (g i) : MvPolynomial ι R)) *
        C ((∏ i, V i (g i)) * (chosen V g).det) := by
  classical
  let F := (Matrix.detRowAlternating :
    (Fin n → MvPolynomial ι R) [⋀^Fin n]→ₗ[MvPolynomial ι R] MvPolynomial ι R).toMultilinearMap
  let row (k : ι) : Fin n → MvPolynomial ι R := fun j => C (V j k)
  have hin : (atoms V).det =
      ∑ g : Fin n → ι, ((∏ i, (X (g i) : MvPolynomial ι R)) *
        C ((∏ i, V i (g i)) * (chosen V g).det)) := by
    calc
      _ = F (fun i => ∑ k, (X k * C (V i k)) • row k) := by
        change F (atoms V) = _
        congr 1
        funext i j
        simp only [atoms, row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      _ = ∑ g : Fin n → ι, F (fun i => (X (g i) * C (V i (g i))) • row (g i)) :=
        F.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [F.map_smul_univ, Finset.prod_mul_distrib, ← map_prod, map_mul, ← mul_assoc]
        congr 1
        change ((C : R →+* MvPolynomial ι R).mapMatrix (chosen V g)).det =
          C (chosen V g).det
        rw [← (C : R →+* MvPolynomial ι R).map_det]
  rw [hin, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : Function.Injective g
  · simp [hg]
  · have hzero : (chosen V g).det = 0 := by
      unfold Function.Injective at hg
      push Not at hg
      obtain ⟨i, j, he, hne⟩ := hg
      exact Matrix.det_zero_of_row_eq hne (by funext k; simp [chosen, he])
    simp [hg, hzero]

def exponent [DecidableEq ι] (g : Fin n → ι) : ι →₀ ℕ :=
  ∑ j, Finsupp.single (g j) 1

omit [Fintype ι] in
theorem exponent_le_one [DecidableEq ι] {g : Fin n → ι} (hg : Function.Injective g)
    (k : ι) : exponent g k ≤ 1 := by
  simp only [exponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases h : ∃ j, g j = k
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro x _ hx
      have hx' : g x ≠ k := fun e => hx (hg (e.trans hj.symm))
      simp [hx']
    · simp
  · push Not at h
    simp [h]

omit [Fintype ι] in
private theorem prod_X [DecidableEq ι] (g : Fin n → ι) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X (g i) : MvPolynomial ι R)) =
      monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X, monomial_mul_monomial, one_mul]

theorem atomic_coefficient_zero_of_two_le [DecidableEq ι] (V : Matrix (Fin n) ι R)
    (d : ι →₀ ℕ) (k : ι) (hk : 2 ≤ d k) : (atoms V).det.coeff d = 0 := by
  rw [atomic_det_expansion, coeff_sum]
  apply Finset.sum_eq_zero
  intro g hg
  have hinj : Function.Injective g := (Finset.mem_filter.mp hg).2
  have hne : d ≠ exponent g := by
    intro h
    have hh := exponent_le_one hinj k
    rw [← h] at hh
    omega
  rw [prod_X, mul_comm, C_mul_monomial, mul_one, coeff_monomial]
  change (if exponent g = d then _ else 0) = (0 : R)
  simp [Ne.symm hne]


end
end KiwiLean.R192.AtomicDeterminant
