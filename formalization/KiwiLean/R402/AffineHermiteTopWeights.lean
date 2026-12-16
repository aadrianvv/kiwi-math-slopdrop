module

public import KiwiLean.R402.ActualChartMoments
public import KiwiLean.R402.HermiteJetEvaluation

@[expose] public section

/-!
# R402 (7): the actual highest finite weight cannot vanish

Dropping one copy of a finite root would lower the real homogeneous
apolar degree from b to b−1, while leaving the infinity contribution
unchanged. Its product with every complementary test still lies in
the permitted affine degree. Thus a zero top finite weight contradicts
the least homogeneous apolar degree, even when affine degree is
strictly less than b.
-/

set_option autoImplicit false

namespace KiwiLean.R402.AffineHermiteTopWeights

open scoped BigOperators
open Polynomial
open R401.ApolarTrace R401.ApolarAlgebra
open FixedSurfaceLineTrace FixedSurfaceLineQuotient
open HermiteJetEvaluation R402.HyperplaneSequence

noncomputable section

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

private def removeOne (m : I → ℕ) (i j : I) : ℕ := if j=i then m j-1 else m j

private theorem removeOne_total (m : I → ℕ) (i : I) (positive : 0 < m i) :
    (∑ j, removeOne m i j) + 1 = ∑ j, m j := by
  have markers : (∑ j, if j=i then (1:ℕ) else 0) = 1 := by simp
  calc
    _ = (∑ j, removeOne m i j) + ∑ j, if j=i then (1:ℕ) else 0 := by rw [markers]
    _ = ∑ j, (removeOne m i j + (if j=i then 1 else 0)) := Finset.sum_add_distrib.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j=i
      · subst j
        simp only [removeOne,ite_true]
        omega
      · simp only [removeOne,ite_eq_right eq,add_zero]

private theorem derivative_zero_under_removed {a : I → K} {m : I → ℕ} {i j : I}
    {p : Polynomial K} (divides : rootProduct a (removeOne m i) ∣ p) {r : ℕ}
    (lower : r < removeOne m i j) : ((derivative^[r]) p).eval (a j) = 0 := by
  have localDvd : (Polynomial.X-Polynomial.C (a j))^(removeOne m i j) ∣ p :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans divides
  rw [ordinary_derivative_eq_factorial_taylor,
    (root_power_dvd_iff_taylor (a j) (removeOne m i j) p).mp localDvd r lower,mul_zero]

/-- The affine truncation D is k with the honest infinity degree removed. -/
theorem highest_finite_weight_nonzero {k b β D : ℕ} (G : H (Fin 2) K k →ₗ[K] K)
    (inside : b ≤ k) (finite_inside : β ≤ b) (affine : D = k - (b - β))
    (a : I → K) (m : I → ℕ) (positive : ∀ i, 0 < m i) (total : (∑ i, m i) = β)
    (noSmaller : ∀ r<b, idealDegree (apolarIdeal G) r = ⊥)
    (w : (i : I) → Fin (m i) → K)
    (expanded : ∀ f : H (Fin 2) K k, (dehom f.val).natDegree ≤ D →
      G f = ∑ i, ∑ j : Fin (m i), w i j * ((derivative^[j.val]) (dehom f.val)).eval (a i)) :
    ∀ i, w i ⟨m i-1,by have := positive i; omega⟩ ≠ 0 := by
  intro i topZero
  have βPos : 0 < β := by
    have le : m i ≤ ∑ j, m j := Finset.single_le_sum
      (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [total] at le
    exact (positive i).trans_le le
  let p := rootProduct a (removeOne m i)
  have degree : p.natDegree = β - 1 := by
    have ht := removeOne_total m i (positive i)
    rw [total] at ht
    change (rootProduct a (removeOne m i)).natDegree = _
    rw [rootProduct_natDegree]
    omega
  let P := homogeneousLift p (b-1)
  have readP : dehom P.val = p := dehom_homogeneousLift p (b-1) (by omega)
  have p_ne : p ≠ 0 := (rootProduct_monic a (removeOne m i)).ne_zero
  have P_ne : P ≠ 0 := by
    intro hypot
    apply p_ne
    rw [hypot, Submodule.coe_zero, map_zero] at readP
    exact readP.symm
  have removedVanishing (f : H (Fin 2) K k) (fits : (dehom f.val).natDegree ≤ D)
      (multiple : p ∣ dehom f.val) : G f = 0 := by
    rw [expanded f fits]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro v _
    by_cases same : j = i
    · subst j
      by_cases exactLast : v.val = m i - 1
      · rw [show v = ⟨m i-1,by have := positive i; omega⟩ from Fin.ext exactLast,topZero,zero_mul]
      · have smaller : v.val < removeOne m i i := by
          simp only [removeOne,ite_true]
          have := v.isLt
          omega
        rw [derivative_zero_under_removed multiple smaller,mul_zero]
    · have smaller : v.val < removeOne m i j := by simpa only [removeOne,ite_eq_right same] using v.isLt
      rw [derivative_zero_under_removed multiple smaller,mul_zero]
  have inApolar : P.val ∈ apolarIdeal G := by
    apply (apolar_mem_iff_complement G P.property).mpr
    intro g
    let test : H (Fin 2) K k := ⟨P.val * g.val, by
      have grade := (show P.val.IsHomogeneous (b-1) from P.property).mul g.property
      rwa [show b-1+(k-(b-1)) = k by omega] at grade⟩
    have readTest : dehom test.val = p * dehom g.val := by
      change dehom (P.val * g.val) = _
      rw [map_mul, readP]
    have fitTest : (dehom test.val).natDegree ≤ D := by
      rw [readTest]
      apply Polynomial.natDegree_mul_le.trans
      have h := dehom_degree_le_grade g
      rw [degree]
      omega
    have testDvd : p ∣ dehom test.val := ⟨dehom g.val,readTest⟩
    exact (extendTop_at_top G test).trans (removedVanishing test fitTest testDvd)
  have member : P ∈ idealDegree (apolarIdeal G) (b-1) := inApolar
  rw [noSmaller (b-1) (by omega)] at member
  exact P_ne ((Submodule.mem_bot K).mp member)

end

end KiwiLean.R402.AffineHermiteTopWeights
