module

public import KiwiLean.R402.ApolarHermiteExpansion
public import KiwiLean.R402.HyperplaneSequence

@[expose] public section

/-!
# Minimality forces the highest Hermite coefficient at every root

If the coefficient of the last permitted derivative at one root
vanishes, delete one copy of that root. Every remaining test now
annihilates multiples of the smaller divisor. Homogenizing that
divisor therefore gives an actual nonzero apolar equation of smaller
degree, contrary to minimality. This is the algebraic part of the
last sentence at R402 §3:93, not a root-labeling theorem.
-/

namespace KiwiLean.R402.HermiteTopCoefficient

open scoped BigOperators Polynomial
open Module
open R401.ApolarTrace R401.ApolarAlgebra
open R402.HermiteJetEvaluation R402.ApolarHermiteExpansion R402.HyperplaneSequence

noncomputable section

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

private def removeOne (m : I → ℕ) (i : I) (j : I) : ℕ :=
  if j=i then m j-1 else m j

private theorem removeOne_total (m : I → ℕ) (i : I) (positive : 0 < m i) :
    (∑ j, removeOne m i j) + 1 = ∑ j, m j := by
  have markers : (∑ j, if j=i then (1:ℕ) else 0) = 1 := by simp
  calc
    _ = (∑ j, removeOne m i j) + ∑ j, if j=i then (1:ℕ) else 0 := by rw [markers]
    _ = ∑ j, (removeOne m i j + (if j=i then (1:ℕ) else 0)) := Finset.sum_add_distrib.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j=i
      · subst j
        simp only [removeOne,ite_true]
        omega
      · simp only [removeOne,ite_eq_right eq,add_zero]

private theorem derivative_eq_zero_of_lower_divisor {a : I → K} {m : I → ℕ} {i j : I}
    {p : K[X]} (divides : rootProduct a (removeOne m i) ∣ p) {r : ℕ} (lower : r<removeOne m i j) :
    ((Polynomial.derivative^[r]) p).eval (a j) = 0 := by
  have localDvd : (Polynomial.X-Polynomial.C (a j))^(removeOne m i j) ∣ p :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans divides
  rw [ordinary_derivative_eq_factorial_taylor,
    (root_power_dvd_iff_taylor (a j) (removeOne m i j) p).mp localDvd r lower,mul_zero]

/-- In any actual split Hermite expansion of the top functional, its
largest derivative at each positive-multiplicity support has nonzero weight
if degree b is the least nonzero apolar degree. -/
theorem top_weights_nonzero {k b : ℕ} (top : H (Fin 2) K k →ₗ[K] K) (inside : b≤k)
    (a : I → K) (m : I → ℕ) (positive : ∀ i, 0 < m i) (total : (∑ i, m i) = b)
    (noSmaller : ∀ r<b, idealDegree (apolarIdeal top) r = ⊥)
    (weights : (i : I) → Fin (m i) → K)
    (expanded : ∀ f : H (Fin 2) K k, top f = ∑ i, ∑ j : Fin (m i), weights i j *
      ((Polynomial.derivative^[j.val]) (dehom f.val)).eval (a i)) :
    ∀ i, weights i ⟨m i-1,by have := positive i; omega⟩ ≠ 0 := by
  intro i zeroWeight
  have bPos : 0<b := by
    have mLe : m i ≤ ∑ j, m j := Finset.single_le_sum
      (f:=m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [total] at mLe
    exact (positive i).trans_le mLe
  let p := rootProduct a (removeOne m i)
  have pDegree : p.natDegree = b-1 := by
    have h := removeOne_total m i (positive i)
    rw [total] at h
    rw [rootProduct_natDegree]
    omega
  let F := homogeneousLift (b-1) p
  have FNe : F≠0 := by
    intro zero
    have de := dehom_homogeneousLift p pDegree.le
    change dehom F.val = p at de
    rw [zero,Submodule.coe_zero,map_zero] at de
    exact (rootProduct_monic a (removeOne m i)).ne_zero de.symm
  have removedVanishing (f : H (Fin 2) K k) (multiple : p ∣ dehom f.val) : top f = 0 := by
    rw [expanded]
    apply Finset.sum_eq_zero
    intro idx _
    apply Finset.sum_eq_zero
    intro j _
    by_cases same : idx=i
    · subst idx
      by_cases last : j.val=m i-1
      · have sameIndex : j = ⟨m i-1,by have := positive i; omega⟩ := Fin.ext last
        rw [sameIndex,zeroWeight,zero_mul]
      · have smaller : j.val < removeOne m i i := by
          simp only [removeOne,ite_true]
          have withinJ := j.isLt
          omega
        rw [derivative_eq_zero_of_lower_divisor multiple smaller,mul_zero]
    · have smaller : j.val < removeOne m i idx := by simpa only [removeOne,ite_eq_right same] using j.isLt
      rw [derivative_eq_zero_of_lower_divisor multiple smaller,mul_zero]
  have apolar : F.val ∈ apolarIdeal top := by
    apply (apolar_mem_iff_complement top F.property).mpr
    intro g
    have prodGrade : F.val * g.val ∈ H (Fin 2) K k := by
      have product := F.property.mul g.property
      rwa [show b-1+(k-(b-1))=k by omega] at product
    let test : H (Fin 2) K k := ⟨F.val*g.val,prodGrade⟩
    have divides : p∣dehom test.val := by
      refine ⟨dehom g.val,?_⟩
      change dehom (F.val*g.val) = _
      rw [map_mul,dehom_homogeneousLift p pDegree.le]
    exact (extendTop_at_top top test).trans (removedVanishing test divides)
  have FMem : F ∈ idealDegree (apolarIdeal top) (b-1) := apolar
  rw [noSmaller (b-1) (by omega)] at FMem
  exact FNe ((Submodule.mem_bot K).mp FMem)

/-- Actual finite-split Hermite expansion with the nonvanishing
highest weights certified by the least-degree apolar equation. -/
theorem minimal_apolar_hermite [CharZero K] {k b : ℕ} (top : H (Fin 2) K k →ₗ[K] K)
    (inside : b≤k) (a : I → K) (m : I → ℕ) (distinct : Function.Injective a)
    (positive : ∀ i, 0 < m i) (total : (∑ i, m i) = b)
    (noSmaller : ∀ r<b, idealDegree (apolarIdeal top) r = ⊥)
    (Q : H (Fin 2) K b) (Qrelation : Q.val ∈ apolarIdeal top) {c : K} (cNe : c≠0)
    (splits : dehom Q.val = Polynomial.C c * rootProduct a m) :
    ∃ weights : (i : I) → Fin (m i) → K,
      (∀ f : H (Fin 2) K k, top f = ∑ i, ∑ j : Fin (m i), weights i j *
        ((Polynomial.derivative^[j.val]) (dehom f.val)).eval (a i)) ∧
      ∀ i, weights i ⟨m i-1,by have := positive i; omega⟩ ≠ 0 := by
  obtain ⟨weights,formula⟩ := apolar_eq_sum_hermite top inside a m distinct total Q Qrelation cNe splits
  exact ⟨weights,formula,top_weights_nonzero top inside a m positive total noSmaller weights formula⟩

end

end KiwiLean.R402.HermiteTopCoefficient
