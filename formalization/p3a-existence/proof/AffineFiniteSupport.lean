import PeriodicAffineRayFold
import EulerRayCut

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def singletonPolyPiece {σ : Type*} [Fintype σ] (a : σ→ℤ) (c : ℚ) :
    AffinePolyPiece σ where
  guards := (Finset.univ.image (fun i => (pickCoord i).subOffset intAffineZero (a i))) ∪
    (Finset.univ.image (fun i => intAffineZero.subOffset (pickCoord i) (-a i)))
  value := MvPolynomial.C c

theorem eval_singletonPolyPiece {σ : Type*} [Fintype σ] (a x : σ→ℤ) (c : ℚ) :
    (singletonPolyPiece a c).eval x=if x=a then c else 0 := by
  classical
  unfold AffinePolyPiece.eval
  have H : (∀ g∈(singletonPolyPiece a c).guards,0≤g.eval x) ↔ x=a := by
    simp only [singletonPolyPiece,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_univ,forall_const,
      IntAffine.eval_subOffset,eval_pickCoord,eval_intAffineZero]
    constructor
    · rintro ⟨hl,hu⟩
      funext i
      have hli := @hl i
      have hui := @hu i
      omega
    · rintro rfl
      constructor <;> intro i <;> omega
  by_cases h : x=a
  · rw [ite_eq_left h,ite_eq_left (H.mpr h)]
    simp [singletonPolyPiece]
  · rw [ite_eq_right h,ite_eq_right (h ∘ H.mp)]

noncomputable def latticeToNat {σ : Type*} [Fintype σ] (x : σ→ℤ) : σ→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (x i).toNat)

@[simp] theorem latticeToNat_apply {σ : Type*} [Fintype σ] (x : σ→ℤ) (i : σ) :
    latticeToNat x i=(x i).toNat := by simp [latticeToNat]

def latticeToInt {σ : Type*} (a : σ→₀ℕ) : σ→ℤ := fun i => (a i:ℤ)

theorem latticeToInt_inj {σ : Type*} :
    Function.Injective (latticeToInt (σ:=σ)) := by
  intro a b h
  ext i
  have H : (a i:ℤ)=(b i:ℤ) := congrFun h i
  exact_mod_cast H

noncomputable def coeffZeroExt {σ : Type*} [Fintype σ] (G : MvPowerSeries σ ℤ)
    (x : σ→ℤ) : ℚ :=
  if ∀ i,0≤x i then ((coeff (latticeToNat x) G:ℤ):ℚ) else 0

@[simp] theorem coeffZeroExt_at_nat {σ : Type*} [Fintype σ] (G : MvPowerSeries σ ℤ) (a : σ→₀ℕ) :
    coeffZeroExt G (latticeToInt a) = ((coeff a G:ℤ):ℚ) := by
  classical
  have H : latticeToNat (latticeToInt a)=a := by ext i; simp [latticeToInt]
  have h : ∀ i,0≤latticeToInt a i := fun i => Int.natCast_nonneg (a i)
  rw [coeffZeroExt,ite_eq_left h,H]

theorem coeffZeroExt_polynomial_affine {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℤ) :
    IsAffineCellFn (coeffZeroExt (P : MvPowerSeries σ ℤ)) := by
  classical
  apply (IsAffineCellFn.sum P.support
    (fun a => (singletonPolyPiece (latticeToInt a) (P.coeff a:ℚ)).eval)
    (fun a _ => IsAffineCellFn.piece _)).congr
  intro x
  simp only [eval_singletonPolyPiece]
  by_cases h : ∀ i,0≤x i
  · rw [coeffZeroExt,ite_eq_left h,MvPolynomial.coeff_coe]
    let a := latticeToNat x
    have ha : latticeToInt a=x := by
      funext i
      exact Int.toNat_of_nonneg (h i)
    have H : latticeToNat (latticeToInt a)=a := by ext i; simp [latticeToInt]
    simp only [←ha,latticeToInt_inj.eq_iff,H]
    rw [Finset.sum_ite_eq]
    by_cases hm : a∈P.support
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,MvPolynomial.notMem_support_iff.mp hm,Int.cast_zero]
  · rw [coeffZeroExt,ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    have hn : x ≠ latticeToInt a := by
      intro he
      apply h
      rw [he]
      exact fun i => Int.natCast_nonneg (a i)
    exact ite_eq_right hn

#print axioms coeffZeroExt_polynomial_affine
end KiwiLean.P3a
