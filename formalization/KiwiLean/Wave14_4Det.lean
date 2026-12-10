module

public import KiwiLean.Wave14_4Order
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Tactic.Ring

/-! Determinant identities and normalization for the lambda-sphere certificates. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open scoped BigOperators
open Equiv.Perm

noncomputable section

def labelMatrix {n : ℕ} (p : ℤ → Fin n → ℝ)
    (labels : List ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => p (labels[j.val]?.getD 0) i

/-- Bracket of the listed columns in their given order. -/
def detBracket {n : ℕ} (p : ℤ → Fin n → ℝ) (labels : List ℤ) : ℝ :=
  if labels.length = n then (labelMatrix p labels).det else 0

private theorem sign_eq_signAux_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) : sign σ = signAux σ := by
  have h (s : Multiset (Fin n)) (hs : ∀ x, x ∈ s) : signAux3 σ hs = signAux σ := by
    induction s using Quotient.inductionOn with
    | h l =>
      change signAux2 l σ = signAux σ
      simpa using (signAux_eq_signAux2 l σ (Equiv.refl _) (fun j _ => hs j)).symm
  change signAux3 (s := (Finset.univ : Finset (Fin n)).val) σ (fun j => Finset.mem_univ j) = signAux σ
  exact h _ _

/-- Reordering columns multiplies the determinant by the permutation's sign. -/
theorem detBracket_reorder {n : ℕ} (p : ℤ → Fin n → ℝ) {xs ys : List ℤ}
    (hx : xs.length = n) (hy : ys.length = n)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ j : Fin n, xs[j.val]?.getD 0 = ys[(σ j).val]?.getD 0) :
    detBracket p xs = ((signAux σ : ℤ) : ℝ) * detBracket p ys := by
  have hM : labelMatrix p xs = (labelMatrix p ys).submatrix id σ := by
    ext i j
    simp [labelMatrix, hσ j]
  simpa only [detBracket, hx, hy, ite_true, hM, ← sign_eq_signAux_fin] using
    Matrix.det_permute' σ (labelMatrix p ys)

private theorem permutation_to_sorted (xs : List ℤ) (hx : xs.Nodup) :
    ∃ σ : Equiv.Perm (Fin xs.length),
      ∀ j : Fin xs.length, xs[j.val]?.getD 0 = (canonLabels xs)[(σ j).val]?.getD 0 := by
  let ys := canonLabels xs
  have hp : ys.Perm xs := List.perm_insertionSort _ _
  have hy : ys.length = xs.length := hp.length_eq
  have hn : ys.Nodup := hp.nodup_iff.mpr hx
  let f (j : Fin xs.length) : Fin xs.length :=
    ⟨ys.idxOf (xs.get j), hy ▸ List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.get_mem ..))⟩
  have hf (j : Fin xs.length) : ys[(f j).val]?.getD 0 = xs[j.val]?.getD 0 := by
    have hj : (f j).val < ys.length := hy.symm ▸ (f j).isLt
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem j.isLt]
    exact List.getElem_idxOf hj
  have hf' : Function.Injective f := by
    intro i j hij
    apply hx.injective_get
    have h := (hf i).symm.trans ((congrArg (fun k : Fin xs.length => ys[k.val]?.getD 0) hij).trans (hf j))
    change xs[i.val] = xs[j.val]
    simpa only [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.getD_some] using h
  exact ⟨Equiv.ofBijective f ⟨hf', Finite.injective_iff_surjective.mp hf'⟩, fun j => (hf j).symm⟩

/-- Sort a bracket and evaluate the parity using just the concrete label list. -/
theorem detBracket_sort {n : ℕ} (p : ℤ → Fin n → ℝ) (xs : List ℤ)
    (hlen : xs.length = n) (hx : xs.Nodup) :
    detBracket p xs = (if sortPositive xs then 1 else -1) * detBracket p (canonLabels xs) := by
  subst n
  obtain ⟨σ, hσ⟩ := permutation_to_sorted xs hx
  have hp : (canonLabels xs).Perm xs := List.perm_insertionSort _ _
  have hsorted : (canonLabels xs).SortedLT :=
    (List.sortedLE_insertionSort (l := xs)).sortedLT_of_nodup (hp.nodup_iff.mpr hx)
  have hsign : signAux σ = labelSign xs := by
    unfold signAux labelSign
    apply Finset.prod_congr rfl
    intro j _
    rw [hσ j.1, hσ j.2]
    have h₁ : (σ j.1).val < (canonLabels xs).length := hp.length_eq.symm ▸ (σ j.1).isLt
    have h₂ : (σ j.2).val < (canonLabels xs).length := hp.length_eq.symm ▸ (σ j.2).isLt
    rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
    simp only [Option.getD_some, hsorted.getElem_le_getElem_iff, Fin.le_def]
  rw [detBracket_reorder p rfl hp.length_eq σ hσ, hsign]
  rcases Int.units_eq_one_or (labelSign xs) with h | h <;> simp [sortPositive, h]


open Matrix

private def splitMatrix {I J : Type*} (base : I → I ⊕ J → ℝ)
    (tail : J → I ⊕ J → ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fun i j => (Sum.elim base tail j) i

private theorem mul_splitMatrix {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix (I ⊕ J) (I ⊕ J) ℝ) (base : I → I ⊕ J → ℝ) (tail : J → I ⊕ J → ℝ) :
    M * splitMatrix base tail =
      splitMatrix (fun j => M *ᵥ base j) (fun j => M *ᵥ tail j) := by
  ext i j
  cases j <;> simp [splitMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem splitMatrix_normalize {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (base : I → I ⊕ J → ℝ)
    (w tail : J → I ⊕ J → ℝ) (hb : (splitMatrix base w).det ≠ 0) :
    (splitMatrix base w)⁻¹.det * (splitMatrix base tail).det =
      (show Matrix J J ℝ from fun i j => ((splitMatrix base w)⁻¹ *ᵥ tail j) (Sum.inr i)).det := by
  let B := splitMatrix base w
  have hbase (i : I ⊕ J) (j : I) : (B⁻¹ *ᵥ base j) i = (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) i (Sum.inl j) := by
    have he := congrFun (congrFun (Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb)) i) (Sum.inl j)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, splitMatrix] using he
  let V : Matrix I J ℝ := fun i j => (B⁻¹ *ᵥ tail j) (.inl i)
  let W : Matrix J J ℝ := fun i j => (B⁻¹ *ᵥ tail j) (.inr i)
  have hblocks : B⁻¹ * splitMatrix base tail = Matrix.fromBlocks 1 V 0 W := by
    rw [mul_splitMatrix]
    ext i j
    cases j with
    | inl j => cases i <;> simp [splitMatrix, hbase, Matrix.one_apply]
    | inr j => cases i <;> rfl
  calc
    B⁻¹.det * (splitMatrix base tail).det = (B⁻¹ * splitMatrix base tail).det :=
      (Matrix.det_mul ..).symm
    _ = W.det := by rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private def paired {I : Type*} (base : I → I ⊕ Fin 2 → ℝ) (a b : I ⊕ Fin 2 → ℝ)
    [Fintype I] [DecidableEq I] : ℝ :=
  (splitMatrix base ![a, b]).det

private theorem paired_plucker {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → I ⊕ Fin 2 → ℝ) (a b c e : I ⊕ Fin 2 → ℝ) :
    paired base a b * paired base c e - paired base a c * paired base b e +
      paired base a e * paired base b c = 0 := by
  by_cases h : ∃ u v, paired base u v ≠ 0
  · obtain ⟨u, v, huv⟩ := h
    let B := splitMatrix base ![u, v]
    let q := B⁻¹.det
    let z (x : I ⊕ Fin 2 → ℝ) (i : Fin 2) : ℝ := (B⁻¹ *ᵥ x) (.inr i)
    have hcoef : q ≠ 0 := by
      have hone := Matrix.det_nonsing_inv_mul_det B (isUnit_iff_ne_zero.mpr huv)
      intro hzero
      change q * B.det = 1 at hone
      rw [hzero, zero_mul] at hone
      exact zero_ne_one hone
    have hfactor (x y : I ⊕ Fin 2 → ℝ) :
        q * paired base x y = z x 0 * z y 1 - z y 0 * z x 1 := by
      have he := splitMatrix_normalize base ![u, v] ![x, y] huv
      rw [Matrix.det_fin_two] at he
      exact he
    have hscaled : (q * paired base a b) * (q * paired base c e) -
        (q * paired base a c) * (q * paired base b e) +
        (q * paired base a e) * (q * paired base b c) = 0 := by
      simp only [hfactor]
      ring
    have hscaled' : q ^ 2 * (paired base a b * paired base c e -
        paired base a c * paired base b e + paired base a e * paired base b c) = 0 := by
      convert hscaled using 1
      ring
    exact (mul_eq_zero.mp hscaled').resolve_left (pow_ne_zero _ hcoef)
  · have hz (x y) : paired base x y = 0 := by
      by_contra hne
      exact h ⟨x, y, hne⟩
    simp [hz]

private theorem labelMatrix_append_eq {d k : ℕ} (p : ℤ → Fin (d+k) → ℝ)
    {I xs : List ℤ} (hI : I.length = d) (hx : xs.length = k) :
    (labelMatrix p (I ++ xs)).submatrix finSumFinEquiv finSumFinEquiv =
      splitMatrix
        (fun (j : Fin d) i => p (I[j.val]?.getD 0) (finSumFinEquiv i))
        (fun (j : Fin k) i => p (xs[j.val]?.getD 0) (finSumFinEquiv i)) := by
  ext i j
  subst d k
  cases j with
  | inl j =>
    simp [labelMatrix, splitMatrix, finSumFinEquiv_apply_left,
      List.getElem?_eq_getElem (by simp; omega : j.val < (I ++ xs).length),
      List.getElem_append_left j.isLt]
  | inr j =>
    have hj' : I.length ≤ I.length + j.val := Nat.le_add_right _ _
    simp [labelMatrix, splitMatrix, finSumFinEquiv_apply_right, Fin.val_natAdd,
      List.getElem_append_right hj']

/-- The three-term Grassmann–Plücker identity in the unsorted bracket convention. -/
theorem detBracket_plucker {d : ℕ} (p : ℤ → Fin (d+2) → ℝ)
    (I : List ℤ) (hI : I.length = d) (a b c e : ℤ) :
    detBracket p (I ++ [a,b]) * detBracket p (I ++ [c,e]) -
      detBracket p (I ++ [a,c]) * detBracket p (I ++ [b,e]) +
      detBracket p (I ++ [a,e]) * detBracket p (I ++ [b,c]) = 0 := by
  let base (j : Fin d) (i : Fin d ⊕ Fin 2) := p (I[j.val]?.getD 0) (finSumFinEquiv i)
  let point (a : ℤ) (i : Fin d ⊕ Fin 2) := p a (finSumFinEquiv i)
  have he (x y : ℤ) : detBracket p (I ++ [x,y]) = paired base (point x) (point y) := by
    simp only [detBracket, List.length_append, List.length_cons, List.length_nil, hI, ite_true]
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, labelMatrix_append_eq p hI (by rfl)]
    unfold paired
    congr 1
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      fin_cases j <;> rfl
  simpa only [he] using paired_plucker base (point a) (point b) (point c) (point e)


open scoped Matrix

private theorem splitMatrix_single_same_side {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → I ⊕ Fin 1 → ℝ) (hi : LinearIndependent ℝ base)
    (L : (I ⊕ Fin 1 → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (base j) = 0)
    (x y : I ⊕ Fin 1 → ℝ) (hx : 0 < L x) (hy : 0 < L y) :
    0 < (splitMatrix base (fun _ => x)).det * (splitMatrix base (fun _ => y)).det := by
  let B := splitMatrix base (fun _ => x : Fin 1 → I ⊕ Fin 1 → ℝ)
  let C := splitMatrix base (fun _ => y : Fin 1 → I ⊕ Fin 1 → ℝ)
  have hs (v : I ⊕ Fin 1 → ℝ) :
      L (∑ j, v j • Sum.elim base (fun _ => x) j) = v (.inr 0) * L x := by
    simp [Fintype.sum_sum_type, hL]
  have hB : LinearIndependent ℝ B.col := by
    rw [Fintype.linearIndependent_iff]
    intro v hv j
    change ∑ j, v j • Sum.elim base (fun _ => x) j = 0 at hv
    have hzero : v (.inr 0) = 0 := by
      have h := congrArg L hv
      rw [hs, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hx.ne'
    cases j with
    | inl j =>
      apply Fintype.linearIndependent_iff.mp hi (fun j => v (.inl j)) _ j
      simpa [Fintype.sum_sum_type, hzero] using hv
    | inr j => simpa only [Subsingleton.elim j (0 : Fin 1)] using hzero
  have hb : B.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hB)))
  let z := B⁻¹ *ᵥ y
  have hBz : B *ᵥ z = y := by
    rw [show z = B⁻¹ *ᵥ y from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), Matrix.one_mulVec]
  have hzL : z (.inr 0) * L x = L y := by
    calc
      z (.inr 0) * L x = L (∑ j, z j • Sum.elim base (fun _ => x) j) := (hs z).symm
      _ = L (B *ᵥ z) := by
        congr 1
        ext i
        simp [Matrix.mulVec, dotProduct, B, splitMatrix, mul_comm]
      _ = L y := congrArg L hBz
  have hz : 0 < z (.inr 0) := (mul_pos_iff_of_pos_right hx).mp (hzL.symm ▸ hy)
  let q := B⁻¹.det
  have hqB : q * B.det = 1 := Matrix.det_nonsing_inv_mul_det B (isUnit_iff_ne_zero.mpr hb)
  have hq : q ≠ 0 := by
    intro he
    rw [he, zero_mul] at hqB
    exact zero_ne_one hqB
  have hqC : q * C.det = z (.inr 0) := by
    have he := splitMatrix_normalize base (fun _ => x) (fun _ => y) hb
    rw [Matrix.det_fin_one] at he
    exact he
  have hpos : 0 < q ^ 2 * (B.det * C.det) := by
    convert hz using 1
    calc
      q ^ 2 * (B.det * C.det) = (q * B.det) * (q * C.det) := by ring
      _ = z (.inr 0) := by rw [hqB, hqC, one_mul]
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hq)).mp hpos

/-- Two outsiders strictly on the same side of an independent facet have bracket determinants
with equal strict sign when their labels are appended to the same ordered facet. -/
theorem detBracket_same_side {d : ℕ} (p : ℤ → Fin (d+1) → ℝ)
    (F : List ℤ) (hF : F.length = d)
    (hi : LinearIndependent ℝ (fun j : Fin d => p (F[j.val]?.getD 0)))
    (L : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ a ∈ F, L (p a) = 0)
    (x y : ℤ) (hx : 0 < L (p x)) (hy : 0 < L (p y)) :
    0 < detBracket p (F ++ [x]) * detBracket p (F ++ [y]) := by
  let base (j : Fin d) (i : Fin d ⊕ Fin 1) := p (F[j.val]?.getD 0) (finSumFinEquiv i)
  let point (a : ℤ) (i : Fin d ⊕ Fin 1) := p a (finSumFinEquiv i)
  let e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] (Fin d ⊕ Fin 1 → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv
  have he (a : ℤ) : detBracket p (F ++ [a]) = (splitMatrix base (fun _ => point a)).det := by
    simp only [detBracket, List.length_append, List.length_cons, List.length_nil, hF, ite_true]
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, labelMatrix_append_eq p hF (by rfl)]
    congr 1
    ext i j
    cases j with
    | inl j => rfl
    | inr j =>
      rw [Subsingleton.elim j (0 : Fin 1)]
      rfl
  let L' := L.comp e.symm.toLinearMap
  have hi' : LinearIndependent ℝ base := hi.map' e.toLinearMap e.ker
  have hLe (a : ℤ) : L' (point a) = L (p a) := by
    change L (e.symm (e (p a))) = L (p a)
    rw [e.symm_apply_apply]
  have hL' (j : Fin d) : L' (base j) = 0 := by
    change L' (point _) = 0
    rw [hLe]
    apply hL
    rw [List.getElem?_eq_getElem (hF.symm ▸ j.isLt), Option.getD_some]
    exact List.getElem_mem _
  rw [he, he]
  exact splitMatrix_single_same_side base hi' L' hL' (point x) (point y)
    ((hLe x).symm ▸ hx) ((hLe y).symm ▸ hy)

/-- The standard embedding of affine coordinates in the height-one homogeneous chart. -/
def homogeneousColumn {d : ℕ} (x : Fin d → ℝ) : Fin (d+1) → ℝ :=
  Fin.cases 1 x

/-- Affine independence is equivalent to independence of the corresponding height-one columns. -/
theorem linearIndependent_homogeneousColumn_iff {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℝ) :
    LinearIndependent ℝ (fun a => homogeneousColumn (p a)) ↔ AffineIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff, affineIndependent_iff_of_fintype]
  constructor
  · intro h w hsum hw
    apply h w
    rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hw
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [homogeneousColumn] using hsum
    · simpa [homogeneousColumn] using congrFun hw j
  · intro h w hw
    have hsum : ∑ j, w j = 0 := by
      simpa [homogeneousColumn] using congrFun hw 0
    apply h w hsum
    rw [Finset.weightedVSub_eq_linear_combination _ hsum]
    ext j
    simpa [homogeneousColumn] using congrFun hw j.succ

/-- A strict supporting affine hyperplane yields equal strict signs of the two ordered brackets. -/
theorem detBracket_of_supporting_hyperplane {d : ℕ} (p : ℤ → Fin d → ℝ)
    (F : List ℤ) (hF : F.length = d)
    (hi : AffineIndependent ℝ (fun j : Fin d => p (F[j.val]?.getD 0)))
    (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (hL : ∀ a ∈ F, L (p a) + b = 0)
    (x y : ℤ) (hx : 0 < L (p x) + b) (hy : 0 < L (p y) + b) :
    0 < detBracket (fun a => homogeneousColumn (p a)) (F ++ [x]) *
      detBracket (fun a => homogeneousColumn (p a)) (F ++ [y]) := by
  let L' : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ :=
    L.comp (LinearMap.funLeft ℝ ℝ Fin.succ) + b • LinearMap.proj 0
  have hL' (a : ℤ) : L' (homogeneousColumn (p a)) = L (p a) + b := by
    have he : homogeneousColumn (p a) ∘ Fin.succ = p a := by
      funext j
      simp [homogeneousColumn]
    simp [L', homogeneousColumn, LinearMap.funLeft, he]
  exact detBracket_same_side _ F hF ((linearIndependent_homogeneousColumn_iff _).mpr hi) L'
    (fun a ha => (hL' a).symm ▸ hL a ha) x y ((hL' x).symm ▸ hx) ((hL' y).symm ▸ hy)

#print axioms detBracket_sort
#print axioms detBracket_plucker
#print axioms detBracket_of_supporting_hyperplane

end
end KiwiLean.Wave14_4
