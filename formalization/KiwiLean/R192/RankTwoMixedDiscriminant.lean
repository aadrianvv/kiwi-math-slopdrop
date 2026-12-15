module

public import KiwiLean.R192.MixedDiscriminantNormalized
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Two rank-one slots in the normalized mixed discriminant

R192, Proof §2. Only the two selected rows of a determinant summand
are different from the identity; after evaluating the resulting
(2×2) determinant, uniformity of the two row labels accounts for
the exact denominator.
-/

namespace KiwiLean.R192.RankTwoMixedDiscriminant

open Matrix MixedDiscriminantPositivity MixedDiscriminantNormalized
open MixedDiscriminantExpansion MixedDiscriminantPermutation
open scoped BigOperators InnerProductSpace
noncomputable section

variable {n : ℕ}

/-- The two marked slots are literally the two outer products; every
other slot is the original identity matrix. -/
def twoSlots (a b : Fin n) (v w : Fin n → ℝ) : Fin n → Slot n :=
  fun k => if k = a then vecMulVec v v else if k = b then vecMulVec w w else 1

private theorem det_update_two_identity_rows (i j : Fin n) (hij : i ≠ j)
    (v w : Fin n → ℝ) :
    (((1 : Slot n).updateRow i v).updateRow j w).det = v i * w j - v j * w i := by
  let U : Matrix (Fin n) (Fin 2) ℝ := fun x k =>
    if k = 0 then if x = i then 1 else 0 else if x = j then 1 else 0
  let B : Matrix (Fin 2) (Fin n) ℝ := fun k x =>
    if k = 0 then v x - (1 : Slot n) i x else w x - (1 : Slot n) j x
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have large : ((1 : Slot n).updateRow i v).updateRow j w = 1 + U * B := by
    ext x y
    change _ = (1 : Slot n) x y + (U * B) x y
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    by_cases hi : x = i
    · subst x
      simp [Matrix.updateRow_ne, hij, U, B, h10]
    · by_cases hj : x = j
      · subst x
        simp [U, B, h10, Ne.symm hij]
      · simp [Matrix.updateRow_ne, hi, hj, U]
  have entry (k l : Fin 2) :
      (B * U) k l = if l = 0 then B k i else B k j := by
    rw [Matrix.mul_apply]
    by_cases hl : l = 0 <;> simp [U, hl, mul_ite]
  rw [large, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [Matrix.add_apply, entry]
  simp [B, Matrix.one_apply, hij, Ne.symm hij, h10, Ne.symm h10]

private theorem selectedRows_twoSlots_det (a b : Fin n) (hab : a ≠ b)
    (v w : Fin n → ℝ) (g : Equiv.Perm (Fin n)) :
    (selectedRows (twoSlots a b v w) g).det =
      (v (g.symm a) * v (g.symm a)) * (w (g.symm b) * w (g.symm b)) -
        (v (g.symm a) * v (g.symm b)) * (w (g.symm b) * w (g.symm a)) := by
  let i := g.symm a
  let j := g.symm b
  have hij : i ≠ j := g.symm.injective.ne hab
  have ga (k : Fin n) : g k = a ↔ k = i := g.eq_symm_apply.symm
  have gb (k : Fin n) : g k = b ↔ k = j := g.eq_symm_apply.symm
  have matrixEq : selectedRows (twoSlots a b v w) g =
      ((1 : Slot n).updateRow i (fun k => v i * v k)).updateRow j (fun k => w j * w k) := by
    ext x y
    simp only [selectedRows, twoSlots, ga, gb]
    by_cases hi : x = i
    · subst x
      simp [Matrix.updateRow_ne, Matrix.vecMulVec_apply, hij]
    · by_cases hj : x = j
      · subst x
        simp [Matrix.vecMulVec_apply, Ne.symm hij]
      · simp [Matrix.updateRow_ne, hi, hj]
  rw [matrixEq, det_update_two_identity_rows i j hij]

private def pairEmbedding (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h]

private theorem dimension_of_distinct_slots (a b : Fin n) (h : a ≠ b) : 2 ≤ n := by
  simpa using Fintype.card_le_of_injective (pairEmbedding a b h) (pairEmbedding a b h).injective

private theorem perm_average_pairEmbedding (e : Fin 2 ↪ Fin n)
    (f : (Fin 2 ↪ Fin n) → ℝ) :
    (∑ g : Equiv.Perm (Fin n), f (e.trans g.toEmbedding)) / (n.factorial : ℝ) =
      (∑ p : Fin 2 ↪ Fin n, f p) / (Fintype.card (Fin 2 ↪ Fin n) : ℝ) := by
  classical
  let pick (g : Equiv.Perm (Fin n)) : Fin 2 ↪ Fin n := e.trans g.toEmbedding
  let Fiber (p : Fin 2 ↪ Fin n) := {g : Equiv.Perm (Fin n) // pick g = p}
  let m := Fintype.card (Fiber e)
  have sameFiber (p : Fin 2 ↪ Fin n) : Fintype.card (Fiber p) = m := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p e p.injective e.injective
    let transport : Fiber p ≃ Fiber e :=
      { toFun := fun g => ⟨g.1.trans σ, by
          apply Function.Embedding.ext
          intro i
          change σ (pick g.1 i) = e i
          rw [g.2, hσ]⟩
        invFun := fun g => ⟨g.1.trans σ.symm, by
          apply Function.Embedding.ext
          intro i
          change σ.symm (pick g.1 i) = p i
          rw [g.2, ← hσ i, σ.symm_apply_apply]⟩
        left_inv := by intro g; apply Subtype.ext; ext i; simp
        right_inv := by intro g; apply Subtype.ext; ext i; simp }
    exact Fintype.card_congr transport
  have sum_eq (F : (Fin 2 ↪ Fin n) → ℝ) :
      (∑ g : Equiv.Perm (Fin n), F (pick g)) = (m : ℝ) * ∑ p, F p := by
    calc
      (∑ g : Equiv.Perm (Fin n), F (pick g)) = ∑ p, ∑ _g : Fiber p, F p := by
        calc
          _ = ∑ x : Sigma Fiber, F x.1 :=
            Fintype.sum_equiv (Equiv.sigmaFiberEquiv pick).symm _ _ (fun g => rfl)
          _ = _ := Fintype.sum_sigma (fun x : Sigma Fiber => F x.1)
      _ = _ := by simp [sameFiber, nsmul_eq_mul, Finset.mul_sum]
  have hCount : (0 : ℝ) < m := by
    have : Nonempty (Fiber e) := ⟨⟨Equiv.refl _, rfl⟩⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr this)
  have card_relation : (n.factorial : ℝ) = (m : ℝ) * Fintype.card (Fin 2 ↪ Fin n) := by
    simpa [Fintype.card_perm, nsmul_eq_mul] using sum_eq (fun _ => 1)
  change (∑ g : Equiv.Perm (Fin n), f (pick g)) / (n.factorial : ℝ) = _
  rw [sum_eq, card_relation, mul_div_mul_left _ _ hCount.ne']

private def pairEmbeddingSigma (n : ℕ) :
    (Fin 2 ↪ Fin n) ≃ (Σ i : Fin n, {j : Fin n // j ≠ i}) where
  toFun p := ⟨p 0, ⟨p 1, p.injective.ne (by decide)⟩⟩
  invFun p := pairEmbedding p.1 p.2.1 (Ne.symm p.2.2)
  left_inv p := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv := by rintro ⟨i,j⟩; rfl

private def pairWeight (v w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (v i * v i) * (w j * w j) - (v i * v j) * (w j * w i)

private theorem sum_pairWeight (v w : Fin n → ℝ) :
    (∑ p : Fin 2 ↪ Fin n, pairWeight v w (p 0) (p 1)) =
      (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2 := by
  classical
  have sum_all (i : Fin n) :
      (∑ j : {j : Fin n // j ≠ i}, pairWeight v w i j.1) =
        ∑ j : Fin n, pairWeight v w i j := by
    calc
      _ = ∑ j ∈ Finset.univ.filter (· ≠ i), pairWeight v w i j :=
          (Finset.sum_subtype _ (fun j => by simp) _).symm
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j; simp [pairWeight]
        · simp [h]
  have cross (i j : Fin n) :
      pairWeight v w i j = (v i * v i) * (w j * w j) - (v i * w i) * (v j * w j) := by
    unfold pairWeight
    ring
  have factor (x y : Fin n → ℝ) :
      (∑ i, ∑ j, x i * y j) = (∑ i, x i) * (∑ j, y j) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ = ∑ p : Σ i : Fin n, {j : Fin n // j ≠ i}, pairWeight v w p.1 p.2.1 :=
      Fintype.sum_equiv (pairEmbeddingSigma n) _ _ (fun _ => rfl)
    _ = ∑ i, ∑ j : {j : Fin n // j ≠ i}, pairWeight v w i j.1 :=
      Fintype.sum_sigma (fun p : Σ i : Fin n, {j : Fin n // j ≠ i} => pairWeight v w p.1 p.2.1)
    _ = ∑ i, ∑ j, pairWeight v w i j := by simp only [sum_all]
    _ = _ := by
      simp_rw [cross, Finset.sum_sub_distrib, factor, dotProduct, pow_two]

/-- The exact two-slot formula, first in real coordinates. The
normalization is n(n-1), not n²: the two rows must be distinct. -/
theorem mixed_twoSlots_dotProduct (a b : Fin n) (hab : a ≠ b) (v w : Fin n → ℝ) :
    mixed (twoSlots a b v w) =
      ((v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let e := pairEmbedding a b hab
  let f (p : Fin 2 ↪ Fin n) := pairWeight v w (p 0) (p 1)
  rw [mixed, unnormalizedMixed_eq_perm_sum]
  calc
    _ = (∑ g : Equiv.Perm (Fin n), f (e.trans g.symm.toEmbedding)) / (n.factorial : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      exact selectedRows_twoSlots_det a b hab v w g
    _ = (∑ g : Equiv.Perm (Fin n), f (e.trans g.toEmbedding)) / (n.factorial : ℝ) := by
      congr 1
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun g => f (e.trans g.toEmbedding))
    _ = (∑ p : Fin 2 ↪ Fin n, f p) / (Fintype.card (Fin 2 ↪ Fin n) : ℝ) :=
      perm_average_pairEmbedding e f
    _ = _ := by
      change (∑ p : Fin 2 ↪ Fin n, pairWeight v w (p 0) (p 1)) / _ = _
      rw [sum_pairWeight]
      have hn : 1 ≤ n := by have := dimension_of_distinct_slots a b hab; omega
      simp [Fintype.card_embedding_eq, Nat.cast_sub hn, mul_comm]

private theorem coordinates_dotProduct (x y : EuclideanSpace ℝ (Fin n)) :
    (fun i => x i) ⬝ᵥ (fun i => y i) = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- R192 §2, the literal normalized identity for two rank-one slots and
identity in every other slot. Distinct labels certify n ≥ 2. -/
theorem mixed_twoSlots_norm (a b : Fin n) (hab : a ≠ b)
    (v w : EuclideanSpace ℝ (Fin n)) :
    mixed (twoSlots a b (fun i => v i) (fun i => w i)) =
      (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [mixed_twoSlots_dotProduct a b hab, coordinates_dotProduct, coordinates_dotProduct,
    coordinates_dotProduct, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem gram_pair_det (v w : EuclideanSpace ℝ (Fin n)) :
    (Matrix.gram ℝ (![v,w] : Fin 2 → EuclideanSpace ℝ (Fin n))).det =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫_ℝ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.gram_apply, real_inner_comm w v, pow_two]

/-- The deterministic strictness input: actual linear independence of
the two Euclidean vectors makes this mixed discriminant positive. -/
theorem mixed_twoSlots_pos (a b : Fin n) (hab : a ≠ b) (v w : EuclideanSpace ℝ (Fin n))
    (independent : LinearIndependent ℝ (![v,w] : Fin 2 → EuclideanSpace ℝ (Fin n))) :
    0 < mixed (twoSlots a b (fun i => v i) (fun i => w i)) := by
  have dimension := dimension_of_distinct_slots a b hab
  have realOne : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [mixed_twoSlots_norm a b hab, ← gram_pair_det]
  exact div_pos (Matrix.posDef_gram_of_linearIndependent independent).det_pos
    (mul_pos (by linarith) (sub_pos.mpr realOne))

end
end KiwiLean.R192.RankTwoMixedDiscriminant
