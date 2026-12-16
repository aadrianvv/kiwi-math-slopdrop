import KiwiLean.R552.MatchingPartition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.BigOperators

/-! # Negative real zeros of the actual finite-graph matching polynomial

This is the elementary upper-half-plane proof of Heilmann–Lieb in
TRANSFER §1.  At activity -1/z², the scaled ratio of two successive
vertex deletions is z minus a sum of reciprocal ratios. The induction
keeps all graphs on the original finite type, with deleted vertices
isolated, and does not assume any real-rootedness theorem.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
def complexMatchingValue (w : ℂ) : ℂ :=
  (matchingPolynomial G).eval₂ (Nat.castRingHom ℂ) w

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem complexMatchingValue_zero : complexMatchingValue G 0 = 1 := by
  simp [complexMatchingValue]

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem complexMatchingValue_bot (w : ℂ) :
    complexMatchingValue (⊥ : SimpleGraph V) w = 1 := by simp [complexMatchingValue]

theorem complexMatchingValue_vertex_partition (w : ℂ) (v : V) :
    complexMatchingValue G w = complexMatchingValue (avoidVertices G {v}) w +
      w*∑ u ∈ G.neighborFinset v, complexMatchingValue (avoidVertices G {v,u}) w := by
  unfold complexMatchingValue
  rw [matchingPolynomial_vertex_partition G v]
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_finsetSum]

omit [DecidableRel G.Adj] in
theorem complexMatchingValue_upperHalfPlane_ne_zero {z : ℂ} (hz : 0 < z.im) :
    complexMatchingValue G (-1/z^2) ≠ 0 := by
  let w : ℂ := -1/z^2
  let Z (A : Finset V) := complexMatchingValue (avoidVertices G A) w
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hz
    exact (lt_irrefl _ hz)
  let P (n : ℕ) : Prop := ∀ A : Finset V, Fintype.card V-A.card = n →
    Z A ≠ 0 ∧ ∀ v ∉ A, 0 < (z*Z A/Z (insert v A)).im
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn
      have hR (v : V) (hv : v ∉ A) : 0 < (z*Z A/Z (insert v A)).im := by
        let B := insert v A
        let F := avoidVertices G A
        let N := F.neighborFinset v
        have hBcard : B.card = A.card+1 := Finset.card_insert_of_notMem hv
        have hBsup : B.card ≤ Fintype.card V := Finset.card_le_univ B
        have hBlt : Fintype.card V-B.card < n := by omega
        obtain ⟨hB,hBpos⟩ := ih (Fintype.card V-B.card) hBlt B rfl
        have hSet : A∪{v} = B := by ext u; simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
        have hSet' (u : V) : A∪{v,u} = insert u B := by
          ext y; simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
        have hPart : Z A = Z B + w*∑ u ∈ N, Z (insert u B) := by
          simpa only [Z,N,F,avoidVertices_union,hSet,hSet'] using complexMatchingValue_vertex_partition F w v
        let R (u : V) := z*Z B/Z (insert u B)
        have hPos (u : V) (hu : u ∈ N) : 0 < (R u).im := by
          have a : F.Adj v u := (F.mem_neighborFinset _ _).mp hu
          have h : u ∉ B := by
            intro huu
            rcases Finset.mem_insert.mp huu with hEq | hIn
            · exact a.1.ne hEq.symm
            · exact a.2.2 hIn
          exact hBpos u h
        have hEq : z*Z A/Z B = z + ∑ u ∈ N, -(R u)⁻¹ := calc
          _ = z+(z*w/Z B)*(∑ u ∈ N, Z (insert u B)) := by rw [hPart]; field_simp [hB]
          _ = z+∑ u ∈ N, (z*w/Z B)*Z (insert u B) := by rw [Finset.mul_sum]
          _ = _ := by
            apply congrArg (z+·)
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [R,inv_div,w]
            field_simp [hz0,hB]
        change 0 < (z*Z A/Z B).im
        rw [hEq,Complex.add_im,Complex.im_sum]
        apply add_pos_of_pos_of_nonneg hz
        refine Finset.sum_nonneg fun u hu => ?_
        rw [Complex.neg_im,Complex.inv_im]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hPos u hu).le)
          (Complex.normSq_nonneg _))
      refine ⟨?_,hR⟩
      by_cases hA : A = Finset.univ
      · have hF : avoidVertices G A = ⊥ := by
          ext v u
          simp [avoidVertices,hA]
        simpa only [Z,hF,complexMatchingValue_bot] using (one_ne_zero : (1:ℂ) ≠ 0)
      · obtain ⟨v,hv⟩ : ∃ v : V, v ∉ A := by
          by_contra nh
          push Not at nh
          exact hA (Finset.eq_univ_of_forall nh)
        intro hZ
        have h := hR v hv
        rw [hZ,mul_zero,zero_div,Complex.zero_im] at h
        exact lt_irrefl _ h
  have h := (hP (Fintype.card V)) ∅ (by simp)
  simpa only [Z,avoidVertices_empty,w] using h.1

omit [DecidableRel G.Adj] in
theorem complexMatchingValue_root_negative {w : ℂ} (hW : complexMatchingValue G w = 0) :
    ∃ r : ℝ, r < 0 ∧ w = (r:ℂ) := by
  have hw : w ≠ 0 := by
    intro h
    rw [h,complexMatchingValue_zero] at hW
    exact one_ne_zero hW
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-w⁻¹) (show (0:ℕ) < 2 by norm_num)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp [hw] at hz
  have he : -1/z^2 = w := by rw [hz]; field_simp [hw]
  have hIm : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h' : 0 < (-z).im := by rw [Complex.neg_im]; exact neg_pos.mpr h
      have hh := complexMatchingValue_upperHalfPlane_ne_zero G h'
      have hs : (-z)^2 = z^2 := by ring
      rw [hs,he] at hh
      exact (hh hW).elim
    · exact h
    · exact ((complexMatchingValue_upperHalfPlane_ne_zero G h) (by rwa [he])).elim
  have hEq : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hIm]
  have hr0 : z.re ≠ 0 := fun h => hz0 (hEq.trans (by simp [h]))
  let r : ℝ := -1/z.re^2
  have hrNeg : r < 0 := div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hr0)
  refine ⟨r,hrNeg,?_⟩
  rw [← he,hEq]
  simp only [r,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_pow]

#print axioms complexMatchingValue_root_negative

end KiwiLean.R552
