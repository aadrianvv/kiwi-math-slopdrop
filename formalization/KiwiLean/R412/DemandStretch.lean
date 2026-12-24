import KiwiLean.R412.DemandCopies

/-!
# R412: the cost of suppressing unweighted replacement paths

The total stretch on two-step copies dominates twice their aggregate
stretch after suppression. Rounding the demands to the bounded copy
counts therefore loses at most a factor two in the average guarantee.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch
open SimpleGraph Finset

variable {X J : Type*} [Fintype J] [Nonempty J] {G : SimpleGraph X}
    (E : Edges G J) {w : J → ℕ} {Q : SimpleGraph (X ⊕ Fresh w)}

/-- Natural-number accounting before the final division. -/
theorem copy_payment (hw : ∀ j, 0 < w j) (hs : Q ≤ (expand E w).graph) (ht : Q.Connected) :
    2 * Fintype.card J * (∑ j, w j*(suppress Q).dist (E.src j) (E.dst j)) ≤
      (∑ j, w j) * ∑ k, (expand E w).stretch Q k := by
  let d (j : J) := (suppress Q).dist (E.src j) (E.dst j)
  let m := Fintype.card J
  let z := ∑ j, w j
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  have hh (j : J) : m*w j ≤ z*copies w j := (Nat.lt_mul_div_succ _ hz).le
  have hc : ∑ k : Fresh w, 2 * d k.1 = ∑ j, copies w j * (2*d j) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    change (∑ _y : Fin (copies w j), 2*d j) = _
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  have hle : ∑ k : Fresh w, 2*d k.1 ≤ ∑ k, (expand E w).stretch Q k :=
    sum_le_sum fun k _ => (expand E w).pair_bound hs ht k
  rw [hc] at hle
  apply le_trans _ (Nat.mul_le_mul_left z hle)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  change 2*m*(w j*d j) ≤ z*(copies w j*(2*d j))
  calc
    _ = m*w j*(2*d j) := by ring
    _ ≤ z*copies w j*(2*d j) := Nat.mul_le_mul_right _ (hh j)
    _ = _ := by ring

/-- A simple-graph average bound implies the integer-demand bound. -/
theorem demand_estimate (hw : ∀ j, 0 < w j) (hs : Q ≤ (expand E w).graph) (ht : Q.Connected)
    {B : ℝ} (hB : 0 ≤ B)
    (hav : let e := (expand E w).enumeration
           (∑ j, (Q.dist (e.src j) (e.dst j):ℝ)) ≤ Fintype.card (Fresh w × Bool) * B) :
    ∑ j, (w j:ℝ)*(suppress Q).dist (E.src j) (E.dst j) ≤ (∑ j, (w j:ℝ))*(2*B) := by
  have hh : (∑ k, ((expand E w).stretch Q k : ℝ)) ≤ Fintype.card (Fresh w × Bool)*B := by
    rw [← Nat.cast_sum,← (expand E w).total_stretch,Nat.cast_sum]
    exact hav
  have H := (Nat.cast_le (α := ℝ)).mpr (copy_payment E hw hs ht)
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at H
  have hc : (Fintype.card (Fresh w × Bool):ℝ) ≤ 4*Fintype.card J := by
    exact_mod_cast expanded_edges hw
  have hp : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(Fintype.card J:ℝ))
  apply H.trans
  calc
    _ ≤ (∑ j, (w j:ℝ)) * (4*Fintype.card J*B) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hc hB)) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ = _ := by ring

end KiwiLean.R412.Stretch
