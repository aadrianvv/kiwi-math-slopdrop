import KiwiLean.R399.Maintenance
import KiwiLean.R399.StaticClusters
import KiwiLean.R399.Parameters

/-!
# R399 §§3–5: simultaneous predamping for all levels

The constants are chosen *before* the finite graph, and before its
higher-type partitions. No homogeneity or hereditary condition is needed.
The empty vertex set is included. We may pad the sequence with repetitions;
using the number of vertices as a length bound avoids logarithm conventions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

universe u v

/-- The expense is bounded on adjacent differences, so coarser additions
are not charged again at finer levels. The dummy last set is empty. -/
theorem ends_empty {V : Type*} (B : ℕ → Finset V) {m : ℕ}
    (hd : B (m+1) = ∅) (hcost : ∀ i < m, 4*(B (i+1)).card ≤
      (B i).card + 4*(B (i+2)).card) (hn : (B 0).card < 2^m) : B m = ∅ := by
  have half (i : ℕ) (hi : i ≤ m) : 2*(B (i+1)).card ≤ (B i).card := by
    refine Nat.decreasingInduction' (P := fun j => 2*(B (j+1)).card ≤ (B j).card) ?_ hi ?_
    · intro j hj _ ih
      change 2*(B (j+2)).card ≤ (B (j+1)).card at ih
      have := hcost j hj
      omega
    · simp [hd]
  have hpow (i : ℕ) (hi : i ≤ m) : 2^i*(B i).card ≤ (B 0).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half i (by omega))).trans (ih (by omega))
  apply card_eq_zero.mp
  by_contra! h
  have hh : 2^m ≤ 2^m*(B m).card := Nat.le_mul_of_pos_right _ (by omega)
  exact hn.not_ge (hh.trans (hpow m le_rfl))

/-- Uniform nested sets for every symmetric row system with linear
traces and a linearly bounded monotone refinement of its traces. -/
theorem simultaneous {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ q k : ℕ, 2 ≤ q ∧ 1 ≤ k ∧
      ∀ {V : Type u} {C : Type v} [Fintype V] (row : V → V → Prop)
        (P : Finset V → V → C), (∀ x y, row x y = row y x) →
        TraceBound row a → Refiner row P b →
        ∃ (m : ℕ) (B : ℕ → Finset V), B 0 = univ ∧ B m = ∅ ∧
          ∀ i < m, B (i+1) ⊆ B i ∧
            (4*q ≤ (B i).card → Damped row (P (B i)) (B (i+1)) k (32*b)) := by
  obtain ⟨q,k,w,hq,hk',hk,hw,hbudget⟩ := exists_parameters ha hb
  refine ⟨q,k,hq,hk,?_⟩
  intro V C _ row P hsym ht hr
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨0,fun _ => ∅,by ext x; exact (h.false x).elim,rfl,by simp⟩
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let m := Fintype.card V
  obtain ⟨B,hB,hstable⟩ := Maintained.exists_stable m q (32*b) hsym ht hr hk hw
  refine ⟨m,B,hB.start,ends_empty B hB.dummy ?_ ?_,
    fun i hi => ⟨hB.nested i hi.le,hstable i hi⟩⟩
  · intro i hi
    apply (hB.cert i hi).cost_bound hr hb hq hbudget
    intro X hX
    obtain ⟨U,hu,hc⟩ := exists_static_clusters row ha ht hq hX
    refine ⟨U,hu,?_⟩
    rw [hk']
    convert hc using 1
    ext x
    simp
  · rw [hB.start,card_univ]
    exact Nat.lt_two_pow_self

end KiwiLean.R399
