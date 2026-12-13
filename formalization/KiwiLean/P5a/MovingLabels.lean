module

public import KiwiLean.P5a.MovingPieces
public import KiwiLean.P5a.DenseScanOccupation

/-!
# Spatial labels for dense comparisons of moving targets

At a fixed subdivision level each parent contributes a consecutive group
of labels. The enclosing clock repeats on the group. The smaller clock is
the clipped enlargement corresponding to the label's position in the group.
-/

@[expose] public section
namespace KiwiLean.P5a.MovingPieces

open Finset

noncomputable section

def parentLabel (A : ℕ → ℤ) (m j i : ℕ) : Finset ℤ :=
  Ico (A (i / 2^j)) (A (i / 2^j) + ((2^m : ℕ) : ℤ))

def enlargedLabel (A : ℕ → ℤ) (m j i : ℕ) : Finset ℤ :=
  enlarged (A (i / 2^j)) (2^(m-j)) (2^j) (i % 2^j)

variable {m j N H n : ℕ} {r : ℤ} {A : ℕ → ℤ} {K : ℝ → ℝ}

/-- The subdivision lands exactly at the right endpoint of the parent. -/
theorem edge_pow (a : ℤ) (hjm : j ≤ m) :
    edge a (2^(m-j)) (2^j) = a + ((2^m : ℕ) : ℤ) := by
  rw [edge, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hjm]

theorem parentLabel_eq (A : ℕ → ℤ) (m j i : ℕ) :
    ∃ l : ℤ, parentLabel A m j i = Ico l (l + ((2^m : ℕ) : ℤ)) :=
  ⟨A (i / 2^j), rfl⟩

theorem parentLabel_at (A : ℕ → ℤ) (m p : ℕ) {u : ℕ} (hu : u < 2^j) :
    parentLabel A m j (p * 2^j + u) = Ico (A p) (A p + ((2^m : ℕ) : ℤ)) := by
  rw [parentLabel, Nat.mul_comm p, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
    Nat.div_eq_of_lt hu, add_zero]

theorem enlargedLabel_at (A : ℕ → ℤ) (m p : ℕ) {u : ℕ} (hu : u < 2^j) :
    enlargedLabel A m j (p * 2^j + u) = enlarged (A p) (2^(m-j)) (2^j) u := by
  rw [enlargedLabel, Nat.mul_comm p, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
    Nat.div_eq_of_lt hu, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

theorem parentLabel_card (A : ℕ → ℤ) (m j i : ℕ) :
    (parentLabel A m j i).card = 2^m := by
  rw [parentLabel, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

theorem enlargedLabel_card (A : ℕ → ℤ) (m j i : ℕ) :
    2^(m-j) ≤ (enlargedLabel A m j i).card :=
  (enlarged_card _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))).1

theorem parentLabel_nonempty (A : ℕ → ℤ) (m j i : ℕ) :
    (parentLabel A m j i).Nonempty := by
  rw [← card_pos, parentLabel_card]
  exact Nat.pow_pos (by decide)

theorem enlargedLabel_nonempty (A : ℕ → ℤ) (m j i : ℕ) :
    (enlargedLabel A m j i).Nonempty :=
  card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_le (enlargedLabel_card A m j i))

theorem enlargedLabel_subset (A : ℕ → ℤ) (hjm : j ≤ m) (i : ℕ) :
    enlargedLabel A m j i ⊆ parentLabel A m j i := by
  rw [parentLabel, ← edge_pow _ hjm]
  exact enlarged_subset _ _ _ _

theorem parentLabel_card_le (A : ℕ → ℤ) (m j i : ℕ) :
    ((2^m : ℕ) : ℝ) ≤ ((2^j : ℕ) : ℝ) * (parentLabel A m j i).card := by
  rw [parentLabel_card]
  exact_mod_cast Nat.le_mul_of_pos_left (2^m) (Nat.pow_pos (n := j) (by decide : 0 < 2))

theorem enlargedLabel_card_le (A : ℕ → ℤ) (hjm : j ≤ m) (i : ℕ) :
    ((2^m : ℕ) : ℝ) ≤ ((2^j : ℕ) : ℝ) * (enlargedLabel A m j i).card := by
  have h := Nat.mul_le_mul_left (2^j) (enlargedLabel_card A m j i)
  rw [← pow_add, Nat.add_sub_of_le hjm] at h
  exact_mod_cast h

/-- Repeating every parent clock for its subblocks preserves the ordered
occupation bound. -/
theorem parentLabel_orderedBound (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ) (j : ℕ)
    (hH : 0 < H)
    (hA : ∀ p < N, Ico (A p) (A p + ((2^m : ℕ) : ℤ)) ⊆ Ico r (r+H))
    (hord : ∀ p k, p < k → k < N → A p + ((2^m : ℕ) : ℤ) ≤ A k) :
    DenseScan.OrderedBound (fun i t => blockClock K (parentLabel A m j i) (S t))
      (N * 2^j) n (occupation K S n r H) := by
  have hdiv : ∀ i < N * 2^j, i / 2^j < N :=
    fun _ hi => (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr hi
  refine DenseScan.OrderedBound.of_blocks hK S hH
    (fun i _ => parentLabel_nonempty A m j i) (fun i hi => hA _ (hdiv i hi)) ?_
  intro i k hik hk
  rcases (Nat.div_le_div_right (c := 2^j) hik.le).eq_or_lt with he | he
  · exact .inl (by rw [parentLabel, parentLabel, he])
  · refine .inr fun x hx y hy => ?_
    exact (mem_Ico.mp hx).2.le.trans ((hord _ _ he (hdiv k hk)).trans (mem_Ico.mp hy).1)

theorem parentLabel_orderedBound_of_le (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ) (j : ℕ)
    (hH : 0 < H)
    (hA : ∀ p < N, Ico (A p) (A p + ((2^m : ℕ) : ℤ)) ⊆ Ico r (r+H))
    (hord : ∀ p k, p < k → k < N → A p + ((2^m : ℕ) : ℤ) ≤ A k)
    {D : ℝ} (hD : occupation K S n r H ≤ D) :
    DenseScan.OrderedBound (fun i t => blockClock K (parentLabel A m j i) (S t))
      (N * 2^j) n D :=
  fun l u hb ho => (parentLabel_orderedBound hK S j hH hA hord l u hb ho).trans hD

end
end KiwiLean.P5a.MovingPieces
