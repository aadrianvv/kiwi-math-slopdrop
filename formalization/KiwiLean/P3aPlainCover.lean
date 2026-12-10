module

public import KiwiLean.P3aCyclicCover
public import KiwiLean.P3aDigitTiling
public import KiwiLean.P3aFiber

/-! The common-set construction from a finite-excess cover, with a count at every target. -/
@[expose] public section
namespace KiwiLean.P3a

open Finset

private abbrev IndexedCopy (B : Finset ℕ) (T : Set ℕ) (j : ℕ) :=
  {i : B // i.val ≤ j ∧ j - i.val ∈ T}

private def copyEquiv (B : Finset ℕ) (T : Set ℕ) (j : ℕ) :
    IndexedCopy B T j ≃ NatCoverRep B T j where
  toFun i := ⟨i.val.val, i.val.property, i.property⟩
  invFun i := ⟨⟨i.val, i.property.1⟩, i.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Choose one primary copy at every position of a finite-excess cover. -/
@[no_expose] noncomputable def digitCoverWithCutoff {B : Finset ℕ} {T : Set ℕ} (N : ℕ)
    (cover : ∀ j, Nonempty (NatCoverRep B T j))
    (unique : ∀ j ≥ N, Subsingleton (NatCoverRep B T j)) :
    DigitCover (fun i : B => i.val) T := by
  let primary (j : ℕ) : IndexedCopy B T j := (copyEquiv B T j).symm (Classical.choice (cover j))
  refine ⟨primary, N, ?_⟩
  intro j hj i hi hT
  have he : (⟨i, hi, hT⟩ : IndexedCopy B T j) = primary j :=
    (copyEquiv B T j).injective ((unique j hj).elim _ _)
  exact congrArg Subtype.val he

theorem digitCoverWithCutoff_cutoff {B : Finset ℕ} {T : Set ℕ} (N : ℕ)
    (cover : ∀ j, Nonempty (NatCoverRep B T j))
    (unique : ∀ j ≥ N, Subsingleton (NatCoverRep B T j)) :
    (digitCoverWithCutoff N cover unique).cutoff = N := by rfl

private def extraSlotByPosition {B : Finset ℕ} {T : Set ℕ}
    (C : DigitCover (fun i : B => i.val) T) :
    ExtraSlot C ≃ Σ j : Fin C.cutoff, {i : IndexedCopy B T j.val // i ≠ C.primary j.val} where
  toFun p := ⟨p.val.1, ⟨⟨p.val.2, p.property.1, p.property.2.1⟩,
    fun h => p.property.2.2 (congrArg Subtype.val h)⟩⟩
  invFun q := ⟨(q.1, q.2.val.val), q.2.val.property.1, q.2.val.property.2,
    fun h => q.2.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_nonprimary {B : Finset ℕ} {T : Set ℕ} (j : ℕ)
    (i : IndexedCopy B T j) :
    Nat.card {a : IndexedCopy B T j // a ≠ i} = Nat.card (NatCoverRep B T j) - 1 := by
  classical
  let : Fintype (IndexedCopy B T j) := Fintype.ofFinite _
  have h := Fintype.card_subtype_compl (fun a : IndexedCopy B T j => a = i)
  rw [Fintype.card_subtype_eq] at h
  rw [Nat.card_eq_fintype_card, h, ← Nat.card_eq_fintype_card, Nat.card_congr (copyEquiv B T j)]

/-- The total excess counts the covering copies other than one primary copy per position. -/
theorem card_extraSlot_eq_excess {B : Finset ℕ} {T : Set ℕ}
    (C : DigitCover (fun i : B => i.val) T) :
    Fintype.card (ExtraSlot C) =
      ∑ j ∈ range C.cutoff, (Nat.card (NatCoverRep B T j) - 1) := by
  classical
  let fibre (j : Fin C.cutoff) := {i : IndexedCopy B T j.val // i ≠ C.primary j.val}
  let : ∀ j : Fin C.cutoff, Fintype (fibre j) := fun _ => Fintype.ofFinite _
  rw [Fintype.card_congr (extraSlotByPosition C), Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [← Nat.card_eq_fintype_card, card_nonprimary]


private theorem sum_extraSlot_by_position {B : Finset ℕ} {T : Set ℕ}
    (C : DigitCover (fun i : B => i.val) T) (f : ℕ → ℕ) :
    (∑ p : ExtraSlot C, f p.val.1.val) =
      ∑ j ∈ range C.cutoff, (Nat.card (NatCoverRep B T j) - 1) * f j := by
  classical
  let fibre (j : Fin C.cutoff) := {i : IndexedCopy B T j.val // i ≠ C.primary j.val}
  let : ∀ j : Fin C.cutoff, Fintype (fibre j) := fun _ => Fintype.ofFinite _
  calc
    _ = ∑ p : Σ j : Fin C.cutoff, fibre j, f p.1.val :=
      ((extraSlotByPosition C).symm.sum_comp (fun p : ExtraSlot C => f p.val.1.val)).symm
    _ = ∑ j : Fin C.cutoff, (Nat.card (NatCoverRep B T j.val) - 1) * f j.val := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      change (∑ _ : fibre j, f j.val) = _
      rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, card_nonprimary]
      simp only [Nat.cast_id]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => (Nat.card (NatCoverRep B T j) - 1) * f j) C.cutoff

/-- The onset cost of the plain radix construction is its positional finite excess. -/
noncomputable def plainCoverOnset (b : ℕ) (B : Finset ℕ) (T : Set ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ range N, (Nat.card (NatCoverRep B T j) - 1) * ((b - 1) * b^j)

open Classical in
private theorem extraOnset_plainCover {b : ℕ} {B : Finset ℕ} {T : Set ℕ}
    (C : DigitCover (fun i : B => i.val) T) (hb : 1 < b) :
    extraOnset (extraCost (b := b) C) = plainCoverOnset b B T C.cutoff := by
  classical
  let greatest (_ : ExtraSlot C) : Fin b := ⟨b-1, by omega⟩
  rw [plainCoverOnset, ← sum_extraSlot_by_position C (fun j => (b-1)*b^j)]
  apply le_antisymm
  · apply Finset.sup_le
    intro g _
    change (∑ p, (g p).val * b^p.val.1.val) ≤ ∑ p : ExtraSlot C, (b-1)*b^p.val.1.val
    apply sum_le_sum
    intro p _
    exact Nat.mul_le_mul_right _ (by have := (g p).isLt; omega)
  · exact le_sup (s := univ) (f := extraCost C) (b := greatest) (mem_univ _)


private theorem repCount_digitCover_iff {b : ℕ} {B : Finset ℕ} {T : Set ℕ}
    (hb : 1 < b) (C : DigitCover (fun i : B => i.val) T) (n : ℕ) :
    repCount (fun i : B => b^i.val) (digitSet b T) n =
      b ^ (∑ j ∈ range C.cutoff, (Nat.card (NatCoverRep B T j) - 1)) ↔
      plainCoverOnset b B T C.cutoff ≤ n := by
  classical
  rw [← extraOnset_plainCover C hb, ← card_extraSlot_eq_excess C]
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    (repCount_eq_full_iff (w := fun i : B => b^i.val) (A := digitSet b T)
      (digitSplit C hb) (extraCost C) (digitSplit_value C hb) n)

/-- For the common base-b digit set, the count reaches its eventual value exactly at the
positional finite-excess cost. The count is for ordered tuples with weights indexed by B. -/
theorem repCount_plainCover_iff {b : ℕ} {B : Finset ℕ} {T : Set ℕ}
    (hb : 1 < b) (N : ℕ) (cover : ∀ j, Nonempty (NatCoverRep B T j))
    (unique : ∀ j ≥ N, Subsingleton (NatCoverRep B T j)) (n : ℕ) :
    repCount (fun i : B => b^i.val) (digitSet b T) n =
      b ^ (∑ j ∈ range N, (Nat.card (NatCoverRep B T j) - 1)) ↔
      plainCoverOnset b B T N ≤ n := by
  simpa only [digitCoverWithCutoff_cutoff] using
    repCount_digitCover_iff hb (digitCoverWithCutoff N cover unique) n

/-- Every finite-excess cover gives the plain digit construction with eventual count equal
to the base raised to the total excess. -/
theorem repCount_finiteExcessCover_eventually {b : ℕ} {B : Finset ℕ} {T : Set ℕ}
    (hb : 1 < b) (h : FiniteExcessCover B T) :
    ∃ N, (∀ j ≥ N, Subsingleton (NatCoverRep B T j)) ∧
      ∀ n ≥ plainCoverOnset b B T N,
        repCount (fun i : B => b^i.val) (digitSet b T) n =
          b ^ (∑ j ∈ range N, (Nat.card (NatCoverRep B T j) - 1)) := by
  obtain ⟨cover, N, unique⟩ := h
  exact ⟨N, unique, fun n hn => (repCount_plainCover_iff hb N cover unique n).mpr hn⟩

#print axioms repCount_plainCover_iff
#print axioms repCount_finiteExcessCover_eventually

end KiwiLean.P3a
