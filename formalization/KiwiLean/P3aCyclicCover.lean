module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic

/-!
# Lifting a cyclic complement to a finite-excess cover

For the exponent set in P3a, lift a cyclic complement periodically to the
nonnegative integers. Every position at least the largest exponent already
has a unique covering pair. Add the initially uncovered positions themselves
to the lift, using exponent zero to cover them. New pairs cannot affect
positions at least twice the largest exponent.
-/

@[expose] public section

namespace KiwiLean.P3a

/-- A covering pair for a position, encoded by its first summand. -/
def NatCoverRep (B : Finset ℕ) (T : Set ℕ) (j : ℕ) :=
  {i : ℕ // i ∈ B ∧ i ≤ j ∧ j - i ∈ T}

/-- The encoded covering pair agrees with the ordered pair of summands. -/
def natCoverRepEquivPairs (B : Finset ℕ) (T : Set ℕ) (j : ℕ) :
    NatCoverRep B T j ≃ {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ T ∧ p.1 + p.2 = j} where
  toFun i := ⟨(i.val, j - i.val), i.property.1, i.property.2.2,
    Nat.add_sub_of_le i.property.2.1⟩
  invFun p := by
    rcases p with ⟨⟨i, t⟩, hi, ht, he⟩
    change i + t = j at he
    have hs : j - i = t := by omega
    exact ⟨i, hi, by omega, hs.symm ▸ ht⟩
  left_inv i := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨i, t⟩, hi, ht, he⟩
    apply Subtype.ext
    change (i, j - i) = (i, t)
    change i + t = j at he
    congr
    omega

/-- Every position has a covering pair, with uniqueness from a cutoff onward. -/
def FiniteExcessCover (B : Finset ℕ) (T : Set ℕ) : Prop :=
  (∀ j, Nonempty (NatCoverRep B T j)) ∧
    ∃ N : ℕ, ∀ j ≥ N, Subsingleton (NatCoverRep B T j)

/-- Reduce an exponent and add a residue of the proposed cyclic complement. -/
def residueSum (m : ℕ) (B : Finset ℕ) (C : Finset (ZMod m)) (p : B × C) : ZMod m :=
  (p.1.val : ZMod m) + p.2.val

/-- A cyclic tiling means that every residue is the sum of exactly one pair. -/
def CyclicTiling (m : ℕ) (B : Finset ℕ) (C : Finset (ZMod m)) : Prop :=
  Function.Bijective (residueSum m B C)

/-- The exponent set tiles a cyclic group of some positive finite order. -/
def TilesFiniteCyclic (B : Finset ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ C : Finset (ZMod m), CyclicTiling m B C

/-- Take all nonnegative positions with residues in the complement. -/
def periodicLift {m : ℕ} (C : Finset (ZMod m)) : Set ℕ :=
  {t | (t : ZMod m) ∈ C}

/-- Add exactly the positions that had no covering pair in the initial segment. -/
def patchInitialHoles (B : Finset ℕ) (T : Set ℕ) : Set ℕ :=
  T ∪ {t | t < B.sup id ∧ ¬ Nonempty (NatCoverRep B T t)}

private theorem exponent_le_max {B : Finset ℕ} {i : ℕ} (hi : i ∈ B) :
    i ≤ B.sup id :=
  Finset.le_sup (f := id) hi

private theorem periodicLift_has_cover {m : ℕ} {B : Finset ℕ} {C : Finset (ZMod m)}
    (hsurj : Function.Surjective (residueSum m B C)) {j : ℕ} (hj : B.sup id ≤ j) :
    Nonempty (NatCoverRep B (periodicLift C) j) := by
  obtain ⟨⟨i, c⟩, he⟩ := hsurj (j : ZMod m)
  have hi := (exponent_le_max i.property).trans hj
  refine ⟨⟨i.val, i.property, hi, ?_⟩⟩
  change ((j - i.val : ℕ) : ZMod m) ∈ C
  change (i.val : ZMod m) + c.val = (j : ZMod m) at he
  rw [Nat.cast_sub hi, ← he, add_sub_cancel_left]
  exact c.property

private theorem periodicLift_unique {m : ℕ} {B : Finset ℕ} {C : Finset (ZMod m)}
    (hinj : Function.Injective (residueSum m B C)) (j : ℕ) :
    Subsingleton (NatCoverRep B (periodicLift C) j) := by
  let castPair (i : NatCoverRep B (periodicLift C) j) : B × C :=
    (⟨i.val, i.property.1⟩, ⟨(j - i.val : ℕ), i.property.2.2⟩)
  have hsum (i : NatCoverRep B (periodicLift C) j) :
      residueSum m B C (castPair i) = (j : ZMod m) := by
    change (i.val : ZMod m) + ((j - i.val : ℕ) : ZMod m) = (j : ZMod m)
    rw [← Nat.cast_add, Nat.add_sub_of_le i.property.2.1]
  constructor
  intro i i'
  exact Subtype.ext (congrArg (fun p : B × C => p.1.val)
    (hinj ((hsum i).trans (hsum i').symm)))

/-- A finite cyclic tiling gives the finite-excess cover used in the digit construction. -/
theorem finiteExcessCover_of_cyclicTiling {m : ℕ}
    {B : Finset ℕ} {C : Finset (ZMod m)} (hzero : 0 ∈ B)
    (htile : CyclicTiling m B C) :
    FiniteExcessCover B (patchInitialHoles B (periodicLift C)) := by
  classical
  constructor
  · intro j
    by_cases hcover : Nonempty (NatCoverRep B (periodicLift C) j)
    · obtain ⟨i⟩ := hcover
      exact ⟨⟨i.val, i.property.1, i.property.2.1, Or.inl i.property.2.2⟩⟩
    · have hlt : j < B.sup id := lt_of_not_ge
        (fun hj => hcover (periodicLift_has_cover htile.2 hj))
      refine ⟨⟨0, hzero, Nat.zero_le j, ?_⟩⟩
      rw [Nat.sub_zero]
      exact Or.inr ⟨hlt, hcover⟩
  · refine ⟨B.sup id + B.sup id, fun j hj => ⟨fun i i' => ?_⟩⟩
    let unpatch (i : NatCoverRep B (patchInitialHoles B (periodicLift C)) j) :
        NatCoverRep B (periodicLift C) j :=
      ⟨i.val, i.property.1, i.property.2.1, by
        rcases i.property.2.2 with ht | ht
        · exact ht
        · have hlt : j - i.val < B.sup id := ht.1
          have hi := exponent_le_max i.property.1
          have hle := i.property.2.1
          omega⟩
    apply Subtype.ext
    change (unpatch i).val = (unpatch i').val
    exact congrArg Subtype.val
      (@Subsingleton.elim _ (periodicLift_unique htile.1 j) (unpatch i) (unpatch i'))

/-- Exponent zero and a finite cyclic tiling suffice for a finite-excess cover. -/
theorem exists_finiteExcessCover_of_tilesFiniteCyclic {B : Finset ℕ}
    (hzero : 0 ∈ B) (htile : TilesFiniteCyclic B) :
    ∃ T : Set ℕ, FiniteExcessCover B T := by
  obtain ⟨_, _, C, hc⟩ := htile
  exact ⟨patchInitialHoles B (periodicLift C), finiteExcessCover_of_cyclicTiling hzero hc⟩

#print axioms natCoverRepEquivPairs
#print axioms finiteExcessCover_of_cyclicTiling
#print axioms exists_finiteExcessCover_of_tilesFiniteCyclic

end KiwiLean.P3a
