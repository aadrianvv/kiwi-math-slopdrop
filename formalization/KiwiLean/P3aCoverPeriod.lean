module

public import KiwiLean.P3aCyclicCover

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# An eventual unique cover induces a finite cyclic tiling

Exponent zero makes each successive membership decision a function of the
preceding window of positions. Two windows of the same state on the unique
tail therefore give a repeating tail. Its residue classes give a cyclic
complement.
-/

@[expose] public section

namespace KiwiLean.P3a

private theorem mem_iff_no_nonzero_cover {B : Finset ℕ} {T : Set ℕ} {j : ℕ}
    (hzero : 0 ∈ B) (hmax : B.sup id ≤ j)
    (hcover : Nonempty (NatCoverRep B T j)) (huniq : Subsingleton (NatCoverRep B T j)) :
    j ∈ T ↔ ∀ i ∈ B, i ≠ 0 → j - i ∉ T := by
  constructor
  · intro ht i hi hne hti
    let r : NatCoverRep B T j :=
      ⟨i, hi, (Finset.le_sup (f := id) hi).trans hmax, hti⟩
    let r₀ : NatCoverRep B T j := ⟨0, hzero, Nat.zero_le j, by simpa using ht⟩
    exact hne (congrArg Subtype.val (@Subsingleton.elim _ huniq r r₀))
  · intro ht
    obtain ⟨r⟩ := hcover
    have he : r.val = 0 := by
      by_contra hne
      exact ht r.val r.property.1 hne r.property.2.2
    simpa [he] using r.property.2.2

private theorem advance_cover_window {B : Finset ℕ} {T : Set ℕ} {N a b : ℕ}
    (hzero : 0 ∈ B) (hcover : ∀ j, Nonempty (NatCoverRep B T j))
    (huniq : ∀ j ≥ N, Subsingleton (NatCoverRep B T j))
    (ha : N ≤ a) (hb : N ≤ b)
    (hstate : ∀ i ≤ B.sup id, a + i ∈ T ↔ b + i ∈ T) :
    ∀ i ≤ B.sup id, (a + 1) + i ∈ T ↔ (b + 1) + i ∈ T := by
  intro i hi
  by_cases hlt : i < B.sup id
  · have h1 : a + 1 + i = a + (i + 1) := by omega
    have h2 : b + 1 + i = b + (i + 1) := by omega
    rw [h1, h2]
    exact hstate (i + 1) (by omega)
  have he : i = B.sup id := by omega
  subst i
  let k := B.sup id + 1
  have ea : a + 1 + B.sup id = a + k := by dsimp [k]; omega
  have eb : b + 1 + B.sup id = b + k := by dsimp [k]; omega
  rw [ea, eb, mem_iff_no_nonzero_cover hzero (by dsimp [k]; omega) (hcover _)
    (huniq _ (by omega)), mem_iff_no_nonzero_cover hzero (by dsimp [k]; omega)
      (hcover _) (huniq _ (by omega))]
  have htest (i : ℕ) (hi : i ∈ B) (hne : i ≠ 0) :
      a + k - i ∈ T ↔ b + k - i ∈ T := by
    have himax := Finset.le_sup (f := id) hi
    change i ≤ B.sup id at himax
    have ea' : a + k - i = a + (k - i) := by dsimp [k]; omega
    have eb' : b + k - i = b + (k - i) := by dsimp [k]; omega
    rw [ea', eb']
    exact hstate (k - i) (by dsimp [k]; omega)
  exact ⟨fun h i hi hn hti => h i hi hn ((htest i hi hn).mpr hti),
    fun h i hi hn hti => h i hi hn ((htest i hi hn).mp hti)⟩

/-- Every finite-excess cover by a finite exponent set containing zero
has a periodic tail. -/
theorem eventually_periodic_of_finiteExcessCover {B : Finset ℕ} {T : Set ℕ}
    (hzero : 0 ∈ B) (h : FiniteExcessCover B T) :
    ∃ S m : ℕ, 0 < m ∧ ∀ j ≥ S, j ∈ T ↔ j + m ∈ T := by
  classical
  obtain ⟨hcover, N, huniq⟩ := h
  let state (a : ℕ) : Fin (B.sup id + 1) → Bool :=
    fun i => decide (N + a + i.val ∈ T)
  obtain ⟨a, b, hne, hstate⟩ := Finite.exists_ne_map_eq_of_infinite state
  have repeatPair (a b : ℕ) (hab : a < b) (hs : state a = state b) :
      ∃ S m : ℕ, 0 < m ∧ ∀ j ≥ S, j ∈ T ↔ j + m ∈ T := by
    have windows (t : ℕ) : ∀ i ≤ B.sup id, N + a + t + i ∈ T ↔ N + b + t + i ∈ T := by
      induction t with
      | zero =>
        intro i hi
        have hh := congrFun hs ⟨i, by omega⟩
        change decide (N + a + i ∈ T) = decide (N + b + i ∈ T) at hh
        simpa only [Nat.add_zero] using decide_eq_decide.mp hh
      | succ t ih =>
        simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using
          advance_cover_window hzero hcover huniq (a := N + a + t) (b := N + b + t)
            (by omega) (by omega) ih
    refine ⟨N + a, b - a, by omega, fun j hj => ?_⟩
    have hj1 : N + a + (j - (N + a)) + 0 = j := by omega
    have hj2 : N + b + (j - (N + a)) + 0 = j + (b - a) := by omega
    simpa only [hj1, hj2] using windows (j - (N + a)) 0 (Nat.zero_le _)
  exact (lt_or_gt_of_ne hne).elim (fun hab => repeatPair a b hab hstate)
    (fun hba => repeatPair b a hba hstate.symm)

private theorem mem_reduce_to_first_period {T : Set ℕ} {S m : ℕ}
    (hperiod : ∀ j ≥ S, j ∈ T ↔ j + m ∈ T) {j : ℕ} (hj : S ≤ j) :
    S + (j - S) % m ∈ T ↔ j ∈ T := by
  have iterate (a : ℕ) (ha : S ≤ a) (k : ℕ) : a ∈ T ↔ a + m * k ∈ T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (hperiod (a + m * k) (ha.trans (Nat.le_add_right _ _)))
  have he : S + (j - S) % m + m * ((j - S) / m) = j := by
    rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hj]
  simpa only [he] using iterate (S + (j - S) % m) (Nat.le_add_right _ _) ((j - S) / m)

/-- An eventual unique cover gives a finite cyclic tiling by taking the
residues of its periodic tail. -/
theorem tilesFiniteCyclic_of_finiteExcessCover {B : Finset ℕ} {T : Set ℕ}
    (hzero : 0 ∈ B) (h : FiniteExcessCover B T) :
    TilesFiniteCyclic B := by
  classical
  obtain ⟨S, m, hm, hperiod⟩ := eventually_periodic_of_finiteExcessCover hzero h
  obtain ⟨hcover, N, huniq⟩ := h
  have : NeZero m := ⟨hm.ne'⟩
  let C : Finset (ZMod m) := Finset.univ.filter fun r => S + (r - (S : ZMod m)).val ∈ T
  have hmem (t : ℕ) (ht : S ≤ t) : (t : ZMod m) ∈ C ↔ t ∈ T := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.cast_sub ht,
      ZMod.val_natCast]
    exact mem_reduce_to_first_period hperiod ht
  let base := max N S + B.sup id
  let large (r : ZMod m) : ℕ := base + (r - (base : ZMod m)).val
  have hlarge (r : ZMod m) : base ≤ large r := Nat.le_add_right _ _
  have hcast (r : ZMod m) : (large r : ZMod m) = r := by
    unfold large
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm, sub_add_cancel]
  have hN (r : ZMod m) : N ≤ large r :=
    (le_max_left N S).trans ((Nat.le_add_right _ _).trans (hlarge r))
  have hS (r : ZMod m) {i : ℕ} (hi : i ∈ B) : S ≤ large r - i := by
    have hb : i ≤ B.sup id := Finset.le_sup (f := id) hi
    have hs := le_max_right N S
    have hl := hlarge r
    dsimp [base] at hl
    omega
  have hle (r : ZMod m) {i : ℕ} (hi : i ∈ B) : i ≤ large r :=
    (Finset.le_sup (f := id) hi).trans
      ((Nat.le_add_left (B.sup id) (max N S)).trans (hlarge r))
  let toCover (r : ZMod m) (p : B × C) (hp : residueSum m B C p = r) :
      NatCoverRep B T (large r) := by
    refine ⟨p.1.val, p.1.property, hle r p.1.property, ?_⟩
    apply (hmem _ (hS r p.1.property)).mp
    rw [Nat.cast_sub (hle r p.1.property), hcast r, ← hp]
    change (p.1.val : ZMod m) + p.2.val - p.1.val ∈ C
    rw [add_sub_cancel_left]
    exact p.2.property
  refine ⟨m, hm, C, ?_, ?_⟩
  · intro p q he
    let r := residueSum m B C p
    have hc : toCover r p rfl = toCover r q he.symm :=
      @Subsingleton.elim _ (huniq _ (hN r)) _ _
    have hi : p.1 = q.1 :=
      Subtype.ext (congrArg (fun x : NatCoverRep B T (large r) => x.val) hc)
    refine Prod.ext hi (Subtype.ext ?_)
    change (p.1.val : ZMod m) + p.2.val = (q.1.val : ZMod m) + q.2.val at he
    rw [hi] at he
    exact add_left_cancel he
  · intro r
    obtain ⟨i⟩ := hcover (large r)
    let c : C := ⟨(large r - i.val : ℕ),
      (hmem _ (hS r i.property.1)).mpr i.property.2.2⟩
    refine ⟨(⟨i.val, i.property.1⟩, c), ?_⟩
    change (i.val : ZMod m) + ((large r - i.val : ℕ) : ZMod m) = r
    rw [← Nat.cast_add, Nat.add_sub_of_le i.property.2.1, hcast r]

/-- The finite-excess condition and cyclic tiling are equivalent for an
exponent set containing zero. -/
theorem finiteExcessCover_iff_tilesFiniteCyclic {B : Finset ℕ} (hzero : 0 ∈ B) :
    (∃ T : Set ℕ, FiniteExcessCover B T) ↔ TilesFiniteCyclic B :=
  ⟨fun ⟨_, hT⟩ => tilesFiniteCyclic_of_finiteExcessCover hzero hT,
    exists_finiteExcessCover_of_tilesFiniteCyclic hzero⟩

#print axioms eventually_periodic_of_finiteExcessCover
#print axioms finiteExcessCover_iff_tilesFiniteCyclic

end KiwiLean.P3a
