import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# R209: the distinct-index comparison of finite-field orders

The exact affine coordinates and the one-primary-cell bound in §4.1.
Arbitrary outer and inner permutations are allowed. The final theorem
bounds the length of an actual common increasing sequence in the two
lexicographic keys, hence the distinct-index permutation comparison.
-/

namespace KiwiLean.R209

/-- A letter is the triple used in the finite-field orders. -/
abbrev Letter (F : Type*) := F × F × F

section Affine

variable {F : Type*} [Field F]

def primary (i : F) (z : Letter F) : F := i ^ 2 * z.1 + i * z.2.1 + z.2.2

def secondary (i : F) (z : Letter F) : F := 2 * i * z.1 + z.2.1

/-- The bijection sending a letter to its primary value, secondary value,
and initial coordinate. Its inverse solves for y and then z. -/
def coordinates (i : F) : Letter F ≃ F × F × F where
  toFun z := (primary i z, secondary i z, z.1)
  invFun a :=
    let x := a.2.2
    let y := a.2.1 - 2 * i * x
    (x, y, a.1 - i ^ 2 * x - i * y)
  left_inv := by
    rintro ⟨x, y, z⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [secondary]
      ring
    · simp only [primary, secondary]
      ring
  right_inv := by
    rintro ⟨a, b, x⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [primary]
      ring
    · simp only [secondary]
      ring

/-- The two affine expressions in R209 equation (4), before forgetting carries. -/
theorem secondary_coordinates {i j : F} (different : i ≠ j) (z : Letter F) :
    secondary i z = (primary i z - primary j z) / (i - j) + (i - j) * z.1 ∧
      secondary j z = (primary i z - primary j z) / (i - j) - (i - j) * z.1 := by
  have nonzero : i - j ≠ 0 := sub_ne_zero.mpr different
  constructor <;> unfold primary secondary <;> field_simp [nonzero] <;> ring

/-- The sum of the two secondary values is constant inside a fixed primary cell. -/
theorem secondary_sum {i j : F} (different : i ≠ j) (z : Letter F) :
    secondary i z + secondary j z = 2 * ((primary i z - primary j z) / (i - j)) := by
  obtain ⟨left, right⟩ := secondary_coordinates different z
  rw [left, right]
  ring

/-- Inside a fixed cell, even one secondary value determines the letter. -/
theorem eq_of_cell_and_secondary {i j : F} (different : i ≠ j) {v w : Letter F}
    (hi : primary i v = primary i w) (hj : primary j v = primary j w)
    (hb : secondary i v = secondary i w) : v = w := by
  have xEq : v.1 = w.1 := by
    have same := hb
    rw [(secondary_coordinates different v).1, (secondary_coordinates different w).1, hi, hj] at same
    exact mul_left_cancel₀ (sub_ne_zero.mpr different) (add_left_cancel same)
  exact (coordinates i).injective (Prod.ext hi (Prod.ext hb xEq))

end Affine

section PrimeOrders

variable {p : ℕ} [Fact p.Prime]

/-- Literal lexicographic order key, with arbitrary rank bijections in the first
and last coordinates and the usual representative in the middle coordinate. -/
def orderKey (i : ZMod p) (outer inner : ZMod p ≃ Fin p) (z : Letter (ZMod p)) :
    Fin p ×ₗ (ℕ ×ₗ Fin p) :=
  toLex (outer (primary i z), toLex ((secondary i z).val, inner z.1))

theorem orderKey_injective (i : ZMod p) (outer inner : ZMod p ≃ Fin p) :
    Function.Injective (orderKey i outer inner) := by
  intro v w same
  have pair := toLex.injective same
  have tail := toLex.injective (congrArg Prod.snd pair)
  have primaryEq := outer.injective (congrArg Prod.fst pair)
  have secondaryEq : secondary i v = secondary i w := by
    have valEq : (secondary i v).val = (secondary i w).val := congrArg Prod.fst tail
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod p)) valEq
  have initialEq := inner.injective (congrArg Prod.snd tail)
  exact (coordinates i).injective (Prod.ext primaryEq (Prod.ext secondaryEq initialEq))

private theorem primaryRank_mono {i : ZMod p} {outer inner : ZMod p ≃ Fin p}
    {v w : Letter (ZMod p)} (ordered : orderKey i outer inner v ≤ orderKey i outer inner w) :
    outer (primary i v) ≤ outer (primary i w) := by
  exact Prod.Lex.monotone_fst _ _ ordered

private theorem secondaryRank_mono_in_cell {i : ZMod p} {outer inner : ZMod p ≃ Fin p}
    {v w : Letter (ZMod p)} (ordered : orderKey i outer inner v ≤ orderKey i outer inner w)
    (same : primary i v = primary i w) : (secondary i v).val ≤ (secondary i w).val := by
  unfold orderKey at ordered
  have tail := (Prod.Lex.toLex_le_toLex'.1 ordered).2 (congrArg outer same)
  exact (Prod.Lex.toLex_le_toLex'.1 tail).1

/-- Sum of the integer representatives of the two secondary values. -/
def secondaryScore (i j : ZMod p) (z : Letter (ZMod p)) : ℕ :=
  (secondary i z).val + (secondary j z).val

/-- A second distinct letter in the same cell, increasing in both orders,
must increase the sum of secondary representatives by at least p. -/
theorem cell_secondary_score_jumps {i j : ZMod p} (different : i ≠ j)
    {v w : Letter (ZMod p)} (distinct : v ≠ w)
    (hi : primary i v = primary i w) (hj : primary j v = primary j w)
    (bi : (secondary i v).val ≤ (secondary i w).val)
    (bj : (secondary j v).val ≤ (secondary j w).val) :
    secondaryScore i j v + p ≤ secondaryScore i j w := by
  have sumSame : secondary i v + secondary j v = secondary i w + secondary j w := by
    rw [secondary_sum different v, secondary_sum different w, hi, hj]
  have congruent : secondaryScore i j v ≡ secondaryScore i j w [MOD p] := by
    unfold secondaryScore Nat.ModEq
    simpa only [ZMod.val_add] using congrArg ZMod.val sumSame
  have increases : secondaryScore i j v < secondaryScore i j w := by
    unfold secondaryScore
    by_contra notIncreasing
    have equalBi : (secondary i v).val = (secondary i w).val := by omega
    have hsec : secondary i v = secondary i w := by
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod p)) equalBi
    exact distinct (eq_of_cell_and_secondary different hi hj hsec)
  exact congruent.add_le_of_lt increases

/-- Three distinct increasing matches cannot lie in a single fixed primary cell. -/
theorem no_three_in_cell {i j : ZMod p} (different : i ≠ j) {v w z : Letter (ZMod p)}
    (vw : v ≠ w) (wz : w ≠ z)
    (hivw : primary i v = primary i w) (hiwz : primary i w = primary i z)
    (hjvw : primary j v = primary j w) (hjwz : primary j w = primary j z)
    (bivw : (secondary i v).val ≤ (secondary i w).val)
    (biwz : (secondary i w).val ≤ (secondary i z).val)
    (bjvw : (secondary j v).val ≤ (secondary j w).val)
    (bjwz : (secondary j w).val ≤ (secondary j z).val) : False := by
  have first := cell_secondary_score_jumps different vw hivw hjvw bivw bjvw
  have second := cell_secondary_score_jumps different wz hiwz hjwz biwz bjwz
  have last : secondaryScore i j z < 2 * p := by
    unfold secondaryScore
    have hi := ZMod.val_lt (secondary i z)
    have hj := ZMod.val_lt (secondary j z)
    omega
  omega

/-- The formal one-cell statement: a common increasing sequence restricted
to two prescribed primary values has length at most two. -/
theorem common_in_one_cell_length_le_two {i j : ZMod p} (different : i ≠ j)
    {m : ℕ} (f : Fin m → Letter (ZMod p))
    (outerI innerI outerJ innerJ : ZMod p ≃ Fin p)
    (left : StrictMono (orderKey i outerI innerI ∘ f))
    (right : StrictMono (orderKey j outerJ innerJ ∘ f))
    (a b : ZMod p) (cell : ∀ s, primary i (f s) = a ∧ primary j (f s) = b) : m ≤ 2 := by
  by_contra tooMany
  let s : Fin m := ⟨0, by omega⟩
  let t : Fin m := ⟨1, by omega⟩
  let u : Fin m := ⟨2, by omega⟩
  have st : s < t := by change 0 < (1 : ℕ); decide
  have tu : t < u := by change 1 < (2 : ℕ); decide
  have leftST := (left st).le
  have leftTU := (left tu).le
  have rightST := (right st).le
  have rightTU := (right tu).le
  have iST := (cell s).1.trans (cell t).1.symm
  have iTU := (cell t).1.trans (cell u).1.symm
  have jST := (cell s).2.trans (cell t).2.symm
  have jTU := (cell t).2.trans (cell u).2.symm
  have fInjective : Function.Injective f :=
    fun _ _ h => left.injective (congrArg (orderKey i outerI innerI) h)
  exact no_three_in_cell different (fun h => st.ne (fInjective h)) (fun h => tu.ne (fInjective h))
    iST iTU jST jTU (secondaryRank_mono_in_cell leftST iST)
    (secondaryRank_mono_in_cell leftTU iTU) (secondaryRank_mono_in_cell rightST jST)
    (secondaryRank_mono_in_cell rightTU jTU)

private def primaryScore (i j : ZMod p) (outerI outerJ : ZMod p ≃ Fin p)
    (z : Letter (ZMod p)) : ℕ :=
  (outerI (primary i z)).val + (outerJ (primary j z)).val

private theorem cell_of_score_eq {i j : ZMod p} {outerI outerJ : ZMod p ≃ Fin p}
    {v w : Letter (ZMod p)}
    (left : outerI (primary i v) ≤ outerI (primary i w))
    (right : outerJ (primary j v) ≤ outerJ (primary j w))
    (same : primaryScore i j outerI outerJ v = primaryScore i j outerI outerJ w) :
    primary i v = primary i w ∧ primary j v = primary j w := by
  have leftVal : (outerI (primary i v)).val ≤ (outerI (primary i w)).val := left
  have rightVal : (outerJ (primary j v)).val ≤ (outerJ (primary j w)).val := right
  unfold primaryScore at same
  exact ⟨outerI.injective (Fin.ext (by omega)), outerJ.injective (Fin.ext (by omega))⟩

private theorem length_le_twice_range_of_two_step {m range : ℕ} (score : Fin m → ℕ)
    (inRange : ∀ s, score s < range)
    (step : ∀ a (ha : a + 2 < m), score ⟨a, by omega⟩ < score ⟨a + 2, ha⟩) :
    m ≤ 2 * range := by
  have lower : ∀ q (hq : 2 * q < m), q ≤ score ⟨2 * q, hq⟩ := by
    intro q
    induction q with
    | zero => intro _; exact Nat.zero_le _
    | succ q ih =>
        intro hq
        have previous := ih (by omega)
        have rises := step (2 * q) (by omega)
        have same : 2 * q + 2 = 2 * (q + 1) := by omega
        simpa only [same, Nat.succ_eq_add_one] using Nat.succ_le_of_lt (previous.trans_lt rises)
  by_contra tooLong
  have h : 2 * range < m := by omega
  exact (not_le_of_gt (inRange ⟨2 * range, h⟩)) (lower range h)

/-- The literal §4.1 distinct-index bound, retaining arbitrary primary
and innermost rank permutations for the two orders. -/
theorem common_in_distinct_orders_length_bound {i j : ZMod p} (different : i ≠ j)
    {m : ℕ} (f : Fin m → Letter (ZMod p))
    (outerI innerI outerJ innerJ : ZMod p ≃ Fin p)
    (left : StrictMono (orderKey i outerI innerI ∘ f))
    (right : StrictMono (orderKey j outerJ innerJ ∘ f)) :
    m ≤ 2 * (2 * p - 1) ∧ m < 4 * p := by
  let score := fun s => primaryScore i j outerI outerJ (f s)
  have inRange : ∀ s : Fin m, score s < 2 * p - 1 := by
    intro s
    have leftRange := (outerI (primary i (f s))).isLt
    have rightRange := (outerJ (primary j (f s))).isLt
    unfold score primaryScore
    omega
  have fInjective : Function.Injective f :=
    fun _ _ h => left.injective (congrArg (orderKey i outerI innerI) h)
  have rankI : Monotone fun s => outerI (primary i (f s)) :=
    fun _ _ order => primaryRank_mono (left.monotone order)
  have rankJ : Monotone fun s => outerJ (primary j (f s)) :=
    fun _ _ order => primaryRank_mono (right.monotone order)
  have scoreMono : Monotone score :=
    fun _ _ order => Nat.add_le_add (rankI order) (rankJ order)
  have twoAdvance : ∀ a (ha : a + 2 < m), score ⟨a, by omega⟩ < score ⟨a + 2, ha⟩ := by
    intro a ha
    let s : Fin m := ⟨a, by omega⟩
    let t : Fin m := ⟨a + 1, by omega⟩
    let u : Fin m := ⟨a + 2, ha⟩
    have st : s < t := by change a < a + 1; omega
    have tu : t < u := by change a + 1 < a + 2; omega
    change score s < score u
    by_contra notStrict
    have stLe := scoreMono st.le
    have tuLe := scoreMono tu.le
    have stEq : score s = score t := by omega
    have tuEq : score t = score u := by omega
    obtain ⟨iST, jST⟩ := cell_of_score_eq (rankI st.le) (rankJ st.le) stEq
    obtain ⟨iTU, jTU⟩ := cell_of_score_eq (rankI tu.le) (rankJ tu.le) tuEq
    exact no_three_in_cell different (fun h => st.ne (fInjective h)) (fun h => tu.ne (fInjective h))
      iST iTU jST jTU (secondaryRank_mono_in_cell (left st).le iST)
      (secondaryRank_mono_in_cell (left tu).le iTU) (secondaryRank_mono_in_cell (right st).le jST)
      (secondaryRank_mono_in_cell (right tu).le jTU)
  have bound := length_le_twice_range_of_two_step score inRange twoAdvance
  have hp : p.Prime := Fact.out
  exact ⟨bound, by have := hp.pos; omega⟩

end PrimeOrders

end KiwiLean.R209
