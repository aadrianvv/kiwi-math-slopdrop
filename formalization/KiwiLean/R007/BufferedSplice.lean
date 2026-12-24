import KiwiLean.R007.CrossedWings
import KiwiLean.R007.RobustCount

/-! # Pairing buffered wings in coarse charge bins

Equal first-wing masses are unnecessary. After splicing, the unchanged
wings record the amounts of padding required to restore the two exact
areas. Thus one can match masses within a whole square-root interval
without a multiplicity penalty.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

private def compensate {d : ℕ} (h : 0 < d) (r : ℕ) (a b : ArrayPair d) :=
  pad h (r + arrayMass a.1 - arrayMass b.1) a

private def crossAt {d : ℕ} (h : 0 < d) (r : ℕ) (a b : ArrayPair d) :=
  splice (compensate h r a b) (compensate h r b a)

private def undoAt {d : ℕ} (h : 0 < d) (r : ℕ) (a b : ArrayPair d) :
    ArrayPair d × ArrayPair d :=
  ((b.1, dec ⟨0,h⟩ (r + arrayMass b.1 - arrayMass a.2) a.1),
   (a.2, dec ⟨0,h⟩ (r + arrayMass a.2 - arrayMass b.1) b.2))

private def act (f : ∀ {d : ℕ}, 0 < d → ℕ → ArrayPair d → ArrayPair d →
    ArrayPair d × ArrayPair d) (r : ℕ) (z : DurfeeCode × DurfeeCode) :
    DurfeeCode × DurfeeCode :=
  if hd : 0 < z.1.d then
    if he : z.2.d = z.1.d then
      let p := f hd r z.1.counts (he ▸ z.2.counts)
      (⟨z.1.d,p.1⟩,⟨z.1.d,p.2⟩)
    else z
  else z

private theorem act_same (f : ∀ {d : ℕ}, 0 < d → ℕ → ArrayPair d → ArrayPair d →
    ArrayPair d × ArrayPair d) (r : ℕ) {d : ℕ} (hd : 0 < d) (a b : ArrayPair d) :
    act f r (⟨d,a⟩,⟨d,b⟩) = (⟨d,(f hd r a b).1⟩,⟨d,(f hd r a b).2⟩) := by
  simp [act,hd]

private theorem act_left (r : ℕ) (z : DurfeeCode × DurfeeCode) :
    act undoAt r (act crossAt r z) = z := by
  rcases z with ⟨⟨d,a⟩,⟨e,b⟩⟩
  by_cases hd : 0 < d
  · by_cases he : e = d
    · subst e
      rw [act_same _ r hd,act_same _ r hd]
      simp [crossAt,compensate,pad,splice,undoAt,dec_inc]
    simp [act,hd,he]
  simp [act,hd]

private theorem compensate_cut {d : ℕ} (hd : 0 < d) {L r : ℕ} {a b : ArrayPair d}
    (h : allowance L ⟨d,a⟩) (hb : L + arrayMass b.1 ≤ r + arrayMass a.1)
    (k : ℕ) (hk : k ≤ d) :
    cappedMass k a.1 ≤ cappedMass k (compensate hd r a b).2 := by
  rw [compensate,pad_cut]
  cases k with
  | zero => simp [cappedMass]
  | succ k =>
    rw [min_eq_right (by omega : 1 ≤ k+1),one_mul]
    exact (h _ hk).trans (Nat.add_le_add_left (show L ≤ _ by omega) _)

private theorem compensate_mass {d : ℕ} (hd : 0 < d) {m L r : ℕ} {a b : ArrayPair d}
    (h : sizeOfArrays d a = m) (hb : L + arrayMass b.1 ≤ r + arrayMass a.1) :
    d^2 + arrayMass (compensate hd r a b).2 + arrayMass b.1 = m + r := by
  have he := pad_area hd (r + arrayMass a.1 - arrayMass b.1) a
  change d^2 + arrayMass a.1 + arrayMass (compensate hd r a b).2 = _ at he
  rw [h] at he
  omega

def matched {m : ℕ} (L r : ℕ) (z : atArea m × atArea m) :=
  let u := z.1.val
  let v := z.2.val
  u.d = v.d ∧ allowance L u ∧ allowance L v ∧
  L + arrayMass v.counts.1 ≤ r + arrayMass u.counts.1 ∧
  L + arrayMass u.counts.1 ≤ r + arrayMass v.counts.1

abbrev Match (m L r : ℕ) := {z : atArea m × atArea m // matched L r z}
private def rawCross {m L r : ℕ} (z : Match m L r) :=
  act crossAt r (z.val.1.val,z.val.2.val)

private theorem cross_valid {m n L r : ℕ} (hm : 0 < m) (hen : m+r=n) (z : Match m L r) :
    (rawCross z).1.area = n ∧ (rawCross z).2.area = n ∧
      Dominates (rawCross z).1.shape (rawCross z).2.shape := by
  rcases z with ⟨⟨⟨⟨d,a⟩,ha⟩,⟨⟨e,b⟩,hb⟩⟩,he,h1,h2,h3,h4⟩
  change d = e at he
  subst e
  change sizeOfArrays d a = m at ha
  change sizeOfArrays d b = m at hb
  have hd : 0 < d := by
    cases d
    · simp [sizeOfArrays,arrayMass] at ha
      omega
    · omega
  change L + arrayMass b.1 ≤ r + arrayMass a.1 at h3
  change L + arrayMass a.1 ≤ r + arrayMass b.1 at h4
  have hx : (DurfeeCode.mk d (crossAt hd r a b).1).area = n :=
    (compensate_mass hd ha h3).trans hen
  have hy : (DurfeeCode.mk d (crossAt hd r a b).2).area = n := by
    change d^2 + arrayMass a.1 + arrayMass (compensate hd r b a).2 = n
    rw [Nat.add_right_comm]
    exact (compensate_mass hd hb h4).trans hen
  simp only [rawCross,act_same _ r hd]
  refine ⟨hx,hy,(pair_array_comparison _ _ (hx.trans hy.symm)).mpr ⟨?_,?_⟩⟩
  · intro k hk
    have H : k ≤ d := by simpa using hk
    simpa [DurfeeCode.rowTest,H,crossAt,splice,compensate,pad] using
      Nat.add_le_add_left (compensate_cut hd h1 h3 k H) (k*d)
  · intro k hk
    have H : k ≤ d := by simpa using hk
    simpa [DurfeeCode.colTest,H,crossAt,splice,compensate,pad] using
      Nat.add_le_add_left (compensate_cut hd h2 h4 k H) (k*d)

theorem matched_count {m n r : ℕ} (hm : 0 < m) (hen : m+r=n) (L : ℕ) :
    Nat.card (Match m L r) ≤ Nat.card (Ordered n) := by
  let f (z : Match m L r) : Ordered n :=
    ⟨(⟨_,(cross_valid hm hen z).1⟩,⟨_,(cross_valid hm hen z).2.1⟩),(cross_valid hm hen z).2.2⟩
  apply Nat.card_le_card_of_injective f
  intro u v e
  have he : rawCross u = rawCross v := congrArg (fun z : Ordered n =>
    (z.val.1.val,z.val.2.val)) e
  have ha := congrArg (act undoAt r) he
  rw [rawCross,rawCross,act_left,act_left] at ha
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst ha)) (Subtype.ext (congrArg Prod.snd ha)))

#print axioms matched_count
end KiwiLean.R007.Switch
