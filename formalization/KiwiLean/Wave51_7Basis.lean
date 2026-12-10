module
public import KiwiLean.Wave51_7Resolution
public import KiwiLean.Wave51_7Normalization
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace KiwiLean.Wave51_7
open Resolution

/-- Bit zero represents colour zero at the left endpoint 4. -/
def address (x c : ℕ) := 4*(x-4)+c
def digit (x c : ℕ) : ℕ := 1 <<< address x c
def searchOrder (k : ℕ) : ℕ :=
  if k < 41 then 4+4*k else if k<81 then 6+4*(k-41) else 5+2*(k-81)

def earlier : ℕ → ℕ
  | 0 => 0
  | k+1 => if 2 ≤ k then earlier k ||| digit (searchOrder k) 2 else earlier k

/-- Clause constructors used by the DIMACS generator. All colours and indices in
the Schur and exclusion rules are checked; the two unit clauses break colour symmetry. -/
structure RuleBasis (v : Nat → Bool) : Prop where
  alo (x : Nat) : Holds v ⟨15 <<< address x 0, 0⟩
  amo (x a b : Nat) (ha : a < 4) (hb : b < 4) (ne : a ≠ b) :
    Holds v ⟨0, digit x a ||| digit x b⟩
  schur (x y c : Nat) (hx : 4 ≤ x) (hy : 4 ≤ y) (hs : x+y≤164) (hc : c<4) :
    Holds v ⟨0, digit x c ||| digit y c ||| digit (x+y) c⟩
  first : Holds v ⟨digit 4 0, 0⟩
  second : Holds v ⟨digit 8 1, 0⟩
  precedence (k : Nat) : Holds v ⟨earlier k, digit (searchOrder k) 3⟩

/-- Instructions for constructing the clauses on the proof boundary. Natural parameters
are independently checked below; a supplied instruction cannot add an arbitrary clause. -/
inductive Seed where
  | someColor (x : Nat)
  | exclusive (x a b : Nat)
  | noTriple (x y c : Nat)
  | anchorZero
  | anchorOne
  | firstOther (k : Nat)
  deriving Inhabited

def Seed.clause : Seed → Clause
  | .someColor x => ⟨15 <<< address x 0, 0⟩
  | .exclusive x a b => ⟨0, digit x a ||| digit x b⟩
  | .noTriple x y c => ⟨0, digit x c ||| digit y c ||| digit (x+y) c⟩
  | .anchorZero => ⟨digit 4 0,0⟩
  | .anchorOne => ⟨digit 8 1,0⟩
  | .firstOther k => ⟨earlier k,digit (searchOrder k) 3⟩

def Seed.allowed : Seed → Bool
  | .exclusive _ a b => decide (a<4 ∧ b<4 ∧ a≠b)
  | .noTriple x y c => decide (4≤x ∧ 4≤y ∧ x+y≤164 ∧ c<4)
  | _ => true

theorem Seed.sound {v : Nat → Bool} (basis : RuleBasis v) (s : Seed) (h : s.allowed = true) :
    Holds v s.clause := by
  cases s with
  | someColor x => exact basis.alo x
  | exclusive x a b =>
    obtain ⟨ha,hb,hn⟩ : a<4 ∧ b<4 ∧ a≠b := by simpa [Seed.allowed] using h
    exact basis.amo _ _ _ ha hb hn
  | noTriple x y c =>
    obtain ⟨hx,hy,hs,hc⟩ : 4≤x ∧ 4≤y ∧ x+y≤164 ∧ c<4 := by simpa [Seed.allowed] using h
    exact basis.schur _ _ _ hx hy hs hc
  | anchorZero => exact basis.first
  | anchorOne => exact basis.second
  | firstOther k => exact basis.precedence k

private theorem digit_self (x c : ℕ) : (digit x c).testBit (address x c) = true := by
  simp [digit,Nat.one_shiftLeft]

private theorem earlier_found (i k : ℕ) (hi : 2 ≤ i) (hk : i<k) :
    (earlier k).testBit (address (searchOrder i) 2) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [earlier,ite_eq_left (by omega)]
    by_cases he : i=k
    · subst k
      simp [Nat.testBit_or,digit_self]
    · simp [Nat.testBit_or,ih (by omega)]

theorem ruleBasis_of_quarter {color : ℕ → Fin 4} (h : QuarterSchurFree color) :
    ∃ v, RuleBasis v := by
  obtain ⟨c,hc,h4,h8,horder⟩ := normalize_by_first_other h searchOrder
  let v (i : ℕ) : Bool := decide ((c (i / 4 + 4)).val = i%4)
  have decode (x a : ℕ) (hx : 4 ≤ x) (ha : a < 4) :
      v (address x a) = decide ((c x).val = a) := by
    simp only [v,address]
    rw [show (4*(x-4)+a)/4+4=x by omega,show (4*(x-4)+a)%4=a by omega]
  refine ⟨v,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    let a := (c (x-4+4)).val
    have ha : a < 4 := (c _).isLt
    have hbit : (15 : ℕ).testBit a = true := by
      interval_cases a <;> decide
    refine ⟨address x a,Or.inl ⟨?_,?_⟩⟩
    · rw [Nat.testBit_shiftLeft]
      simp [address,hbit]
    · simp only [v,address]
      have hdiv : (4*(x-4)+a)/4+4 = x-4+4 := by omega
      have hmod : (4*(x-4)+a)%4 = a := by omega
      simp [hdiv,hmod,a]
  · intro x a b ha hb ne
    let z := x-4+4
    have haddress (i : ℕ) : address z i = address x i := by simp [z,address]
    by_cases he : (c z).val = a
    · exact ⟨address x b,Or.inr ⟨by simp [Nat.testBit_or,digit_self],
        by rw [←haddress,decode _ _ (by dsimp [z]; omega) hb]; simp [he,ne]⟩⟩
    · exact ⟨address x a,Or.inr ⟨by simp [Nat.testBit_or,digit_self],
        by rw [←haddress,decode _ _ (by dsimp [z]; omega) ha]; simp [he]⟩⟩
  · intro x y a hx hy hs ha
    by_cases he : (c x).val = a
    · by_cases he' : (c y).val = a
      · have hn : (c (x+y)).val ≠ a := fun hh =>
          hc x y hx hy hs (Fin.ext (he.trans he'.symm)) (Fin.ext (he.trans hh.symm))
        exact ⟨address (x+y) a,Or.inr ⟨by simp [Nat.testBit_or,digit_self],
          by rw [decode _ _ (by omega) ha]; simp [hn]⟩⟩
      · exact ⟨address y a,Or.inr ⟨by simp [Nat.testBit_or,digit_self],
          by rw [decode _ _ hy ha]; simp [he']⟩⟩
    · exact ⟨address x a,Or.inr ⟨by simp [Nat.testBit_or,digit_self],
        by rw [decode _ _ hx ha]; simp [he]⟩⟩
  · exact ⟨address 4 0,Or.inl ⟨digit_self ..,by rw [decode _ _ (by decide) (by decide),h4]; decide⟩⟩
  · exact ⟨address 8 1,Or.inl ⟨digit_self ..,by rw [decode _ _ (by decide) (by decide),h8]; decide⟩⟩
  · intro k
    have hx (j : ℕ) : 4 ≤ searchOrder j := by unfold searchOrder; split_ifs <;> omega
    by_cases h3 : c (searchOrder k) = 3
    · obtain ⟨i,hi,he⟩ := horder k h3
      have h2 : 2 ≤ i := by
        by_contra! hsmall
        interval_cases i <;> simp [searchOrder,h4,h8] at he
      exact ⟨address (searchOrder i) 2,Or.inl ⟨earlier_found i k h2 hi,
        by rw [decode _ _ (hx i) (by decide),he]; decide⟩⟩
    · exact ⟨address (searchOrder k) 3,Or.inr ⟨digit_self ..,by
        rw [decode _ _ (hx k) (by decide)]; simp [show (c (searchOrder k)).val ≠ 3 from fun h => h3 (Fin.ext h)]⟩⟩

#print axioms ruleBasis_of_quarter
end KiwiLean.Wave51_7
