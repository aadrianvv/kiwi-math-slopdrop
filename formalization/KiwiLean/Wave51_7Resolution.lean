module
public import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic.Basic

/-! Resolution with positive and negative literal sets encoded as natural-number masks.
The resolution pivot and all subset tests are checked by the kernel. -/
@[expose] public section
namespace KiwiLean.Wave51_7.Resolution

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited

def Holds (v : Nat → Bool) (c : Clause) : Prop := ∃ i,
  (c.pos.testBit i = true ∧ v i = true) ∨ (c.neg.testBit i = true ∧ v i = false)

def erase (mask i : Nat) : Nat := mask ^^^ (mask &&& (1 <<< i))

theorem bit_erase_away (m i j : Nat) (hn : j ≠ i) : (erase m i).testBit j = m.testBit j := by
  simp [erase,Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Ne.symm hn]

def resolve (i : Nat) (p q : Clause) : Clause :=
  ⟨erase p.pos i ||| q.pos, p.neg ||| erase q.neg i⟩

theorem resolve_sound {v : Nat → Bool} {p q : Clause} (i : Nat)
    (hp : Holds v p) (hq : Holds v q) : Holds v (resolve i p q) := by
  obtain ⟨a,ha | ha⟩ := hp
  · by_cases hi : a = i
    · subst a
      obtain ⟨b,hb | hb⟩ := hq
      · exact ⟨b,Or.inl ⟨by simp [resolve,Nat.testBit_or,hb.1],hb.2⟩⟩
      · have hbi : b ≠ i := fun he => by rw [he,ha.2] at hb; simp at hb
        exact ⟨b,Or.inr ⟨by simp [resolve,Nat.testBit_or,bit_erase_away _ _ _ hbi,hb.1],hb.2⟩⟩
    · exact ⟨a,Or.inl ⟨by simp [resolve,Nat.testBit_or,bit_erase_away _ _ _ hi,ha.1],ha.2⟩⟩
  · exact ⟨a,Or.inr ⟨by simp [resolve,Nat.testBit_or,ha.1],ha.2⟩⟩

def subset (p q : Clause) : Bool := (p.pos &&& q.pos == p.pos) && (p.neg &&& q.neg == p.neg)

theorem weaken {v : Nat → Bool} {p q : Clause} (h : subset p q = true) (hp : Holds v p) : Holds v q := by
  obtain ⟨h1,h2⟩ : p.pos &&& q.pos = p.pos ∧ p.neg &&& q.neg = p.neg := by simpa [subset] using h
  obtain ⟨i,hp|hn⟩ := hp
  · have he := congrArg (fun m : Nat => m.testBit i) h1
    exact ⟨i,Or.inl ⟨by simpa [Nat.testBit_and,hp.1] using he,hp.2⟩⟩
  · have he := congrArg (fun m : Nat => m.testBit i) h2
    exact ⟨i,Or.inr ⟨by simpa [Nat.testBit_and,hn.1] using he,hn.2⟩⟩

theorem empty_false {v : Nat → Bool} (h : Holds v ⟨0,0⟩) : False := by
  simp [Holds] at h

end KiwiLean.Wave51_7.Resolution
