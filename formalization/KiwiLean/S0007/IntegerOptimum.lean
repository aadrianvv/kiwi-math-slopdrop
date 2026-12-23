import KiwiLean.S0007.Parameters
import Mathlib.Tactic

/-!
The exact optimal integer parameters conditional only on a loose balance
condition and optimality of the stated rational formula over barbell triples.
-/
namespace KiwiLean.S0007

theorem balance_improves {a b I : ℝ} (hI : 0 ≤ I)
    (ha : I/2+1 ≤ a) (hb : a+2 ≤ b) :
    objective a b I < objective (a+1) (b-1) I := by
  apply gain_improves <;> try linarith
  let x := a-I/2-1
  let y := b-a-2
  let z := I/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have h := balance_gain x y z hx hy hz
  have e1 : z+x+1 = a := by dsimp [x,z]; ring
  have e2 : z+x+y+3 = b := by dsimp [x,y,z]; ring
  have e3 : 2*z = I := by dsimp [z]; ring
  have e4 : z+x+2 = a+1 := by dsimp [x,z]; ring
  have e5 : z+x+y+2 = b-1 := by dsimp [x,y,z]; ring
  simpa only [e1,e2,e3,e4,e5] using h

theorem even_up_improves {k I : ℝ} (hk : 3 ≤ k) (hI : k+2 ≤ I) :
    objective k k I < objective (k+1) (k+1) (I-2) := by
  apply gain_improves <;> try linarith
  let x := k-3
  let y := I-k-2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := even_up_gain x y hx hy
  have e1 : x+3 = k := by dsimp [x]; ring
  have e2 : x+y+5 = I := by dsimp [x,y]; ring
  have e3 : x+4 = k+1 := by dsimp [x]; ring
  have e4 : x+y+3 = I-2 := by dsimp [x,y]; ring
  simpa only [e1,e2,e3,e4] using h

theorem even_down_improves {k I : ℝ} (hI : 2 ≤ I) (hk : I+2 ≤ k) :
    objective k k I < objective (k-1) (k-1) (I+2) := by
  apply gain_improves <;> try linarith
  let x := I-2
  let y := k-I-2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := even_down_gain x y hx hy
  have e1 : x+y+4 = k := by dsimp [x,y]; ring
  have e2 : x+2 = I := by dsimp [x]; ring
  have e3 : x+y+3 = k-1 := by dsimp [x,y]; ring
  have e4 : x+4 = I+2 := by dsimp [x]; ring
  simpa only [e1,e2,e3,e4] using h

theorem odd_down_improves {k I : ℝ} (hI : 3 ≤ I) (hk : I ≤ k) :
    objective k (k+1) I < objective k k (I+1) := by
  apply gain_improves <;> try linarith
  let x := I-3
  let y := k-I
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := odd_down_gain x y hx hy
  have e1 : x+y+3 = k := by dsimp [x,y]; ring
  have e2 : x+y+4 = k+1 := by dsimp [x,y]; ring
  have e3 : x+3 = I := by dsimp [x]; ring
  have e4 : x+4 = I+1 := by dsimp [x]; ring
  simpa only [e1,e2,e3,e4] using h

theorem odd_up_improves {k I : ℝ} (hk : 3 ≤ k) (hI : k+1 ≤ I) :
    objective k (k+1) I < objective (k+1) (k+1) (I-1) := by
  apply gain_improves <;> try linarith
  let x := k-3
  let y := I-k-1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := odd_up_gain x y hx hy
  have e1 : x+3 = k := by dsimp [x]; ring
  have e2 : x+4 = k+1 := by dsimp [x]; ring
  have e3 : x+y+4 = I := by dsimp [x,y]; ring
  have e4 : x+y+3 = I-1 := by dsimp [x,y]; ring
  simpa only [e1,e2,e3,e4] using h

def BarbellMax (a b I : ℕ) : Prop :=
  ∀ a' b' I' : ℕ, 0 < a' → 0 < b' → a'+b'+I' = a+b+I →
    objective a' b' I' ≤ objective a b I

theorem maximizing_parameters_ordered (a b I : ℕ) (hab : a ≤ b)
    (ha : 4 ≤ a) (hI : 4 ≤ I) (hnear : I+2 ≤ 2*a)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  have haR : (4:ℝ) ≤ a := by exact_mod_cast ha
  have hIR : (4:ℝ) ≤ I := by exact_mod_cast hI
  have hnearR : (I:ℝ)+2 ≤ 2*a := by exact_mod_cast hnear
  have hbal : b ≤ a+1 := by
    by_contra hbal
    have hb2 : a+2 ≤ b := by omega
    have hb2R : (a:ℝ)+2 ≤ b := by exact_mod_cast hb2
    have h := balance_improves (a:=a) (b:=b) (I:=I)
      (by linarith) (by linarith) hb2R
    have hc := hmax (a+1) (b-1) I (by omega) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hc
    exact (not_lt_of_ge hc) h
  have hsame : a = b := by
    by_contra hn
    have hb : b = a+1 := by omega
    subst b
    by_cases h : I ≤ a
    · have hR : (I:ℝ) ≤ a := by exact_mod_cast h
      have hh := odd_down_improves (k:=a) (I:=I) (by linarith) hR
      have hc := hmax a a (I+1) (by omega) (by omega) (by omega)
      push_cast at hc
      exact (not_lt_of_ge hc) hh
    · have h' : a+1 ≤ I := by omega
      have hR : (a:ℝ)+1 ≤ I := by exact_mod_cast h'
      have hh := odd_up_improves (k:=a) (I:=I) (by linarith) hR
      have hc := hmax (a+1) (a+1) (I-1) (by omega) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ I)] at hc
      push_cast at hc
      exact (not_lt_of_ge hc) hh
  subst b
  have hup : I ≤ a+1 := by
    by_contra h
    have h' : a+2 ≤ I := by omega
    have hR : (a:ℝ)+2 ≤ I := by exact_mod_cast h'
    have hh := even_up_improves (k:=a) (I:=I) (by linarith) hR
    have hc := hmax (a+1) (a+1) (I-2) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ I)] at hc
    push_cast at hc
    exact (not_lt_of_ge hc) hh
  have hdown : a ≤ I+1 := by
    by_contra h
    have h' : I+2 ≤ a := by omega
    have hR : (I:ℝ)+2 ≤ a := by exact_mod_cast h'
    have hh := even_down_improves (k:=a) (I:=I) (by linarith) hR
    have hc := hmax (a-1) (a-1) (I+2) (by omega) (by omega) (by omega)
    simp only [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, Nat.cast_add,
      Nat.cast_ofNat] at hc
    exact (not_lt_of_ge hc) hh
  constructor <;> omega

/-- All globally maximizing triples satisfying the stated loose balance
conditions have the precise eventual clique order in the manuscript. -/
theorem maximizing_parameters (a b I : ℕ)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hI : 4 ≤ I)
    (hna : I+2 ≤ 2*a) (hnb : I+2 ≤ 2*b)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  by_cases hab : a ≤ b
  · exact maximizing_parameters_ordered a b I hab ha hI hna hmax
  · have hmax' : BarbellMax b a I := by
      intro a' b' I' ha' hb' ht
      rw [objective_symm (b:ℝ) (a:ℝ)]
      exact hmax a' b' I' ha' hb' (by omega)
    have h := maximizing_parameters_ordered b a I (by omega) hb hI hnb hmax'
    omega

#print axioms maximizing_parameters

end KiwiLean.S0007
