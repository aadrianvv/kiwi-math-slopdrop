import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Exact critical-hook separation in §6 of the ranked proof.  The finite range
is decided in the kernel; beyond 27 the conclusion follows by an induction
over the integer fourth powers, so no numerical logarithm or floating-point
comparison occurs. This module does not claim the representation-theoretic
restriction or trace estimates. -/
namespace KiwiLean.S0047.CriticalHook
open Nat

/-- Pair of consecutive involution numbers, by the singleton/transposition split. -/
def invPair : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 => let a:=invPair r; (a.2,a.2+(r+1)*a.1)

def involutionNumber (r : ℕ) : ℕ := (invPair r).1
@[simp] theorem involution_zero : involutionNumber 0=1 := rfl
@[simp] theorem involution_one : involutionNumber 1=1 := rfl
theorem involution_recurrence (r : ℕ) :
    involutionNumber (r+2) = involutionNumber (r+1)+(r+1)*involutionNumber r := rfl

/-- Area of the c missing shortest staircase diagonal hooks. -/
def diagonalCost (m c : ℕ) : ℕ := if m%2=0 then c*(2*c+1) else c*(2*c-1)

def armBudget (m r : ℕ) : ℕ :=
  let d:=(m+1)/2
  ((List.range d).map (fun c =>
    let e:=diagonalCost m c
    let u:=(r-e)/2
    if e≤r ∧ (r-e)%2=0 then (d-c-1+u).choose u else 0)).sum

def finiteTraceBound (m : ℕ) : ℕ :=
  ((List.range m).map fun r=>involutionNumber r * armBudget m r).sum

theorem finite_margin {m : ℕ} (a : 8≤m) (b : m≤27) :
    2*finiteTraceBound m < m.factorial := by
  interval_cases m <;> decide +kernel

/-- Iterating the measured branching growth produces the factorial lower
bound; recording the final two multiplicity totals then gives the half-factorial
bound for the single hook (not only the sum of neighboring hooks). -/
theorem ordinary_floor {m : ℕ} (hm : 2≤m) (A g : ℕ→ℕ)
    (base : 1≤A 0) (first : g 0≤A 0)
    (split : ∀k,k+1<m → A (k+1)=g (k+1)+g k)
    (grow : ∀k,k+1<m → (m-k)*A k≤A (k+1)) :
    m.factorial ≤ 2*g (m-1) := by
  have inv (k : ℕ) (hk:k<m) : m.factorial ≤ A k*(m-k).factorial := by
    induction k with
    | zero => simpa only [Nat.sub_zero,one_mul] using Nat.mul_le_mul_right m.factorial base
    | succ k ih =>
      have eq : m-k=(m-(k+1))+1 := by omega
      have fac : (m-k).factorial=(m-k)*(m-(k+1)).factorial := by
        conv_lhs => rw [eq,Nat.factorial_succ]
        rw [←eq]
      calc
        _ ≤ A k*(m-k).factorial := ih (by omega)
        _ = ((m-k)*A k)*(m-(k+1)).factorial := by rw [fac];ring
        _ ≤ _ := Nat.mul_le_mul_right _ (grow k hk)
  have last : m.factorial ≤ A (m-1) := by
    have H:=inv (m-1) (by omega)
    rwa [show m-(m-1)=1 by omega,Nat.factorial_one,Nat.mul_one] at H
  have link:=split (m-2) (by omega)
  have more:=grow (m-2) (by omega)
  rw [show m-2+1=m-1 by omega] at link more
  rw [show m-(m-2)=2 by omega] at more
  have bound : g (m-2)≤A (m-2) := by
    cases t:m-2 with
    | zero=>exact first
    | succ k=>have H:=split k (by omega);omega
  omega

/-- Integer comparison equivalent to the claimed fourth-power inequality. -/
theorem factorial_margin (m : ℕ) (h : 28≤m) :
    2^(7*m+4) < m^2 * m.factorial^2 := by
  induction m, h using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have step : 128≤(m+1)^2 := by nlinarith
    have grow : m^2 ≤ (m+1)^2 := by nlinarith
    calc
      2^(7*(m+1)+4) = 2^(7*m+4)*128 := by rw [show 7*(m+1)+4=(7*m+4)+7 by omega,pow_add]; rfl
      _ < (m^2 * m.factorial^2)*128 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = (m^2*128) * m.factorial^2 := by ring
      _ ≤ ((m+1)^2*(m+1)^2) * m.factorial^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul grow step)
      _ = (m+1)^2 * (m+1).factorial^2 := by rw [Nat.factorial_succ]; ring

theorem large_margin (m : ℕ) (hm : 28≤m) :
    2^(7*m+4) * ((m-1).factorial)^2 < m.factorial^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have H := factorial_margin (k+1) hm
  have K := Nat.mul_lt_mul_of_pos_right H (pow_pos (Nat.factorial_pos k) 2)
  change 2^(7*(k+1)+4)*k.factorial^2 < (k+1).factorial^4
  calc
    _ < (k+1)^2*(k+1).factorial^2*k.factorial^2 := K
    _ = _ := by simp only [Nat.factorial_succ]; ring

/-- If the ordinary hook lower bound and either actual trace estimate have
been constructed, then neither flip eigenspace can vanish. The quantitative
hypotheses are exactly those of §6, in integers. -/
theorem both_sectors {m s a : ℕ} (hm : 8≤m) (ord : m.factorial≤2*(s+a))
    (small : m≤27 → (s-a)+(a-s)≤finiteTraceBound m)
    (large : 28≤m → ((s-a)+(a-s))^4 ≤ 2^(7*m)*((m-1).factorial)^2) :
    0<s ∧ 0<a := by
  have gap : (s-a)+(a-s)<s+a := by
    by_cases sm : m≤27
    · have h:=finite_margin hm sm
      have j:=small sm
      omega
    · have big : 28≤m := by omega
      have F:=large_margin m big
      have H:=large big
      have Z : 16*((s-a)+(a-s))^4 < m.factorial^4 := by
        calc
          _ ≤ 16*(2^(7*m)*((m-1).factorial)^2) := Nat.mul_le_mul_left _ H
          _ = 2^(7*m+4)*((m-1).factorial)^2 := by rw [pow_add];ring
          _ < _ := F
      by_contra! contra
      have L : m.factorial^4 ≤ (2*((s-a)+(a-s)))^4 :=
        Nat.pow_le_pow_left (ord.trans (Nat.mul_le_mul_left _ contra)) 4
      rw [mul_pow] at L
      norm_num at L
      omega
  omega

#print axioms ordinary_floor
#print axioms finite_margin
#print axioms large_margin
#print axioms both_sectors
end KiwiLean.S0047.CriticalHook
