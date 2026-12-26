import KiwiLean.S0047.FinitePieriVerticalInversion
import TauCeti.Combinatorics.Young.Interlacing

/-! The finite list gate used by vertical-strip inversion reads precisely the
original interlacing predicate on Young diagrams, including the first large
row. Rows past the explicit finite cut are zero by their actual column heights. -/
namespace KiwiLean.S0047.BlockSkew.Pieri
open Finset YoungDiagram
noncomputable section
open scoped Classical
variable {A : Type*} [AddCommGroup A]

def read (q : YoungDiagram) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, L+1 => q.rowLen i :: read q (i+1) L

def segment (q s : YoungDiagram) : ℕ → ℕ → Prop
  | _, 0 => True
  | i, L+1 => (q.rowLen (i+1) ≤ s.rowLen i ∧ s.rowLen i ≤ q.rowLen i) ∧ segment q s (i+1) L

theorem finite_readout (q s : YoungDiagram) (a : A) (i L : ℕ) :
    gate a (q.rowLen i) (read s i L) (read q (i+1) L) = if segment q s i L then a else 0 := by
  induction L generalizing i with
  | zero => simp [read,gate,segment]
  | succ L ih =>
    by_cases h : q.rowLen (i+1) ≤ s.rowLen i ∧ s.rowLen i ≤ q.rowLen i
    · simp [read,gate,segment,h,ih]
    · simp [read,gate,segment,h]

theorem segment_iff (q s : YoungDiagram) (i L : ℕ) : segment q s i L ↔
    ∀ j<L, q.rowLen ((i+j)+1) ≤ s.rowLen (i+j) ∧ s.rowLen (i+j) ≤ q.rowLen (i+j) := by
  induction L generalizing i with
  | zero => simp [segment]
  | succ L ih =>
    rw [segment,ih]
    constructor
    · rintro ⟨h0,h⟩ j hj
      cases j with
      | zero => simpa only [Nat.add_zero] using h0
      | succ j =>
        have e : i+(j+1)=(i+1)+j := by omega
        simpa only [e] using h j (by omega)
    · intro h
      constructor
      · simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ _)
      · intro j hj
        have e : i+(j+1)=(i+1)+j := by omega
        simpa only [e] using h (j+1) (by omega)

theorem true_interlacing_gate (q s : YoungDiagram) (L : ℕ) (hq : q.colLen 0≤L+1)
    (hs : s.colLen 0≤L) (a : A) :
    gate a (q.rowLen 0) (read s 0 L) (read q 1 L) = if q.InterlacedBy s then a else 0 := by
  rw [finite_readout]
  have e : segment q s 0 L ↔ q.InterlacedBy s := by
    rw [segment_iff,interlacedBy_iff]
    simp only [Nat.zero_add]
    constructor
    · intro h j
      by_cases hj : j<L
      · exact h j hj
      · have qz : q.rowLen (j+1)=0 := rowLen_eq_zero_of_colLen_le (by omega)
        have sz : s.rowLen j=0 := rowLen_eq_zero_of_colLen_le (by omega)
        simp only [qz,sz,le_refl,Nat.zero_le,and_self]
    · exact fun h j _ => h j
  rw [e]

theorem read_sum (q : YoungDiagram) (i L : ℕ) :
    (read q i L).sum = ∑ j ∈ range L, q.rowLen (i+j) := by
  induction L generalizing i with
  | zero => simp [read]
  | succ L ih =>
    rw [read,List.sum_cons,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have e : i+1+j=i+(j+1) := by omega
    rw [e]

theorem first_actual (q : YoungDiagram) (L : ℕ) (h : q.colLen 0≤L+1) :
    q.card-(read q 1 L).sum = q.rowLen 0 := by
  have E := card_eq_sum_range_rowLen q h
  rw [Finset.sum_range_succ'] at E
  have S : (read q 1 L).sum=∑ j ∈ range L,q.rowLen (j+1) := by
    rw [read_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm 1 j])
  omega

#print axioms true_interlacing_gate
#print axioms first_actual
end
end KiwiLean.S0047.BlockSkew.Pieri
