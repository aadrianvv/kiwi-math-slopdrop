import KiwiLean.S0009.Coin
import Mathlib.MeasureTheory.Measure.Continuity

/-! Every stopping line has mass at most one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma stop_empty {A : Set Word} (h : Stop A) (e : [] ∈ A) : A = {[]} :=
  eq_singleton_iff_unique_mem.mpr ⟨e,fun w hw => h [] w e hw⟩

lemma stop_singleton (w : Word) : Stop {w} := by
  rintro u v (rfl : u=w) e
  have B : u++v = u++[] := by simpa using e
  exact List.append_cancel_left B

def branch (A : Set Word) (b : Bool) : Set Word := {w | b::w ∈ A}

lemma Stop.branch {A : Set Word} (h : Stop A) (b : Bool) : Stop (branch A b) :=
  fun u v hu hv => h (b::u) v hu hv

namespace Coin
variable (P : Coin)

lemma split {A : Set Word} (e : [] ∉ A) :
    P.law A = ENNReal.ofReal P.up * P.law (branch A true) +
      ENNReal.ofReal P.down * P.law (branch A false) := by
  let T (b : Bool) := (fun w : Word => [b]++w) '' branch A b
  have E : A = T true ∪ T false := by
    ext w
    rcases w with _|⟨b,w⟩
    · simp [e,T]
    cases b <;> simp [T,branch]
  have F : Disjoint (T true) (T false) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,_,rfl⟩ ⟨v,_,eq⟩
    simp at eq
  nth_rw 1 [E]
  rw [measure_union F (word_meas _)]
  unfold T
  rw [P.append,P.append]
  simp

lemma total_le : ENNReal.ofReal P.up + ENNReal.ofReal P.down ≤ 1 := by
  rw [←ENNReal.ofReal_add P.un P.dn]
  exact ENNReal.ofReal_le_one.mpr P.total

lemma stop_bounded (n : ℕ) {A : Set Word} (h : Stop A)
    (b : ∀ w ∈ A, w.length ≤ n) : P.law A ≤ 1 := by
  induction n generalizing A with
  | zero =>
    have g : A ⊆ {[]} := fun w hw => List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (b w hw))
    exact (measure_mono g).trans (by simp)
  | succ n ih =>
    by_cases q : [] ∈ A
    · simp [stop_empty h q]
    have K (a : Bool) := ih (h.branch a) (fun w hw =>
      Nat.le_of_succ_le_succ (b (a::w) hw))
    rw [P.split q]
    exact (add_le_add (mul_le_of_le_one_right bot_le (K true))
      (mul_le_of_le_one_right bot_le (K false))).trans (P.total_le)

lemma stop {A : Set Word} (h : Stop A) : P.law A ≤ 1 := by
  let T (n : ℕ) := {w : Word | w ∈ A ∧ w.length ≤ n}
  have E : A = ⋃ n, T n := by ext w; simp [T];exact fun _ => ⟨_,le_rfl⟩
  have M : Monotone T := fun _ _ p _ hw => ⟨hw.1,hw.2.trans p⟩
  rw [E,M.measure_iUnion]
  exact iSup_le fun n => P.stop_bounded n (h.subset fun _ hw => hw.1) (fun _ hw => hw.2)

lemma finite {A : Set Word} (h : Stop A) : P.law A ≠ ∞ :=
  ne_of_lt ((P.stop h).trans_lt ENNReal.one_lt_top)

lemma stop_real {A : Set Word} (h : Stop A) : P.law.real A ≤ 1 := by
  simpa only [measureReal_def, ENNReal.toReal_one] using
    (ENNReal.toReal_mono ENNReal.one_ne_top (P.stop h))

lemma chain_le {A : Set Word} (h : Stop A) (B : Word → Set Word) {r : ℝ≥0∞}
    (b : ∀ u ∈ A, P.law (B u) ≤ r) :
    P.law (chain A B) ≤ P.law A * r := by
  rw [P.chain_law h,P.full A,←ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun u => mul_le_mul_right (b _ u.property) _

lemma stop_prefix {A B : Set Word} (a : Stop A) (b : Stop B)
    (e : ∀ w ∈ B, ∃ u ∈ A, ∃ v, u++v=w) : P.law B ≤ P.law A := by
  let T (u : Word) := {v | u++v ∈ B}
  have h (u : Word) : Stop (T u) := fun v z hv hz =>
    b (u++v) z hv (by rw [List.append_assoc]; exact hz)
  have f : B ⊆ chain A T := by
    intro w hw
    obtain ⟨u,hu,v,rfl⟩ := e w hw
    exact ⟨u,hu,v,hw,rfl⟩
  exact (measure_mono f).trans ((P.chain_le a T (r := 1) (fun u _ => P.stop (h u))).trans
    (mul_one _).le)

end Coin
end KiwiLean.S0009
