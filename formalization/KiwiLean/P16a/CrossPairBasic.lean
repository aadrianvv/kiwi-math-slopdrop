module

public import KiwiLean.P16a.ColorsPairs
public import KiwiLean.P16a.Support
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Removing a very large prime from a crossover label. In the terminal
case, the constituent containing that prime has no other unreserved prime. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Finset Real
open scoped Nat.Prime
variable {ι : Type} [DecidableEq ι] {E F : Finset ι} {P : ι → Finset ℕ}
    {n t X : ℕ} {D d : ℝ} {i : Bool}

noncomputable def tail (d : ℝ) (P : ι → Finset ℕ) (j : ι) :=
  (P j).filter fun p : ℕ => exp (d+10000) < p

noncomputable def paired (d : ℝ) (P : ι → Finset ℕ) (x : ι → ℕ) (e : ι × ι) :=
  (tail d P e.1 ∪ tail d P e.2).erase (x e.1)

def admissible (i : Bool) (n X : ℕ) (A : Finset ℕ) : Prop :=
  if i then ∃ B C : Finset ℕ, A = B ∪ C ∧ (∏ p ∈ B, p) ≤ n/(X+1) ∧ (∏ p ∈ C, p) ≤ n/(X+1)
  else (∏ p ∈ A, p) ≤ n

omit [DecidableEq ι] in
theorem tail_sub (d : ℝ) (P : ι → Finset ℕ) (j : ι) : tail d P j ⊆ P j :=
  filter_subset _ _

private theorem log_subset {A B : Finset ℕ} (hp : A ⊆ Nat.primesLE X)
    (hb : B ⊆ A) : ∑ p ∈ B, log p ≤ ∑ p ∈ A, log p :=
  sum_le_sum_of_subset_of_nonneg hb fun _ h _ =>
    log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE (hp h)).one_le)

theorem product_log {A : Finset ℕ} (hp : A ⊆ Nat.primesLE X)
    (hm : ∏ p ∈ A, p ≤ n) : ∑ p ∈ A, log p ≤ log n := by
  have hpos (p : ℕ) (h : p ∈ A) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (hp h)).pos
  rw [← log_prod (fun p h => (hpos p h).ne')]
  exact log_le_log (prod_pos hpos) (by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hm)

theorem terminal_log {A : Finset ℕ} (hp : A ⊆ Nat.primesLE X)
    (hm : ∏ p ∈ A, p ≤ n/(X+1)) (hX : log n/3+D-100 ≤ log (X+1:ℝ)) :
    ∑ p ∈ A, log p ≤ log n-(log n/3+D)+100 := by
  have hprod := (Nat.le_div_iff_mul_le (by omega : 0 < X+1)).mp hm
  have hpos (p : ℕ) (h : p ∈ A) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (hp h)).pos
  have hmul := Nat.cast_le (α := ℝ) |>.mpr hprod
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] at hmul
  have hlog := log_le_log (mul_pos (prod_pos hpos) (by positivity)) hmul
  rw [log_mul (prod_pos hpos).ne' (by positivity), log_prod (fun p h => (hpos p h).ne')] at hlog
  linarith only [hlog,hX]

private theorem two_logs {A : Finset ℕ} {x y : ℕ} (hp : A ⊆ Nat.primesLE X)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    log x + log y ≤ ∑ p ∈ A, log p := by
  have h := log_subset hp (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [sum_pair hne] at h
  exact h

private theorem terminal_remove {Q A B : Finset ℕ} {x : ℕ}
    (hp : A ∪ B ⊆ Nat.primesLE X)
    (hA : ∑ p ∈ A, log p ≤ log n-(log n/3+D)+100)
    (hB : ∑ p ∈ B, log p ≤ log n-(log n/3+D)+100)
    (hs : Q ⊆ A ∪ B) (hx : x ∈ A) (hx' : log n/3+0.8*D < log x)
    (hq : ∀ p ∈ Q, log n/3-1.25*D+10000 ≤ log p) (hD : 10^8 ≤ D) :
    ∑ p ∈ Q.erase x, log p ≤ log n-(log n/3+D)+100 := by
  refine (log_subset (subset_union_right.trans hp) ?_).trans hB
  intro p h
  obtain ⟨hne,hp'⟩ := mem_erase.mp h
  rcases mem_union.mp (hs hp') with h'|h'
  · have hh := two_logs (subset_union_left.trans hp) h' hx hne
    linarith only [hh,hA,hx',hq p hp',hD]
  · exact h'

omit [DecidableEq ι] in
theorem remainder {j : ι} {x : ℕ} (hD : 10^8 ≤ D)
    (hX : log n/3+D-100 ≤ log (X+1:ℝ))
    (hd : d = if i then log n/3-1.25*D else log n/3-D)
    (hp : P j ⊆ Nat.primesLE X) (ha : admissible i n X (P j))
    (hc : 3 ≤ (tail d P j).card) (hx : x ∈ tail d P j)
    (hx' : log n/3 + 0.8*D < log x) :
    (∀ p ∈ (tail d P j).erase x, log p ≤ log n/3+0.8*D) ∧
    (∑ p ∈ (tail d P j).erase x, log p) ≤
      (if i then log n-(log n/3+D)+100 else log n-(log n/3+0.8*D)) := by
  let Q := tail d P j
  have hq : Q ⊆ P j := tail_sub _ _ _
  have hlo (p) (h : p ∈ Q) : d+10000 ≤ log p :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (hp (hq h))).pos)).mpr
      (mem_filter.mp h).2.le
  have hsum : (∑ p ∈ Q.erase x, log p) ≤
      (if i then log n-(log n/3+D)+100 else log n-(log n/3+0.8*D)) := by
    cases i
    · have h := (log_subset hp hq).trans (product_log hp ha)
      rw [← add_sum_erase Q (fun p : ℕ => log p) hx] at h
      simp only [Bool.false_eq_true,ite_false]
      linarith only [h,hx']
    · simp only [admissible,ite_true] at ha hd ⊢
      obtain ⟨A,B,hAB,hA,hB⟩ := ha
      rw [hAB] at hp hq
      have h₁ := terminal_log (subset_union_left.trans hp) hA hX
      have h₂ := terminal_log (subset_union_right.trans hp) hB hX
      rw [hd] at hlo
      rcases mem_union.mp (hq hx) with h | h
      · exact terminal_remove hp h₁ h₂ hq h hx' hlo hD
      · rw [union_comm] at hp hq
        exact terminal_remove hp h₂ h₁ hq h hx' hlo hD
  refine ⟨?_,hsum⟩
  intro p h
  have hbig : 0 < ((Q.erase x).erase p).card := by
    have := card_erase_add_one hx
    have := card_erase_add_one h
    unfold Q
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hbig
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have hh := two_logs ((erase_subset x Q).trans (hq.trans hp)) hy h hne
  have hl := hlo y (mem_erase.mp hy).2
  cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hd hsum <;> linarith only [hh,hl,hsum,hd,hD]

end KiwiLean.P16a.Cross
