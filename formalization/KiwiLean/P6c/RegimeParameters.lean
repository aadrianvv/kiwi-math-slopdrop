import Mathlib

/-! Exact affine count regimes. No claim involves rounding the comparison
budget. In the integer-slope case a single admissible pair suffices even
when that witness is smaller than the number of centers. -/
namespace KiwiLean.P6c

/-- A slope below r gives a strict shortfall once n is large. -/
theorem affine_eventual_shortfall (r : ℕ) (a b : ℚ) (ha : a < (r:ℚ)) :
    ∃ n₀ : ℕ, r ≤ n₀ ∧ ∀ n m : ℕ, n₀ ≤ n → (m:ℚ) = a*n+b → m < r*(n-r) := by
  have hp : 0 < (r:ℚ)-a := sub_pos.mpr ha
  obtain ⟨N,hN⟩ := exists_nat_gt ((b+(r:ℚ)^2)/((r:ℚ)-a))
  refine ⟨max r N,le_max_left _ _,?_⟩
  intro n m hn hm
  obtain ⟨hr,hNn⟩ := max_le_iff.mp hn
  have hs := (div_lt_iff₀ hp).mp (hN.trans_le (show (N:ℚ) ≤ n by exact_mod_cast hNn))
  have h : (m:ℚ) < ((r*(n-r):ℕ):ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hr]
    linarith only [hm,hs]
  exact_mod_cast h

/-- Extract the integral surplus using a verified nonnegative difference
of two naturals, and characterize every later admissible population. -/
theorem affine_surplus_parameters (r : ℕ) (b : ℚ)
    (hadm : ∃ n m : ℕ, (m:ℚ) = (r:ℚ)*n+b) (hs : 0 ≤ b+(r:ℚ)^2) :
    ∃ c : ℕ, b+(r:ℚ)^2 = (c:ℚ) ∧
      ∀ n m : ℕ, r ≤ n → ((m:ℚ) = (r:ℚ)*n+b ↔ m = r*(n-r)+c) := by
  obtain ⟨n₁,m₁,hm⟩ := hadm
  have hle : r*n₁ ≤ m₁+r^2 := by
    have H : (r:ℚ)*n₁ ≤ (m₁:ℚ)+(r:ℚ)^2 := by linarith only [hm,hs]
    exact_mod_cast H
  let c := m₁+r^2-r*n₁
  have hc : b+(r:ℚ)^2 = (c:ℚ) := by
    unfold c
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_pow,Nat.cast_mul]
    linarith only [hm]
  refine ⟨c,hc,?_⟩
  intro n m hn
  have H : (r:ℚ)*n+b = ((r*(n-r)+c:ℕ):ℚ) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
    linarith only [hc]
  rw [H]
  exact Nat.cast_inj

/-- The negative integral shift gives a strictly positive shortfall.
Writing m+c=r(n-r) avoids any truncated subtraction from the count. -/
theorem affine_shortfall_parameters (r : ℕ) (b : ℚ)
    (hadm : ∃ n m : ℕ, (m:ℚ) = (r:ℚ)*n+b) (hs : b+(r:ℚ)^2 < 0) :
    ∃ c : ℕ, 0 < c ∧ b+(r:ℚ)^2 = -(c:ℚ) ∧
      ∀ n m : ℕ, r ≤ n → ((m:ℚ) = (r:ℚ)*n+b ↔ m+c = r*(n-r)) := by
  obtain ⟨n₁,m₁,hm⟩ := hadm
  have hlt : m₁+r^2 < r*n₁ := by
    have H : (m₁:ℚ)+(r:ℚ)^2 < (r:ℚ)*n₁ := by linarith only [hm,hs]
    exact_mod_cast H
  let c := r*n₁-(m₁+r^2)
  have hc : b+(r:ℚ)^2 = -(c:ℚ) := by
    unfold c
    rw [Nat.cast_sub hlt.le,Nat.cast_add,Nat.cast_pow,Nat.cast_mul]
    linarith only [hm]
  refine ⟨c,Nat.sub_pos_of_lt hlt,hc,?_⟩
  intro n m hn
  have H : ((r*(n-r):ℕ):ℚ) = (r:ℚ)*n+b+c := by
    rw [Nat.cast_mul,Nat.cast_sub hn]
    linarith only [hc]
  constructor
  · intro hm'
    have h : ((m+c:ℕ):ℚ) = ((r*(n-r):ℕ):ℚ) := by rw [Nat.cast_add,hm',H]
    exact_mod_cast h
  · intro he
    have h : ((m+c:ℕ):ℚ) = ((r*(n-r):ℕ):ℚ) := by exact_mod_cast he
    rw [Nat.cast_add,H] at h
    exact add_right_cancel h

/-- The caller needs just a slope cap and one admissible pair. All natural
offsets are produced by the theorem; no integer-shift hypothesis is needed. -/
theorem affine_regimes (r : ℕ) (a b : ℚ) (ha : a ≤ (r:ℚ))
    (hadm : ∃ n m : ℕ, (m:ℚ) = a*n+b) :
    (a < (r:ℚ) ∧ ∃ n₀ : ℕ, r ≤ n₀ ∧
      ∀ n m : ℕ, n₀ ≤ n → (m:ℚ) = a*n+b → m ≤ r*(n-r)) ∨
    (a = (r:ℚ) ∧ 0 ≤ b+(r:ℚ)^2 ∧ ∃ c : ℕ, b+(r:ℚ)^2 = (c:ℚ) ∧
      ∀ n m : ℕ, r ≤ n → ((m:ℚ) = a*n+b ↔ m = r*(n-r)+c)) ∨
    (a = (r:ℚ) ∧ b+(r:ℚ)^2 < 0 ∧ ∃ c : ℕ, 0 < c ∧ b+(r:ℚ)^2 = -(c:ℚ) ∧
      ∀ n m : ℕ, r ≤ n → ((m:ℚ) = a*n+b ↔ m+c = r*(n-r))) := by
  rcases lt_or_eq_of_le ha with hlt | he
  · obtain ⟨n₀,hr,h⟩ := affine_eventual_shortfall r a b hlt
    exact Or.inl ⟨hlt,n₀,hr,fun n m hn hm => (h n m hn hm).le⟩
  subst a
  rcases le_or_gt 0 (b+(r:ℚ)^2) with hpos | hneg
  · exact Or.inr (Or.inl ⟨rfl,hpos,affine_surplus_parameters r b hadm hpos⟩)
  · exact Or.inr (Or.inr ⟨rfl,hneg,affine_shortfall_parameters r b hadm hneg⟩)

#print axioms affine_eventual_shortfall
#print axioms affine_surplus_parameters
#print axioms affine_shortfall_parameters
#print axioms affine_regimes
end KiwiLean.P6c
