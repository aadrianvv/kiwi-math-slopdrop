module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

/-! Wave 60.4: exact divergence criterion for the orbit starting at zero. -/
namespace KiwiLean.Wave60_4

open Function Filter

def T (d x : ℕ) : ℕ := x ^^^ (x / d)
def F (d x : ℕ) : ℕ := T d x + 1

private theorem comm_div (x a b : ℕ) : x / a / b = x / b / a := by
  simp only [Nat.div_div_eq_div_mul, Nat.mul_comm a b]

/-- Binary shift commutes with the triangular XOR map. -/
theorem T_half (d x : ℕ) : T d x / 2 = T d (x / 2) := by
  have shift (n : ℕ) : n >>> 1 = n / 2 := by rw [Nat.shiftRight_eq_div_pow]
  calc
    _ = T d x >>> 1 := (shift _).symm
    _ = (x >>> 1) ^^^ ((x / d) >>> 1) := Nat.shiftRight_xor_distrib
    _ = _ := by rw [shift, shift, comm_div x d 2]; rfl

theorem T_injective_even {d : ℕ} (he : Even d) : Injective (T d) := by
  obtain ⟨e, rfl⟩ := he
  have heq : e + e = 2 * e := by omega
  rw [heq]
  have aux : ∀ n : ℕ, ∀ x y, x+y = n → T (2*e) x = T (2*e) y → x = y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hxy h
      by_cases hn : n = 0
      · omega
      have hsum : x / 2 + y / 2 < n := by omega
      have ht : T (2*e) (x/2) = T (2*e) (y/2) := by rw [← T_half, ← T_half, h]
      have hhalf := ih _ hsum _ _ rfl ht
      have hquot : x / (2*e) = y / (2*e) := by
        rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhalf]
      unfold T at h
      rw [hquot] at h
      have hh := congrArg (fun z : ℕ => z ^^^ (y / (2*e))) h
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hh
  intro x y h
  exact aux _ x y rfl h

theorem even_zero_orbit_injective {d : ℕ} (he : Even d) :
    Injective (fun n => (F d)^[n] 0) := by
  have hi : Injective (F d) := by
    intro x y h
    apply T_injective_even he
    unfold F at h
    omega
  have hz (n : ℕ) : (F d)^[n+1] 0 ≠ 0 := by
    rw [iterate_succ_apply']
    unfold F
    omega
  intro n
  induction n with
  | zero =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m => exact (hz m hm.symm).elim
  | succ n ih =>
    intro m hm
    cases m with
    | zero => exact (hz n hm).elim
    | succ m =>
      change (F d)^[n.succ] 0 = (F d)^[m.succ] 0 at hm
      rw [iterate_succ_apply', iterate_succ_apply'] at hm
      exact congrArg Nat.succ (ih (hi hm))

theorem even_zero_orbit_diverges {d : ℕ} (he : Even d) :
    Tendsto (fun n => (F d)^[n] 0) atTop atTop :=
  (even_zero_orbit_injective he).nat_tendsto_atTop

theorem odd_zero_orbit {d : ℕ} (ho : Odd d) (n : ℕ) :
    (F d)^[n] 0 = min n d := by
  have hd : 0 < d := by obtain ⟨k, hk⟩ := ho; omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    by_cases hn : n < d
    · rw [min_eq_left hn.le, min_eq_left (by omega : n + 1 ≤ d)]
      simp [F, T, Nat.div_eq_of_lt hn]
    · rw [min_eq_right (by omega : d ≤ n), min_eq_right (by omega : d ≤ n + 1)]
      rw [F, T, Nat.div_self hd, Nat.xor_one_of_odd ho]
      omega

/-- Exact answer to the OEIS question (and its divisor-parity generalization). -/
theorem zero_orbit_diverges_iff_even {d : ℕ} :
    Tendsto (fun n => (F d)^[n] 0) atTop atTop ↔ Even d := by
  refine ⟨?_, even_zero_orbit_diverges⟩
  intro ht
  by_contra he
  have ho : Odd d := Nat.not_even_iff_odd.mp he
  have ev := (tendsto_atTop.1 ht) (d+1)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 ev
  have hn' := hn n le_rfl
  rw [odd_zero_orbit ho] at hn'
  exact (by omega : False)

theorem divisor_six_zero_orbit_diverges :
    Tendsto (fun n => (F 6)^[n] 0) atTop atTop :=
  zero_orbit_diverges_iff_even.mpr (by decide)

#print axioms zero_orbit_diverges_iff_even
#print axioms divisor_six_zero_orbit_diverges

end KiwiLean.Wave60_4
