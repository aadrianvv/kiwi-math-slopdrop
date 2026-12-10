import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

/-! Divisor-basis coordinates of a coefficient depending on gcd(k,p). -/
namespace KiwiLean.Wave3_7
open Finset Nat ArithmeticFunction
open scoped Moebius
noncomputable section

/-- Extending by zero off divisors of p makes triangularity in the period
index explicit. -/
def divisorCoeff (p : ℕ) (H : ℕ → ℚ) (s : ℕ) : ℚ :=
  if s ∣ p then ∑ q ∈ s.divisors, (μ q:ℚ)*H (s/q) else 0

private theorem inversion (H : ℕ → ℚ) (n : ℕ) (hn : 0<n) :
    ∑ d ∈ n.divisors, (∑ q ∈ d.divisors, (μ q:ℚ)*H (d/q)) = H n := by
  apply sum_eq_iff_sum_mul_moebius_eq.mpr _ n hn
  intro t _
  exact Nat.sum_divisorsAntidiagonal (fun x y => (μ x:ℚ)*H y)

/-- For any common bound B, every coefficient has an exact expansion as a
constant plus the divisibility indicators at 2,...,B+1. -/
theorem divisor_expansion (p B : ℕ) (hp : 0<p) (hb : p≤B+1) (H : ℕ → ℚ) (k : ℕ) :
    H (k.gcd p) = divisorCoeff p H 1 +
      ∑ u ∈ range B, if u+2 ∣ k then divisorCoeff p H (u+2) else 0 := by
  let g := k.gcd p
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hp
  have subset : g.divisors ⊆ range (B+2) := by
    intro x hx
    apply mem_range.mpr
    have := Nat.le_of_dvd gp (Nat.dvd_of_mem_divisors hx)
    have := Nat.le_of_dvd hp (Nat.gcd_dvd_right k p)
    dsimp [g] at *; omega
  have eqn : H g = ∑ s ∈ range (B+2), if s ∣ k then divisorCoeff p H s else 0 := by
    rw [← inversion H g gp]
    calc
      _ = ∑ s ∈ g.divisors, (if s ∣ k then divisorCoeff p H s else 0) := by
        apply sum_congr rfl
        intro s hs
        have hg := Nat.dvd_of_mem_divisors hs
        simp [divisorCoeff,dvd_trans hg (Nat.gcd_dvd_left k p),dvd_trans hg (Nat.gcd_dvd_right k p)]
      _ = _ := sum_subset subset (by
        intro s _ h
        by_cases hsk : s∣k
        · have hsp : ¬s∣p := fun hsp => h (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hsk hsp,gp.ne'⟩)
          simp [divisorCoeff,hsp]
        · simp [hsk])
  rw [eqn,sum_range_succ',sum_range_succ']
  simp [divisorCoeff,hp.ne',add_comm,add_left_comm]

#print axioms divisor_expansion
end
end KiwiLean.Wave3_7
