import KiwiLean.R411.ThirdPerturbation

/-! # Rational comparisons for the stationary cubic -/
noncomputable section
namespace KiwiLean.R411.Third
open Set
open Spline (sigma)
variable {n : ℕ} {x τ : ℝ} {F : ℝ → ℝ}

def leftQ (n : ℕ) : ℚ := if n ≤ 7 then 0.25 else if n ≤ 12 then 0.15 else 0.1
def edgeQ (n : ℕ) : ℚ := if n = 4 then 0.6 else 0.5
def base (n : ℕ) := (leftQ n : ℝ)
def edge (n : ℕ) := (edgeQ n : ℝ)
def price (n : ℕ) := (0.5-1/(4*((n:ℝ)-2)))/(2*n)

private def checks (n : ℕ) : Prop :=
  let v := leftQ n
  let w := edgeQ n
  let x := (n : ℚ)
  let a := 1/(4*(x-1))
  let p := (0.5-1/(4*(x-2)))/(2*x)
  0 < v ∧ v ≤ w ∧ 0.5 ≤ w ∧ w ≤ 0.6 ∧ p ≤ 0.064 ∧
  (1+v)^(n-3)*(v^3/12+a^2/v) ≤ p ∧ w^3/12+a^2/v ≤ p ∧
  1/12+a^2 ≤ 0.064*1.125^3 ∧ (1.125:ℚ)^n ≤ (0.5-a)*x

private instance (n : ℕ) : Decidable (checks n) := by unfold checks; dsimp; infer_instance

private theorem all_checks : ∀ i : Fin 13, checks (4+i.val) := by decide +kernel

theorem data (hn : 4 ≤ n) (hu : n ≤ 16) :
    0 < base n ∧ base n ≤ edge n ∧ 0.5 ≤ edge n ∧ edge n ≤ 0.6 ∧ price n ≤ 0.064 ∧
    (1+base n)^(n-3)*error n (base n) ≤ price n ∧
    edge n^3/12+offset n^2/base n ≤ price n ∧
    error n 1 ≤ 0.064*1.125^3 ∧ (1.125:ℝ)^n ≤ cancel n 1*n := by
  have hh := all_checks ⟨n-4,by omega⟩
  dsimp only at hh
  rw [Nat.add_sub_of_le hn] at hh
  unfold checks at hh
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := hh
  unfold base edge price error cancel offset
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (Rat.cast_lt (K := ℝ)).mpr a
  · simpa using (Rat.cast_le (K := ℝ)).mpr b
  · simpa using (Rat.cast_le (K := ℝ)).mpr c
  · simpa using (Rat.cast_le (K := ℝ)).mpr d
  · simpa using (Rat.cast_le (K := ℝ)).mpr e
  · simpa using (Rat.cast_le (K := ℝ)).mpr f
  · simpa using (Rat.cast_le (K := ℝ)).mpr g
  · simpa using (Rat.cast_le (K := ℝ)).mpr h
  · simpa [show (0.5:ℝ)=1/2 by norm_num] using (Rat.cast_le (K := ℝ)).mpr i

theorem transport (hn : 4 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F)
    (hz : iteratedDeriv (n-3+1) F x = 0)
    {s y A : ℝ} (hs : 1 ≤ s) (hy : y ∈ Ioc (0:ℝ) 1)
    (hm : ∀ t ∈ Icc (-1:ℝ) 1, x+(t-y)/s ∈ Icc (-1:ℝ) 1)
    (ha : s^(n-3)*(τ*error n y) ≤ A*s^n)
    (hc : s^(n-3)*(sigma n*error n y) ≤ A ∨ s^(n-3)*(sigma n*error n y) ≤ cancel n y*n*A) :
    |iteratedDeriv (n-3) F x| ≤ A := by
  have hp : 0 < s := by linarith
  have hs' : 0 < sigma n := by unfold sigma; positivity
  have hh (t : ℝ) : x-y/s+s⁻¹*t = x+(t-y)/s := by ring
  have h := hf.transform (by omega : 0 < n) (fun t ht => by rw [hh]; exact hm t ht)
  rw [abs_of_pos (inv_pos.mpr hp),inv_pow] at h
  have he : x-y/s+s⁻¹*y=x := by rw [hh]; ring
  have h1 : (s^n)⁻¹ * τ ≤ sigma n := by
    rw [←div_eq_inv_mul]
    exact (div_le_self hl (one_le_pow₀ hs)).trans hu
  have h2 : iteratedDeriv (n-3+1) (rescale (x-y/s) s⁻¹ F) y = 0 := by
    rw [rescale_jet hf.1 (by omega),he,hz,mul_zero]
  have hc' := compare hn (by positivity) h1 h hy h2
    (B := A/s^(n-3)) (by
      rw [←div_eq_inv_mul,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm _ (s^(n-3))]
      exact ha)
    (by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
        mul_comm _ (s^(n-3))]
      exact hc)
  rw [rescale_jet hf.1 (by omega),he,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),
    inv_pow,←div_eq_inv_mul,div_le_div_iff_of_pos_right (by positivity)] at hc'
  exact hc'

#print axioms transport
end KiwiLean.R411.Third
