import KiwiLean.R411.SecondHalf
import KiwiLean.R411.CapWitness

/-! # The common threshold for the second-last derivative -/
noncomputable section
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma D)
variable {n : ℕ} {τ d L : ℝ} {F : ℝ → ℝ}

def second_limit (n : ℕ) (τ : ℝ) :=
  if n = 3 then 2+τ/6 else sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+1/(4*(n-1)))

theorem cubic_stationary (hf : JetClass 3 τ 0 L F) (hL : 2 ≤ L)
    (hd : d ∈ Icc 0 (L/2)) (hz : iteratedDeriv 2 F d = 0) :
    |iteratedDeriv 1 F d| ≤ 2+τ/6 := by
  have hd' : d ∈ Icc 0 L := ⟨hd.1,by linarith [hd.2]⟩
  have he : d+1 ∈ Icc 0 L := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have h1 (t : ℝ) : HasDerivAt F (iteratedDeriv 1 F t) t := by
    rw [iteratedDeriv_one]
    exact (hf.1.differentiable (by norm_num) t).hasDerivAt
  have h2 (t : ℝ) : HasDerivAt (iteratedDeriv 1 F) (iteratedDeriv 2 F t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 1 (by norm_num) t).hasDerivAt
    rwa [←iteratedDeriv_succ] at hg
  have hh (t : ℝ) (ht : t ∈ Icc 0 L) :
      |iteratedDeriv 1 F t - iteratedDeriv 1 F d| ≤ τ*(t-d)^2/2 := by
    simpa only [hz,zero_mul,sub_zero] using quadratic_remainder hd' ht h2 hf.2.2
  let a := iteratedDeriv 1 F d
  let R := fun t => F t-a*(t-d)
  have hr (t : ℝ) : HasDerivAt R (iteratedDeriv 1 F t-a) t := by
    simpa using! (h1 t).sub (((hasDerivAt_id' t).sub_const d).const_mul a)
  have hb (t : ℝ) : HasDerivAt (fun y => τ*(y-d)^3/6) (τ*(t-d)^2/2) t := by
    convert ((((hasDerivAt_id' t).sub_const d).pow 3).const_mul τ).div_const 6 using 1
    norm_num
    ring
  have hp := right_mono hd' he (by linarith) (fun t => (hb t).add (hr t))
    (fun t ht _ => by unfold a; linarith [(abs_le.mp (hh t ht)).1])
  have hm := right_mono hd' he (by linarith) (fun t => (hb t).sub (hr t))
    (fun t ht _ => by unfold a; linarith [(abs_le.mp (hh t ht)).2])
  simp only [Pi.add_apply,Pi.sub_apply,R,a] at hp hm
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hf.2.1 d hd'),abs_le.mp (hf.2.1 _ he)]

theorem second_comparison (hn : 3 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hf : JetClass n τ 0 L F) (hL : 2 ≤ L) (hd : d ∈ Icc 0 (L/2))
    (hz : iteratedDeriv (n-2+1) F d = 0) :
    (∃ G : ℝ → ℝ, JetClass n τ 0 L G ∧
      |iteratedDeriv (n-2) F d| ≤ |iteratedDeriv (n-2) G 0|) ∨
      |iteratedDeriv (n-2) F d| ≤ second_limit n τ := by
  rcases hn.eq_or_lt with h|h
  · subst n
    exact Or.inr (cubic_stationary hf hL hd hz)
  rcases le_total d 0.5 with ht|ht
  · rw [show n-2+1 = n-1 by omega] at hz
    exact Or.inl (second_half_splice h hL hl hu hf ⟨hd.1,ht⟩ hz)
  right
  rw [second_limit,ite_eq_right (by omega)]
  exact second_outer h hl hL hf ⟨ht,hd.2⟩ hz

theorem limit_low (hn : 3 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧ second_limit n τ ≤ |iteratedDeriv (n-2) G 1| := by
  obtain ⟨G,hg,h⟩ := cap_witness (by omega : n-2+1 < n) hl hu
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hp : 0 < D n (n-2) := by unfold D; positivity
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  rw [div_le_div_iff_of_pos_right hp,show n-2 = n-1-1 by omega,
    penultimate_D (by omega),sigma_prev (by omega)] at h1
  rw [show n-1-1=n-2 by omega] at h1
  rw [le_div_iff₀ hp,second_D (by omega),←mul_assoc,div_mul_cancel₀ _ hs.ne'] at h2
  refine ⟨G,hg,?_⟩
  rw [second_limit]
  split
  · subst n
    norm_num [sigma,Nat.factorial] at h1 h2 ⊢
    linarith
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have ht : (0:ℝ) < (n:ℝ)-1 := by linarith
  have ha : sigma n/(4*n*((n:ℝ)-1)) ≤ sigma n/(2*n)/2 := by field_simp; linarith
  have hb : (0.125:ℝ)+1/(4*(n-1)) ≤ (0.5-1/(4*(n-1)))/2 := by field_simp; linarith
  linarith only [ha,h1,h2,mul_le_mul_of_nonneg_left hb hl]

#print axioms second_comparison
#print axioms limit_low
end KiwiLean.R411.Terminal
