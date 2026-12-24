import KiwiLean.R199.SieveRecursion

/-!
# R199 §7: finding unmarked primes in a light band

Take a band (3^(8j),3^(8Uj)] where marked primes carry little
reciprocal mass. Elementary Chebyshev windows show that unmarked
primes between 3^(Uj) and 3^(2Uj) still carry absolute positive
mass. Neither Mertens' theorem nor the prime number theorem is used.
-/

namespace KiwiLean.R199.Sieve

open Finset Filter Real
noncomputable section

def base (P : Finset ℕ) (j : ℕ) := P.filter fun p : ℕ => (p:ℝ) ≤ 3^(8*j)
def band (P : Finset ℕ) (U j : ℕ) := base P (U*j) \ base P j

theorem light {δ : ℝ} {U L J : ℕ} (hU : 1 ≤ U) (P : Finset ℕ)
    (h : mass (base P (U^L * J)) < L * δ) :
    ∃ j : ℕ, J ≤ j ∧ j ≤ U^L*J ∧ mass (band P U j) < δ := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at h
    exact (h.not_ge (mass_nonneg _)).elim
  | succ L ih =>
    let j := U^L * J
    have hj : J ≤ j := Nat.le_mul_of_pos_left _ (pow_pos hU L)
    have hju : j ≤ U*j := Nat.le_mul_of_pos_left _ hU
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul] at h
    rw [pow_succ',mul_assoc]
    by_cases hlt : mass (band P U j) < δ
    · exact ⟨j,hj,hju,hlt⟩
    have sub : base P j ⊆ base P (U*j) := by
      intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,hle.trans (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left 8 hju))⟩
    have hsum : mass (band P U j) + mass (base P j) = mass (base P (U*j)) :=
      sum_sdiff sub
    change mass (base P (U*j)) < _ at h
    obtain ⟨i,hi,hi',hm⟩ := ih (show mass (base P j) < L*δ by linarith)
    exact ⟨i,hi,hi'.trans hju,hm⟩

private def window (i : ℕ) := PrimeWindows.window (1*3^i)

private theorem win_bounds {p i : ℕ} (hp : p ∈ window i) :
    p.Prime ∧ (3:ℝ)^i < p ∧ (p:ℝ) ≤ 3^(i+1) := by
  obtain ⟨pr,lo,hi⟩ := PrimeWindows.mem (by positivity) hp
  rw [one_mul] at lo hi
  rw [pow_succ]
  exact ⟨pr,lo,by linarith [show (0:ℝ) < 3^i by positivity]⟩

private def allWindows (k : ℕ) := (Ico k (2*k)).biUnion window

private theorem disjoint_windows {i j : ℕ} (hlt : i < j) :
    Disjoint (window i) (window j) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (win_bounds hq).2.1.not_ge ((win_bounds hp).2.2.trans
    (pow_le_pow_right₀ (by norm_num) hlt))

private theorem all_bounds {p k : ℕ} (hp : p ∈ allWindows k) :
    p.Prime ∧ (3:ℝ)^k < p ∧ (p:ℝ) ≤ 3^(2*k) := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  obtain ⟨pr,a,b⟩ := win_bounds hp
  exact ⟨pr,(pow_le_pow_right₀ (by norm_num) lo).trans_lt a,
    b.trans (pow_le_pow_right₀ (by norm_num) hi)⟩

private theorem all_mass :
    ∀ᶠ k : ℕ in atTop, 1/7200 ≤ mass (allWindows k) := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp PrimeWindows.eventually_mass
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with k hk hkp
  have pair : ((Ico k (2*k) : Finset ℕ) : Set ℕ).PairwiseDisjoint window := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_windows hlt
    · exact (disjoint_windows hgt).symm
  have he (i : ℕ) (hi : i ∈ Ico k (2*k)) :
      ((2*k:ℕ):ℝ)⁻¹ ≤ 3600 * mass (window i) := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have ip := hkp.trans_le lo
    exact (one_div_le_one_div_of_le (show (0:ℝ) < i by positivity)
      (Nat.cast_le.mpr up.le) |>.trans_eq (one_div (i:ℝ))).trans'
        (one_div ((2*k:ℕ):ℝ)).ge |>.trans
        (hm i (hk.trans lo) 1 le_rfl (one_le_pow₀ (by norm_num)))
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*k-k=k by omega,← mul_sum,
    Nat.cast_mul,Nat.cast_ofNat] at ht
  have eq : k * ((2:ℝ)*k)⁻¹ = 1/2 := by field_simp
  rw [eq] at ht
  rw [mass,allWindows,sum_biUnion pair]
  change 1/7200 ≤ ∑ i ∈ Ico k (2*k), mass (window i)
  linarith

theorem rich :
    ∀ᶠ k : ℕ in atTop, ∀ {P : Finset ℕ} {U j : ℕ}, 8 ≤ U → k = U*j →
      mass (band P U j) ≤ 1/14400 →
      ∃ W : Finset ℕ, 1/14400 ≤ mass W ∧
        ∀ p ∈ W, p.Prime ∧ p ∉ P ∧ (3:ℝ)^k < p ∧ (p:ℝ) ≤ 3^(2*k) := by
  filter_upwards [all_mass] with k hk P U j hU he hmass
  have sub : allWindows k ∩ P ⊆ band P U j := by
    intro p hp
    obtain ⟨hw,hm⟩ := mem_inter.mp hp
    obtain ⟨_,hlo,hhi⟩ := all_bounds hw
    rw [he] at hlo hhi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,hhi.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)))⟩,?_⟩
    intro h
    exact hlo.not_ge ((mem_filter.mp h).2.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right j hU)))
  have hs : mass (allWindows k \ P) + mass (allWindows k ∩ P) = mass (allWindows k) :=
    by rw [← sdiff_inter_self_left]; exact sum_sdiff inter_subset_left
  refine ⟨allWindows k \ P,by linarith [(mass_mono sub).trans hmass],?_⟩
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  exact ⟨(all_bounds ha).1,hb,(all_bounds ha).2⟩

end
end KiwiLean.R199.Sieve
