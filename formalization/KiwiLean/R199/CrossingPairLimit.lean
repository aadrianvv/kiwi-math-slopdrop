import KiwiLean.R199.CrossingGammaDef

/-!
# Uniform terminal pair estimate from elementary Mertens bounds

Throughout 2a ≤ t ≤ b the effective interval of the two coordinates
is (y^a, y^(t-a)], contained in (y^a,y]. The ordered-pair mass there
has a uniform integral approximation with error O(1/log y).
-/

namespace KiwiLean.R199.Crossing

open Finset Real Upper Mertens Hall
noncomputable section

theorem ref_size {y : ℝ} (hy : 1 < y) : |mass (ref y)-1/2| ≤ 8/log (scale y a) := by
  have lp := log_pos hy
  have hz : 1 < scale y a := one_lt_exp_iff.mpr (mul_pos lp a_pos)
  have zy : scale y a ≤ y :=
    (scale_inc hy a_lt_one.le).trans_eq (scale_one (zero_lt_one.trans hy))
  have est := harmonic hz zy
  rw [scale,log_exp,show log y/(log y*a) = a⁻¹ by field_simp [lp.ne',a_pos.ne'],log_inv,log_a] at est
  unfold ref scale
  rw [log_exp]; norm_num at est ⊢; exact est

private theorem ref_sum {X y z : ℝ} (zp : 0 < z) (xp : 0 < X) (le : X/z ≤ y) :
    I₂ (primes z y) X =
      4*∑ p ∈ primes z (X/z), (p:ℝ)⁻¹ * mass (primes z (X/p)) := by
  have sub : primes z (X/z) ⊆ primes z y := by
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨pr,lo,hi.trans le⟩
  have eq (p : ℕ) (hp : p ∈ primes z y) :
      initial (primes z y) (X/p) = primes z (X/p) := by
    have zp' := (mem_primes.mp hp).2.1
    have bound := (div_le_div_of_nonneg_left xp.le zp zp'.le).trans le
    ext q
    rw [initial,mem_filter,mem_primes,mem_primes]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans bound⟩,h.2.2⟩⟩
  unfold I₂
  congr 1
  apply Eq.trans (b := ∑ p ∈ primes z y, (p:ℝ)⁻¹ * mass (primes z (X/p)))
  · exact sum_congr rfl fun p hp => by rw [eq p hp]
  symm
  apply sum_subset sub
  intro p hp hn
  obtain ⟨pr,lo,_⟩ := mem_primes.mp hp
  have gt : X/z < p := lt_of_not_ge fun h => hn (mem_primes.mpr ⟨pr,lo,h⟩)
  have empty : primes z (X/p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have h := (mem_primes.mp hq).2
    exact gt.not_ge ((le_div_iff₀ zp).mpr (by
      rw [mul_comm];exact (le_div_iff₀ (zp.trans lo)).mp (h.1.le.trans h.2)))
  simp [empty,mass]

theorem ref_model {y t e : ℝ} (hy : 1 < y) (lo : 2*a ≤ t) (hi : t ≤ b)
    (small : 8/log (scale y a) ≤ e) (es : e ≤ 1/2) :
    |I₂ (ref y) (scale y t)/2 - gamma t| ≤ 4*e := by
  let z := scale y a
  let X := scale y t
  let k := t/a-1
  let A := primes z (X/z)
  have lp := log_pos hy
  have hz : 1 < z := one_lt_exp_iff.mpr (mul_pos lp a_pos)
  have zp := zero_lt_one.trans hz
  have lz := log_pos hz
  have xp : 0 < X := scale_pos y t
  have zX : z ≤ X/z := (le_div_iff₀ zp).mpr (by
    unfold z X;rw [← scale_add];exact scale_inc hy (by linarith))
  have xy : X/z ≤ y := (div_le_iff₀ zp).mpr (by
    calc X ≤ scale y (1+a) := scale_inc hy hi
         _ = y*z := by rw [scale_add,scale_one (zero_lt_one.trans hy)])
  have sub : A ⊆ ref y := by
    intro p hp
    obtain ⟨pr,pl,pu⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨pr,pl,pu.trans xy⟩
  have am : mass A ≤ 1 := (mass_mono sub).trans
    (by linarith [(abs_le.mp (ref_size hy)).2])
  have eq : log X / log z = 1+k := by
    unfold X z k scale
    rw [log_exp,log_exp,mul_div_mul_left _ _ lp.ne'];ring
  have eq' : log (X/z) / log z = k := by
    rw [log_div xp.ne' zp.ne',sub_div,eq,div_self lz.ne'];ring
  have kl : log k ≤ 1/2 := by
    have kp : 0 < k := by
      unfold k
      apply sub_pos.mpr
      exact (lt_div_iff₀ a_pos).mpr (by linarith [a_pos])
    rw [← log_B,log_le_log_iff kp (zero_lt_one.trans_le one_B),← inv_a]
    unfold k
    rw [sub_le_iff_le_add,div_le_iff₀ a_pos,add_mul,inv_mul_cancel₀ a_pos.ne']
    unfold b at hi;linarith
  have test := kernel_test hz zX eq'
  have cost : 16/log z * log k ≤ e := by
    have h := mul_le_mul_of_nonneg_left kl (show 0 ≤ 16/log z by positivity)
    change 8/log z ≤ e at small
    exact h.trans ((show 16/log z * (1/2) = 8/log z by ring).trans_le small)
  have term (p : ℕ) (hp : p ∈ A) :
      |(p:ℝ)⁻¹ * mass (primes z (X/p)) - kernel z k p * (p:ℝ)⁻¹| ≤
        e*(p:ℝ)⁻¹ := by
    obtain ⟨_,l,u⟩ := mem_primes.mp hp
    have pp := zp.trans l
    have zle : z ≤ X/p := (le_div_iff₀ pp).mpr (by
      rw [mul_comm];exact (le_div_iff₀ zp).mp u)
    have h := (harmonic hz zle).trans small
    rw [log_div xp.ne' pp.ne',sub_div,eq] at h
    rw [mul_comm (p:ℝ)⁻¹,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have sum := (abs_sum_le_sum_abs _ A).trans (sum_le_sum term)
  rw [sum_sub_distrib,← mul_sum] at sum
  have en : 0 ≤ e := (show 0 ≤ 8/log z by positivity).trans small
  have err := mul_le_mul_of_nonneg_left am en
  unfold mass at err
  change |I₂ (primes z y) X/2 - 4*H k| ≤ 4*e
  rw [ref_sum zp xp xy]
  dsimp only [A] at sum err
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp sum,abs_le.mp (test.trans cost),err]

end
end KiwiLean.R199.Crossing
