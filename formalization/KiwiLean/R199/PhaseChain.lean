import KiwiLean.R199.PhaseRatios

/-!
# Chaining adjacent ratios instead of a mean-value theorem

Dense concentration at a fixed target forces the prime phases to lie near 1,
outside bounded reciprocal mass. We compare representations at scales
whose successive ratios are at most 1.01, starting at 1. Each step
costs at most four times the original tolerance. The accumulated
loss is linear in the logarithmic scale.
-/

namespace KiwiLean.R199.PhaseRatios

open Finset PrimeWindows
noncomputable section

private theorem chain {f : Phase} {X t T H y : ℝ} {w : ℂ}
    (initial : Represents f X t H 1 1)
    (supply : ∀ z : ℝ, 1 ≤ z → z ≤ T → ∃ v, Represents f X t H z v)
    (step : ∀ {y z u v}, Represents f X t H y u → Represents f X t H z v →
      1 ≤ y → y ≤ T → 1 ≤ z → z ≤ T → y ≤ 101/100*z → z ≤ 101/100*y → ‖u-v‖ ≤ 4*t)
    (rep : Represents f X t H y w) (lo : 1 ≤ y) (hi : y ≤ T) (k : ℕ)
    (bound : y ≤ (101/100)^k) : ‖w-1‖ ≤ (k+1:ℝ)*(4*t) := by
  induction k generalizing y w with
  | zero =>
    rw [pow_zero] at bound
    have e := le_antisymm bound lo
    subst y
    simpa using step rep initial le_rfl hi le_rfl hi (by norm_num) (by norm_num)
  | succ k ih =>
    let z := max 1 (y/(101/100))
    have low : 1 ≤ z := le_max_left _ _
    have mid : z ≤ y := max_le lo ((div_le_iff₀ (by norm_num)).mpr (by linarith))
    have high : z ≤ T := mid.trans hi
    have sm : z ≤ (101/100)^k := by
      rw [pow_succ] at bound
      exact max_le (one_le_pow₀ (by norm_num)) ((div_le_iff₀ (by norm_num)).mpr bound)
    have near : y ≤ 101/100*z := by
      rw [mul_comm]
      exact (div_le_iff₀ (by norm_num)).mp (le_max_right _ _)
    obtain ⟨v, h⟩ := supply z low high
    have s := step rep h lo hi low high near (by linarith)
    have prev := ih h low high sm
    rw [Nat.cast_succ]
    linarith [norm_sub_le_norm_sub_add_norm_sub w v 1]

private theorem initial {f : Phase} {X t : ℝ} (pos : 0 < X)
    {c : ℂ} (unit : ‖c‖ = 1) (d : DenseAt f X c t (18/100)) : Valid f X t 1 c := by
  refine ⟨zero_lt_one, unit, ?_⟩
  rw [div_one]
  exact d.mono pos.le (by norm_num)

private theorem small_scale {H W X : ℝ} (hp : 1 ≤ H) (wp : 1 ≤ W)
    (bound : 500*H^3*W ≤ X) : 101/50*(H*H) ≤ X := by
  have pos := zero_lt_one.trans_le hp
  have a : H*H ≤ H^3 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hp (by norm_num)
  have b : H^3 ≤ H^3*W := le_mul_of_one_le_right (by positivity) wp
  linarith [show 0 ≤ H*H by positivity]

theorem short_prime_control_at {f : Phase} {X t : ℝ} {K J : ℕ}
    (xp : 0 < X) {c : ℂ} (unit : ‖c‖ = 1) (d : DenseAt f X c t (18/100))
    (kpos : 1 ≤ K) (first : Synchronized K J) (second : Synchronized K (K*J))
    (scale : 500*((3:ℝ)^(K*J))^3*3^(K*(K*J)) ≤ X) :
    ∃ B : Finset ℕ, mass B ≤ 120000 ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ 3^J → p ∉ B →
        ‖f.value p - 1‖ ≤ (200*(J:ℝ)+1)*(4*t) := by
  let T := (3:ℝ)^J
  let H := (3:ℝ)^(K*J)
  have t1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have th : T ≤ H := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ kpos)
  have h1 := t1.trans th
  have short : 101/50*(H*H) ≤ X := small_scale h1 (one_le_pow₀ (by norm_num)) scale
  have limit (a R : ℝ) (_low : 1 ≤ a) (high : a ≤ T) (rlo : 1 ≤ R) (rhi : R ≤ H) :
      101/50*(a*R) ≤ X := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (high.trans th) rhi
      (zero_le_one.trans rlo) (zero_le_one.trans h1)) (by norm_num)).trans short
  obtain ⟨B, massB, good⟩ := d.restrict xp
  have valid (p : ℕ) (hp : p.Prime) (out : p ∉ B) (small : (p:ℝ) ≤ X) :
      Valid f X t (p:ℝ) (c*f.value p) := by
    have e := good p hp small out
    rw [show (18:ℝ)/100+1/200=37/200 by norm_num] at e
    exact ⟨by exact_mod_cast hp.pos, by rw [norm_mul, unit, f.unit, one_mul], e⟩
  have origin := initial xp unit d
  have neq : c ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have one : Represents f X t H 1 1 :=
    ⟨1,1,1,c,c,le_rfl,h1,by norm_num,by norm_num,le_rfl,by norm_num,origin,origin,(div_self neq).symm⟩
  have supply (y : ℝ) (yl : 1 ≤ y) (yh : y ≤ T) : ∃ w, Represents f X t H y w := by
    have mb : mass B ≤ 240000 := by linarith
    obtain ⟨R,p,q,rl,rh,hp,hq,op,oq,pl,ph,ql,qh⟩ :=
      first y 1 yl yh le_rfl t1 B B mb mb
    have vp := valid p hp op (ph.trans (limit y R yl yh rl rh))
    have vq := valid q hq oq (qh.trans (limit 1 R le_rfl t1 rl rh))
    rw [one_mul] at ql qh
    exact ⟨_, R, p, q, _, _, rl, rh, pl, ph, ql, qh, vp, vq, rfl⟩
  have step : ∀ {y z u v}, Represents f X t H y u → Represents f X t H z v →
      1 ≤ y → y ≤ T → 1 ≤ z → z ≤ T → y ≤ 101/100*z → z ≤ 101/100*y → ‖u-v‖ ≤ 4*t := by
    intro y z u v a b yl yh zl zh near near'
    exact adjacent xp a b yl (yh.trans th) zl (zh.trans th) near near' second scale
  refine ⟨B, massB, ?_⟩
  intro p hp le out
  have pl : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have px : (p:ℝ) ≤ X := by linarith [limit p 1 pl le le_rfl h1]
  have vp := valid p hp out px
  have repr : Represents f X t H p (f.value p) :=
    ⟨1,p,1,_,c,le_rfl,h1,by simp,by linarith,le_rfl,by norm_num,vp,origin,
      (mul_div_cancel_left₀ _ neq).symm⟩
  have pow : (3:ℝ) ≤ (101/100)^200 := by
    have e := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/100 by norm_num) 200
    norm_num only [Nat.cast_ofNat] at e
    rw [show (101:ℝ)/100 = 1+1/100 by norm_num]
    linarith
  have upper : (p:ℝ) ≤ (101/100)^(200*J) := by
    rw [pow_mul]
    exact le.trans (pow_le_pow_left₀ (by norm_num) pow _)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using chain one supply step repr pl le (200*J) upper

theorem short_prime_control {f : Phase} {X t : ℝ} {K J : ℕ}
    (xp : 0 < X) (d : DenseAt f X 1 t (18/100))
    (kpos : 1 ≤ K) (first : Synchronized K J) (second : Synchronized K (K*J))
    (scale : 500*((3:ℝ)^(K*J))^3*3^(K*(K*J)) ≤ X) :
    ∃ B : Finset ℕ, mass B ≤ 120000 ∧
      ∀ p : ℕ, p.Prime → (p:ℝ) ≤ 3^J → p ∉ B →
        ‖f.value p - 1‖ ≤ (200*(J:ℝ)+1)*(4*t) :=
  short_prime_control_at xp norm_one d kpos first second scale

end
end KiwiLean.R199.PhaseRatios
