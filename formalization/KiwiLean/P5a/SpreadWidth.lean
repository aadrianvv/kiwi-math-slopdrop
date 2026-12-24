module

public import KiwiLean.P5a.FineWidth
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Summing the age-dependent widths without a log-log loss -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter Finset Real Topology

set_option maxHeartbeats 1000000

variable {L J H M k : ℕ} {C A D b T q : ℝ}

private theorem budget (_hA : 0 ≤ A) (_hC : 0 < C) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hqb : q ≤ b^2) (hD : 0 < D)
    (hd : A*C*(2*(exp 1-1)) ≤ D^2) (hM : 0 < M) (hm : D*T*b^k ≤ M) :
    (A*q^k)*(C*H*T^2)/M ≤ 128*((H:ℝ)*M)/(2*(exp 1-1)) := by
  have he : 0 < exp 1 - 1 := by linarith [add_one_le_exp 1]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have heq : q^k ≤ (b^k)^2 := (pow_le_pow_left₀ hq hqb k).trans_eq (pow_right_comm b 2 k)
  calc
    _ = (A*C*(2*(exp 1-1)))*T^2*q^k*H := by ring
    _ ≤ D^2*T^2*(b^k)^2*H := by gcongr
    _ = (D*T*b^k)^2*H := by rw [mul_pow,mul_pow]
    _ ≤ (M:ℝ)^2*H := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ (M:ℝ)^2*H by positivity]

private theorem weighted_sum (hD : 0 < D) (hT : 1 ≤ T) (hb : 0 < b) (hb' : b < 1)
    (J : ℕ) (hj : ((J:ℝ)+1)^2 ≤ 9*T) :
    ∑ k ∈ range (J+1), ((k:ℝ)+1)*(⌈D*T*b^k⌉₊:ℝ) ≤
      (D * (∑' k : ℕ, ((k:ℝ)+1)*b^k) + 9)*T := by
  have ht := zero_lt_one.trans_le hT
  have hs : Summable (fun k : ℕ => ((k:ℝ)+1)*b^k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖b‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos hb]; exact hb')
    simpa only [add_mul,one_mul,pow_one] using h.add (summable_geometric_of_lt_one hb.le hb')
  calc
    _ ≤ ∑ k ∈ range (J+1), (D*T*(((k:ℝ)+1)*b^k) + ((J:ℝ)+1)) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : (k:ℝ) ≤ J := by exact_mod_cast (show k ≤ J from Nat.le_of_lt_succ (mem_range.mp hk))
      have hh := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
        (by positivity : 0 ≤ D*T*b^k)).le (by positivity : 0 ≤ (k:ℝ)+1)
      linarith only [hh,hk']
    _ = D*T*(∑ k ∈ range (J+1), ((k:ℝ)+1)*b^k) + ((J:ℝ)+1)^2 := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sq]
    _ ≤ D*T*(∑' k : ℕ, ((k:ℝ)+1)*b^k) + 9*T :=
      add_le_add (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)) hj
    _ = _ := by ring

noncomputable def scale (N : ℕ) : ℝ := (N:ℝ)^(3/4:ℝ)

private theorem eventual_cutoff (L : ℕ) (hD : 0 < D) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ scale N ∧
      ∃ J : ℕ, D * scale N * b^J ≤ 1 ∧ ((J:ℝ)+1)^2 ≤ 9 * scale N ∧
        (L:ℝ) * ((J:ℝ)+1)^2 ≤ (2:ℝ)^N := by
  have ht : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun N => ⌈√(scale N)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_sqrt_atTop.comp ht)
  have he := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hb.le hb').comp hj).const_mul D
  have hf := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (9*(L:ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,eventually_ge_atTop 1,
    he.eventually (gt_mem_nhds (by simp : D*0 < (1:ℝ))),
    hf.eventually (gt_mem_nhds (by simp : 9*(L:ℝ)*0 < 1))] with N hT hN hp hq
  let J := ⌈√(scale N)⌉₊
  have hp' : D*((J:ℝ)^2*b^J) ≤ 1 := le_of_lt hp
  have hq' : 9*(L:ℝ)*((N:ℝ)*(2⁻¹:ℝ)^N) ≤ 1 := le_of_lt hq
  have hh : √(scale N) ≤ J := Nat.le_ceil _
  have ht' : 0 ≤ scale N := zero_le_one.trans hT
  have h₁ : 1 ≤ √(scale N) := Real.one_le_sqrt.mpr hT
  have h₂ : (J:ℝ)+1 ≤ 3*√(scale N) := by
    unfold J
    linarith only [h₁,Nat.ceil_lt_add_one (sqrt_nonneg (scale N))]
  have h₃ : ((J:ℝ)+1)^2 ≤ 9*scale N := by
    refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq ?_
    rw [mul_pow,sq_sqrt ht']
    norm_num
  have h₄ : scale N ≤ (J:ℝ)^2 := (sq_sqrt ht').symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hh 2)
  refine ⟨hT,J,?_,h₃,?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄
      (by positivity : 0 ≤ b^J)) hD.le).trans hp'
  · rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hq'
    have h₅ : scale N ≤ N := rpow_le_self_of_one_le (x := (N:ℝ)) (y := 3/4) (by exact_mod_cast hN) (by norm_num)
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (L:ℝ))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (L:ℝ)),hq']

/-- Simultaneous integer widths, including the terminal unit-width case.
The first sum counts discarded observations and contributions of all residue
classes; the second inequality controls the union-bound cost. -/
theorem exists_widths (hL : 0 < L) (j : ℕ) (hA : 0 ≤ A) (hC : 0 < C)
    (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ N : ℕ in atTop,
      let H := (2:ℕ)^(N+j)
      let T := scale N
      ∃ (J : ℕ) (M : ℕ → ℕ), (∀ k, 0 < M k) ∧ M J = 1 ∧
        8 * (↑(L*(J+1) + ∑ k ∈ range (J+1), L*(k+1)*(128*(H*M k)) : ℕ) : ℝ) ≤
          P * (2:ℝ)^N * T ∧ (L:ℝ)*((J:ℝ)+1)^2 ≤ H ∧
        ∀ k, (A*q^k)*(C*H*T^2)/M k ≤ 128*((H:ℝ)*M k)/(2*(exp 1-1)) := by
  let b := √((1+q)/2)
  have hb : 0 < b := sqrt_pos.mpr (by positivity)
  have hb' : b < 1 := by unfold b; rw [← not_le,one_le_sqrt]; linarith
  have hqb : q ≤ b^2 := by unfold b; rw [sq_sqrt (by positivity)]; linarith
  let D := 1 + A*C*(2*(exp 1-1))
  have he : 0 < exp 1 - 1 := by linarith [add_one_le_exp 1]
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD := zero_lt_one.trans_le hd
  have hd' : A*C*(2*(exp 1-1)) ≤ D^2 :=
    (show A*C*(2*(exp 1-1)) ≤ D from le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ hd (by decide : 2 ≠ 0))
  let W := D*(∑' k : ℕ, ((k:ℝ)+1)*b^k)+9
  have hw : 0 < W := add_pos_of_nonneg_of_pos
    (mul_nonneg hD.le (tsum_nonneg fun _ => by positivity)) (by norm_num)
  refine ⟨8*((2:ℝ)^j + L*128*2^j*W),by positivity,?_⟩
  filter_upwards [eventual_cutoff L hD hb hb'] with N hh
  obtain ⟨ht,J,hend,hj,hcount⟩ := hh
  let H := (2:ℕ)^(N+j)
  let T := scale N
  let M := fun k : ℕ => ⌈D*T*b^k⌉₊
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hM (k) : 0 < M k := Nat.ceil_pos.mpr (by positivity)
  have hH : (2:ℝ)^N ≤ H := by
    unfold H
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hh' : (L:ℝ)*((J:ℝ)+1)^2 ≤ H := hcount.trans hH
  refine ⟨J,M,hM,le_antisymm (Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact hend)) (hM J),?_,hh',
    fun k => budget hA hC ht'.le hq hb.le hqb hD hd' (hM k) (Nat.le_ceil _)⟩
  have hp : (L:ℝ)*((J:ℝ)+1) ≤ (H:ℝ)*T := by
    refine le_trans ?_ (hh'.trans (le_mul_of_one_le_right (by positivity) ht))
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by simp) (by decide : 2 ≠ 0)) (by positivity)
  have hs : ∑ k ∈ range (J+1), (L:ℝ)*((k:ℝ)+1)*(128*((H:ℝ)*M k)) ≤
      (L:ℝ)*128*H*(W*T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_sum hD ht hb hb' J hj)
      (by positivity : 0 ≤ (L:ℝ)*128*H))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun k _ => by dsimp only [M,T]; ring)
  have heq : (H:ℝ) = (2:ℝ)^N * 2^j := by unfold H; push_cast; rw [pow_add]
  push_cast
  have hH' : (H:ℝ) = (2:ℝ)^(N+j) := by simp [H]
  simp only [← hH']
  refine (mul_le_mul_of_nonneg_left (add_le_add hp hs) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [heq]
  ring

end KiwiLean.P5a.Spread
