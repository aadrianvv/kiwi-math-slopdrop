module

public import KiwiLean.P5a.SparseRadius
public import KiwiLean.P5a.DyadicLadder

/-! # Dense unit-precision stream and arbitrary quantized coefficients

Decoding just one stream rather than the comparison pair includes the
terminal leaf level. The same coefficient dictionary is used for signs
and for integer multiples of the weight-change mesh. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {m d n : ℕ} {r : ℤ} {ρ c C : ℝ} {D D' : ClockTree}
    {l l' : Records} {K : ℝ → ℝ} {W : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def unitWord (m : ℕ) (ρ c : ℝ) (D : ClockTree) (r : ℤ) (d : ℕ) (l : Records) :=
  let S := (univ : Finset (ClockNode m))
  PolicyCode.pair (describe ρ D S, recordCode ρ c D S r d l)

def UnitFits (m : ℕ) (ρ : ℝ) (r : ℤ) (d : ℕ) (D : ClockTree) (l : Records) :=
  (∀ p, ⌊D 0 p / ρ^(2/3:ℝ)⌋ = 0) ∧
  l.length = (enumerate (univ : Finset (ClockNode m)) r d).length

theorem unitWord_recover (hv : UnitFits m ρ r d D l) (hv' : UnitFits m ρ r d D' l')
    (h : unitWord m ρ c D r d l = unitWord m ρ c D' r d l') : l = l' := by
  let S := (univ : Finset (ClockNode m))
  have hh := PolicyCode.pair_injective h
  have hs : describe ρ D S = describe ρ D' S := congrArg Prod.fst hh
  have hroot (p) : ⌊D 0 p / ρ^(2/3:ℝ)⌋ = ⌊D' 0 p / ρ^(2/3:ℝ)⌋ :=
    (hv.1 p).trans (hv'.1 p).symm
  apply SparseScan.recover (q := SparseScan.predict c (estimates ρ D S r d))
    (q' := SparseScan.predict c (estimates ρ D' S r d)) (congrArg Prod.snd hh)
  intro i hi
  rw [hv.2] at hi
  have hn := (mem_leaves.mp (label_mem hi)).1
  have hb : (label S r d i).2 ∈ both S (label S r d i).1 := mem_union.mpr (Or.inl hn)
  unfold SparseScan.predict estimates rounded
  rw [recovered_density hs hroot ((node_depth hn).trans (Nat.le_succ _)) hb]

noncomputable def readUnit (m : ℕ) (ρ c : ℝ) (r : ℤ) (d : ℕ) (u : List Bool) : Records := by
  classical
  exact if h : ∃ l D, UnitFits m ρ r d D l ∧ unitWord m ρ c D r d l = u then
    Classical.choose h else []

theorem readUnit_word (hv : UnitFits m ρ r d D l) (c : ℝ) :
    readUnit m ρ c r d (unitWord m ρ c D r d l) = l := by
  have h : ∃ l' D', UnitFits m ρ r d D' l' ∧
      unitWord m ρ c D' r d l' = unitWord m ρ c D r d l := ⟨l,D,hv,rfl⟩
  rw [readUnit, dite_eq_left h]
  obtain ⟨D',hv',he⟩ := Classical.choose_spec h
  exact unitWord_recover hv' hv he

noncomputable def coeffWord (a : ClockNode m → ℤ) :=
  PolicyCode.encodeSigned ((univ : Finset (ClockNode m)).toList.map a)

theorem coeffWord_injective : Function.Injective (coeffWord (m := m)) := by
  intro a b he
  funext p
  exact List.map_inj_left.mp (PolicyCode.encodeSigned_injective he) p (by simp)

noncomputable def coeff (ρ : ℝ) (a : ClockNode m → ℤ) (p : ClockNode m) := (a p : ℝ) / ρ

theorem coeff_bits (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (a : ClockNode m → ℤ) (ha : ∀ p, |coeff ρ a p| ≤ 2) :
    ((coeffWord a).length : ℝ) ≤ 15 * (2:ℝ)^m * log (2*ρ) := by
  have hr := zero_lt_one.trans_le hρ
  let s := (univ : Finset (ClockNode m))
  have hb (p : ClockNode m) : ((a p).natAbs:ℝ) ≤ 2*ρ := by
    have hh := ha p
    rw [coeff,abs_div,abs_of_pos hr] at hh
    simpa using (div_le_iff₀ hr).mp hh
  have hs : (((s.toList.map a).map Int.natAbs).sum:ℝ) ≤ (s.toList.map a).length * (2*ρ) := by
    rw [List.map_map,Finset.sum_map_toList,Nat.cast_sum,List.length_map,length_toList]
    exact (sum_le_sum (s := s) fun p _ => hb p).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have ht := PolicyCode.encodeSigned_length_of_sum_le _ (by positivity) hs
  rw [List.length_map,length_toList,card_univ,card_clockNode,Nat.cast_pow,Nat.cast_ofNat] at ht
  have he := log_le_log (by positivity : 0 < 1+2*ρ) (show 1+2*ρ ≤ (2*ρ)^2 by nlinarith)
  rw [log_pow] at he
  norm_num at he
  exact ht.trans ((mul_le_mul_of_nonneg_left (show 1+log (1+2*ρ) ≤ 3*log (2*ρ) by linarith)
    (by positivity)).trans_eq (by ring))

abbrev UnitIndex (m : ℕ) := (ClockNode m → ℤ) × List Bool

noncomputable def unitCode (x : UnitIndex m) := PolicyCode.pair (coeffWord x.1,x.2)

theorem unitCode_injective : Function.Injective (unitCode (m := m)) :=
  PolicyCode.pair_comp_injective coeffWord_injective (Function.injective_id)

noncomputable def unitConstant (C : ℝ) := 78 + 30*headerConstant + 2*streamConstant C

theorem unitConstant_pos (h₀ : 0 ≤ C) : 0 < unitConstant C := by
  have hh : 0 ≤ headerConstant := by
    have h := log_nonneg (by norm_num : (1:ℝ) ≤ 1 + 2*48)
    unfold headerConstant
    positivity
  have hs := streamConstant_nonneg h₀
  unfold unitConstant
  positivity

theorem unit_bits (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hC : ∀ x, K x ≤ c/2)
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ)) (hN : log n ≤ (2:ℝ)^m)
    (hd : m ≤ d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (hocc : occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ)
    (he : ChargeBound K W (univ : Finset (ClockNode m)) r d c z n ρ C)
    (a : ClockNode m → ℤ) (ha : ∀ p, |coeff ρ a p| ≤ 2) :
    let D := density K W z n r d
    let l := transcript K W (univ : Finset (ClockNode m)) r d c z n
    let w := unitWord m ρ c D r d l
    (((unitCode (a,w)).length:ℝ) + log n) / (2:ℝ)^m ≤ unitConstant C * log (2*ρ) := by
  intro D l w
  let S := (univ : Finset (ClockNode m))
  have hr := zero_lt_one.trans_le hρ
  have hn : (2:ℝ)^m ≠ 0 := by positivity
  have hh (j) : (𝔼 p, D j p) ≤ ρ := (density_mean_le hK hz j).trans hocc
  have hD : ∀ j p, 0 ≤ D j p := density_nonneg hK
  have hh' : 0 ≤ headerConstant := by
    have h := log_nonneg (by norm_num : (1:ℝ) ≤ 1 + 2*48)
    unfold headerConstant
    positivity
  have h₁ : ((describe ρ D S).length:ℝ) ≤
      headerConstant * (2:ℝ)^m * (6*log (2*ρ)) := by
    have hd' := describe_length (S := S) univ_nonempty hρ hD hh
    simp only [S,card_univ, card_clockNode, Nat.cast_pow, Nat.cast_ofNat, div_self hn,
      log_one, add_zero, one_pow, mul_one] at hd'
    exact hd'.trans (mul_le_mul_of_nonneg_left (by linarith only [hl,factor_log_bound hρ hD hh m])
      (mul_nonneg hh' (by positivity)))
  have h₂ : ((recordCode ρ c D S r d l).length:ℝ) ≤
      streamConstant C * (2:ℝ)^m * (2*log (2*ρ)) := by
    have hd' := record_bits (S := S) hK hc zero_lt_one (by simpa using hC) hr
      (one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3)) univ_nonempty hd hz h₀
      (by simpa using he : ChargeBound K W S r d (c*1) z n ρ C)
    simp only [S,card_univ, card_clockNode, Nat.cast_pow, Nat.cast_ofNat, div_self hn,
      log_one, add_zero, one_pow, mul_one,div_one] at hd'
    have hR : ρ^(2/3:ℝ) ≤ 2*ρ := by
      have hh' := rpow_le_rpow_of_exponent_le hρ (by norm_num : (2:ℝ)/3 ≤ 1)
      rw [rpow_one] at hh'
      linarith
    have ht := log_le_log (by positivity) hR
    exact hd'.trans (mul_le_mul_of_nonneg_left (by linarith only [hl,ht])
      (mul_nonneg (streamConstant_nonneg h₀) (by positivity)))
  have h₃ : (w.length : ℝ) ≤ 1 + 5*((describe ρ D S).length:ℝ) +
      (recordCode ρ c D S r d l).length := PolicyCode.pair_length _
  have h₄ : ((unitCode (a,w)).length:ℝ) ≤ 1 + 5*((coeffWord a).length:ℝ) + w.length :=
    PolicyCode.pair_length _
  have h₅ := le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^m) hl
  have h₆ : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)]
  unfold unitConstant
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hN,coeff_bits hρ hl a ha]

end KiwiLean.P5a.SparseReplay
