import KiwiLean.R229.Composition
import Mathlib.Tactic

namespace KiwiLean.R229

def ones (n : ℕ) : Fin n → ℕ := fun _ => 1
def zeros (n : ℕ) : Fin n → ℕ := fun _ => 0

def sharpA : Fin 25 → ℕ := Fin.cons 804 (Fin.cons 413 (ones 23))
def sharpB : Fin 25 → ℕ := Fin.cons 413 (Fin.cons 804 (ones 23))
def sharpC : Fin 25 → ℕ := Fin.cons 413 (Fin.cons 413 (ones 23))
def sharpE : Fin 25 → ℕ :=
  Fin.cons 0 (Fin.cons 0 (Fin.append (fun _ : Fin 5 => 248) (zeros 18)))
def sharpSmall : Fin 25 → ℕ :=
  Fin.cons 0 (Fin.cons 0 (Fin.append (ones 5) (zeros 18)))

theorem deg_const (c n : ℕ) : deg (fun _ : Fin n => c) = n * c := by
  simp [deg, mul_comm]

theorem deg_ones (n : ℕ) : deg (ones n) = n := by
  change deg (fun _ : Fin n => 1) = n
  rw [deg_const]
  norm_num

theorem deg_zeros (n : ℕ) : deg (zeros n) = 0 := by
  change deg (fun _ : Fin n => 0) = 0
  rw [deg_const]
  norm_num

theorem deg_sharpA : deg sharpA = 1240 := by
  norm_num [sharpA, deg_cons, deg_ones]

theorem deg_sharpB : deg sharpB = 1240 := by
  norm_num [sharpB, deg_cons, deg_ones]

theorem deg_sharpC : deg sharpC = 849 := by
  norm_num [sharpC, deg_cons, deg_ones]

theorem deg_sharpE : deg sharpE = 1240 := by
  norm_num [sharpE, deg_cons, deg_append, deg_const, deg_zeros]

theorem deg_sharpSmall : deg sharpSmall = 5 := by
  norm_num [sharpSmall, deg_cons, deg_append, deg_ones, deg_zeros]

theorem cap_sharpA_sharpB : cap sharpA sharpB = sharpC := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cap, sharpA, sharpB, sharpC]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [cap, sharpA, sharpB, sharpC]
    · simp [cap, sharpA, sharpB, sharpC, ones]

theorem cap_cons_ones_sharpE (a b : ℕ) :
    cap (Fin.cons a (Fin.cons b (ones 23))) sharpE = sharpSmall := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cap, sharpE, sharpSmall]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [cap, sharpE, sharpSmall]
    · refine Fin.addCases (m := 5) (n := 18) ?_ ?_ j
      · intro i
        simp [cap, sharpE, sharpSmall, ones]
      · intro i
        simp [cap, sharpE, sharpSmall, zeros]

theorem cap_sharpA_sharpE : cap sharpA sharpE = sharpSmall := by
  simpa [sharpA] using cap_cons_ones_sharpE 804 413

theorem cap_sharpB_sharpE : cap sharpB sharpE = sharpSmall := by
  simpa [sharpB] using cap_cons_ones_sharpE 413 804

theorem cap_sharpC_sharpE : cap sharpC sharpE = sharpSmall := by
  simpa [sharpC] using cap_cons_ones_sharpE 413 413

theorem card_box_ones (n : ℕ) : (box (ones n)).card = 2 ^ n := by
  rw [card_box]
  simp [ones]

theorem rank_sharpA_of_middle {k : ℕ} (hlow : 436 ≤ k) (hhigh : k ≤ 804) :
    rank sharpA k = 414 * 2 ^ 23 := by
  rw [sharpA]
  have h := rank_cons_eq_card_of_middle (a := 804) (R := Fin.cons 413 (ones 23)) (k := k)
    (by norm_num [deg_cons, deg_ones]; omega) hhigh
  rw [h, card_box_cons, card_box_ones]

theorem rank_sharpB_of_middle {k : ℕ} (hlow : 436 ≤ k) (hhigh : k ≤ 804) :
    rank sharpB k = 414 * 2 ^ 23 := by
  rw [sharpB]
  have h := rank_cons_cons_eq_card_of_middle (a := 804) (b := 413) (R := ones 23) (k := k)
    (by omega) (by norm_num [deg_ones]; omega) hhigh
  rw [h, card_box_ones]

theorem rankDrop_sharpC_of_middle {k : ℕ} (hlow : 436 ≤ k) (hhigh : k ≤ 826) :
    (rank sharpC k : ℤ) - (rank sharpC (k + 1) : ℤ) = 2 ^ 23 := by
  rw [sharpC]
  have h := rankDrop_cons_cons_eq_card_of_middle (b := 413) (R := ones 23) (k := k)
    (by norm_num [deg_cons, deg_ones]; omega) (by norm_num [deg_cons, deg_ones]; omega)
    (by norm_num [deg_ones]; omega) (by omega)
  rw [h, card_box_ones]
  norm_num

theorem rank_sharpE (k : ℕ) : rank sharpE k = rank (fun _ : Fin 5 => 248) k := by
  rw [sharpE, rank_cons_zero, rank_cons_zero]
  change rank (Fin.append (fun _ : Fin 5 => 248) (fun _ : Fin 18 => 0)) k = _
  rw [rank_append_zero]

theorem rank_sharpSmall_eq_zero {k : ℕ} (hk : 5 < k) : rank sharpSmall k = 0 := by
  apply rank_eq_zero_of_lt
  norm_num [deg_sharpSmall]
  omega

theorem rank_cap_sharpA_sharpE_eq_zero {k : ℕ} (hk : 5 < k) :
    rank (cap sharpA sharpE) k = 0 := by
  rw [cap_sharpA_sharpE]
  exact rank_sharpSmall_eq_zero hk

theorem rank_cap_sharpB_sharpE_eq_zero {k : ℕ} (hk : 5 < k) :
    rank (cap sharpB sharpE) k = 0 := by
  rw [cap_sharpB_sharpE]
  exact rank_sharpSmall_eq_zero hk

theorem rank_cap_sharpC_sharpE_eq_zero {k : ℕ} (hk : 5 < k) :
    rank (cap sharpC sharpE) k = 0 := by
  rw [cap_sharpC_sharpE]
  exact rank_sharpSmall_eq_zero hk

theorem rankDrop_sharpE (k : ℕ) (hk : k < 1240) :
    (rank sharpE k : ℤ) - (rank sharpE (k + 1) : ℤ) =
      (rank (fun _ : Fin 5 => 248) (1240 - k) : ℤ) -
        (rank (fun _ : Fin 5 => 248) (1240 - k - 1) : ℤ) := by
  have h0 := rank_compl (V := sharpE) (k := k) (by rw [deg_sharpE]; omega)
  have h1 := rank_compl (V := sharpE) (k := k + 1) (by rw [deg_sharpE]; omega)
  rw [deg_sharpE] at h0 h1
  rw [rank_sharpE k, rank_sharpE (1240 - k)] at h0
  rw [rank_sharpE (k + 1), rank_sharpE (1240 - (k + 1))] at h1
  rw [rank_sharpE k, rank_sharpE (k + 1)]
  rw [h0, h1]
  have ht : 1240 - (k + 1) = 1240 - k - 1 := by omega
  rw [ht]

set_option maxRecDepth 10000 in
theorem rankDrop_sharpE_802 :
    (rank sharpE 802 : ℤ) - (rank sharpE 803 : ℤ) = 8390860 := by
  have h := rankDrop_sharpE 802 (by norm_num)
  have hd := drop_const_five (c := 248) (t := 438) (by norm_num) (by norm_num)
  have ht0 : 1240 - 802 = 438 := by norm_num
  have ht1 : 1240 - 802 - 1 = 437 := by norm_num
  have ht2 : 438 + 3 = 441 := by norm_num
  have ht3 : 438 - 248 + 2 = 192 := by norm_num
  rw [ht0, ht1] at h
  rw [ht2, ht3] at hd
  rw [h]
  exact hd.trans (by norm_num [Nat.choose])

set_option maxRecDepth 10000 in
theorem rankDrop_sharpE_803 :
    (rank sharpE 803 : ℤ) - (rank sharpE 804 : ℤ) = 8385005 := by
  have h := rankDrop_sharpE 803 (by norm_num)
  have hd := drop_const_five (c := 248) (t := 437) (by norm_num) (by norm_num)
  have ht0 : 1240 - 803 = 437 := by norm_num
  have ht1 : 1240 - 803 - 1 = 436 := by norm_num
  have ht2 : 437 + 3 = 440 := by norm_num
  have ht3 : 437 - 248 + 2 = 191 := by norm_num
  rw [ht0, ht1] at h
  rw [ht2, ht3] at hd
  rw [h]
  exact hd.trans (by norm_num [Nat.choose])

/-- Rank numbers of the union of three exponent boxes. -/
noncomputable def hrank3 {r : ℕ} (A B E : Fin r → ℕ) (k : ℕ) : ℕ :=
  ((box A ∪ box B ∪ box E).filter (fun v => ∑ i, v i = k)).card

theorem hrank3_inclusion_exclusion {r : ℕ} (A B E : Fin r → ℕ) (k : ℕ) :
    hrank3 A B E k + rank (cap A B) k + rank (cap A E) k + rank (cap B E) k =
      rank A k + rank B k + rank E k + rank (cap (cap A B) E) k := by
  classical
  let p := fun v : Fin r → ℕ => ∑ i, v i = k
  have h := card_union_three ((box A).filter p) ((box B).filter p) ((box E).filter p)
  simpa only [hrank3, rank, p, ← Finset.filter_union, ← Finset.filter_inter_distrib, box_cap] using h

/-- Integer successive drop of a three-box rank sequence. -/
noncomputable def rankDrop3 {r : ℕ} (A B E : Fin r → ℕ) (k : ℕ) : ℤ :=
  (hrank3 A B E k : ℤ) - (hrank3 A B E (k + 1) : ℤ)

theorem rankDrop3_sharp_eq_sub {k : ℕ} (hlow : 436 ≤ k) (hhigh : k < 804) :
    rankDrop3 sharpA sharpB sharpE k =
      ((rank sharpE k : ℤ) - (rank sharpE (k + 1) : ℤ)) - 2 ^ 23 := by
  have hIE0 := hrank3_inclusion_exclusion sharpA sharpB sharpE k
  have hIE1 := hrank3_inclusion_exclusion sharpA sharpB sharpE (k + 1)
  have hIE0z : (hrank3 sharpA sharpB sharpE k : ℤ) + (rank (cap sharpA sharpB) k : ℤ) +
      (rank (cap sharpA sharpE) k : ℤ) + (rank (cap sharpB sharpE) k : ℤ) =
      (rank sharpA k : ℤ) + (rank sharpB k : ℤ) + (rank sharpE k : ℤ) +
        (rank (cap (cap sharpA sharpB) sharpE) k : ℤ) := by exact_mod_cast hIE0
  have hIE1z : (hrank3 sharpA sharpB sharpE (k + 1) : ℤ) +
      (rank (cap sharpA sharpB) (k + 1) : ℤ) + (rank (cap sharpA sharpE) (k + 1) : ℤ) +
      (rank (cap sharpB sharpE) (k + 1) : ℤ) =
      (rank sharpA (k + 1) : ℤ) + (rank sharpB (k + 1) : ℤ) + (rank sharpE (k + 1) : ℤ) +
        (rank (cap (cap sharpA sharpB) sharpE) (k + 1) : ℤ) := by exact_mod_cast hIE1
  rw [cap_sharpA_sharpB] at hIE0z hIE1z
  have hAE0 := rank_cap_sharpA_sharpE_eq_zero (k := k) (by omega)
  have hAE1 := rank_cap_sharpA_sharpE_eq_zero (k := k + 1) (by omega)
  have hBE0 := rank_cap_sharpB_sharpE_eq_zero (k := k) (by omega)
  have hBE1 := rank_cap_sharpB_sharpE_eq_zero (k := k + 1) (by omega)
  have hCE0 := rank_cap_sharpC_sharpE_eq_zero (k := k) (by omega)
  have hCE1 := rank_cap_sharpC_sharpE_eq_zero (k := k + 1) (by omega)
  rw [hAE0, hBE0, hCE0] at hIE0z
  rw [hAE1, hBE1, hCE1] at hIE1z
  have hA0 := rank_sharpA_of_middle (k := k) hlow (by omega)
  have hA1 := rank_sharpA_of_middle (k := k + 1) (by omega) (by omega)
  have hB0 := rank_sharpB_of_middle (k := k) hlow (by omega)
  have hB1 := rank_sharpB_of_middle (k := k + 1) (by omega) (by omega)
  have hAz : (rank sharpA k : ℤ) = (rank sharpA (k + 1) : ℤ) := by
    exact_mod_cast hA0.trans hA1.symm
  have hBz : (rank sharpB k : ℤ) = (rank sharpB (k + 1) : ℤ) := by
    exact_mod_cast hB0.trans hB1.symm
  have hC := rankDrop_sharpC_of_middle (k := k) hlow (by omega)
  unfold rankDrop3
  omega

theorem rankDrop3_sharp_802 : rankDrop3 sharpA sharpB sharpE 802 = 2252 := by
  rw [rankDrop3_sharp_eq_sub (by norm_num) (by norm_num), rankDrop_sharpE_802]
  norm_num

theorem rankDrop3_sharp_803 : rankDrop3 sharpA sharpB sharpE 803 = -3603 := by
  rw [rankDrop3_sharp_eq_sub (by norm_num) (by norm_num), rankDrop_sharpE_803]
  norm_num

theorem sharpA_ne_sharpB : sharpA ≠ sharpB := by
  intro h
  have h0 := congrFun h 0
  norm_num [sharpA, sharpB] at h0

theorem sharpA_ne_sharpE : sharpA ≠ sharpE := by
  intro h
  have h0 := congrFun h 0
  norm_num [sharpA, sharpE] at h0

theorem sharpB_ne_sharpE : sharpB ≠ sharpE := by
  intro h
  have h0 := congrFun h 0
  norm_num [sharpB, sharpE] at h0

theorem eq_of_le_of_deg_eq {r : ℕ} {A B : Fin r → ℕ}
    (hle : ∀ i, A i ≤ B i) (hdeg : deg A = deg B) : A = B := by
  rw [deg, deg] at hdeg
  funext i
  have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := A) (g := B)
    (fun j _ => hle j)).mp hdeg
  exact hall i (Finset.mem_univ i)

/-- Equal-degree maximal monomials are pairwise incomparable precisely when they are distinct. -/
def Incomparable {r : ℕ} (A B : Fin r → ℕ) : Prop :=
  (¬∀ i, A i ≤ B i) ∧ (¬∀ i, B i ≤ A i)

theorem incomparable_of_deg_eq_of_ne {r : ℕ} {A B : Fin r → ℕ}
    (hdeg : deg A = deg B) (hne : A ≠ B) : Incomparable A B := by
  constructor
  · intro hle
    exact hne (eq_of_le_of_deg_eq hle hdeg)
  · intro hle
    exact hne (eq_of_le_of_deg_eq hle hdeg.symm).symm

theorem incomparable_sharpA_sharpB : Incomparable sharpA sharpB :=
  incomparable_of_deg_eq_of_ne (deg_sharpA.trans deg_sharpB.symm) sharpA_ne_sharpB

theorem incomparable_sharpA_sharpE : Incomparable sharpA sharpE :=
  incomparable_of_deg_eq_of_ne (deg_sharpA.trans deg_sharpE.symm) sharpA_ne_sharpE

theorem incomparable_sharpB_sharpE : Incomparable sharpB sharpE :=
  incomparable_of_deg_eq_of_ne (deg_sharpB.trans deg_sharpE.symm) sharpB_ne_sharpE

/-- Explicit type-three sharpness witness for the universal unimodality threshold. -/
theorem ranked_type_three_nonunimodal :
    deg sharpA = 1240 ∧ deg sharpB = 1240 ∧ deg sharpE = 1240 ∧
      Incomparable sharpA sharpB ∧ Incomparable sharpA sharpE ∧ Incomparable sharpB sharpE ∧
      hrank3 sharpA sharpB sharpE 803 < hrank3 sharpA sharpB sharpE 802 ∧
      hrank3 sharpA sharpB sharpE 803 < hrank3 sharpA sharpB sharpE 804 := by
  refine ⟨deg_sharpA, deg_sharpB, deg_sharpE, incomparable_sharpA_sharpB,
    incomparable_sharpA_sharpE, incomparable_sharpB_sharpE, ?_, ?_⟩
  · have h := rankDrop3_sharp_802
    have hz : (0 : ℤ) < (hrank3 sharpA sharpB sharpE 802 : ℤ) -
        (hrank3 sharpA sharpB sharpE 803 : ℤ) := by
      unfold rankDrop3 at h
      have he : 802 + 1 = 803 := by norm_num
      rw [he] at h
      omega
    exact_mod_cast (sub_pos.mp hz)
  · have h := rankDrop3_sharp_803
    have hz : (hrank3 sharpA sharpB sharpE 803 : ℤ) -
        (hrank3 sharpA sharpB sharpE 804 : ℤ) < 0 := by
      unfold rankDrop3 at h
      have he : 803 + 1 = 804 := by norm_num
      rw [he] at h
      omega
    exact_mod_cast (sub_neg.mp hz)

/-- Complete R229 ranked closure: arbitrary type-two unimodality and an explicit
nonunimodal type-three witness proving that the universal type threshold is sharp. -/
theorem r229_ranked_closure :
    (∀ {r : ℕ} (A B : Fin r → ℕ), nint A = nint B → nint (cap A B) < nint A →
      RankUnimodal A B) ∧
    (deg sharpA = 1240 ∧ deg sharpB = 1240 ∧ deg sharpE = 1240 ∧
      Incomparable sharpA sharpB ∧ Incomparable sharpA sharpE ∧ Incomparable sharpB sharpE ∧
      hrank3 sharpA sharpB sharpE 803 < hrank3 sharpA sharpB sharpE 802 ∧
      hrank3 sharpA sharpB sharpE 803 < hrank3 sharpA sharpB sharpE 804) := by
  constructor
  · intro r A B hAB hC
    exact ranked_type_two_unimodal hAB hC
  · exact ranked_type_three_nonunimodal

#print axioms KiwiLean.R229.rankDrop_sharpE_802
#print axioms KiwiLean.R229.rankDrop_sharpE_803
#print axioms KiwiLean.R229.hrank3_inclusion_exclusion
#print axioms KiwiLean.R229.rankDrop3_sharp_eq_sub
#print axioms KiwiLean.R229.rankDrop3_sharp_802
#print axioms KiwiLean.R229.rankDrop3_sharp_803
#print axioms KiwiLean.R229.ranked_type_three_nonunimodal
#print axioms KiwiLean.R229.r229_ranked_closure

end KiwiLean.R229
