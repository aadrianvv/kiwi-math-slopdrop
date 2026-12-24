import KiwiLean.R229.Closure
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic

namespace KiwiLean.R229

open Finset

variable {r : ℕ}

theorem sum_multiset_count {α : Type*} [Fintype α] [DecidableEq α] (s : Multiset α) :
    (∑ a, s.count a) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.card_cons, ← ih]
      simp [Multiset.count_cons, Finset.sum_add_distrib]

/-- The multiset with prescribed multiplicities on a finite type. -/
def countsMultiset {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℕ) : Multiset α :=
  ∑ a, Multiset.replicate (x a) a

theorem count_sum_replicate {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℕ) (a : α) :
    (s.sum fun b => Multiset.replicate (x b) b).count a =
      s.sum fun b => if b = a then x b else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Multiset.count_add, ih,
        Multiset.count_replicate]

theorem count_countsMultiset {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℕ) (a : α) : (countsMultiset x).count a = x a := by
  classical
  unfold countsMultiset
  rw [count_sum_replicate]
  simp

theorem card_countsMultiset {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℕ) : (countsMultiset x).card = ∑ a, x a := by
  rw [← sum_multiset_count (countsMultiset x)]
  apply Finset.sum_congr rfl
  intro a _
  exact count_countsMultiset x a

/-- Exponent vectors of total degree `n` are equivalent to `n`-element multisets. -/
def symAntidiagonalEquiv (r n : ℕ) :
    Sym (Fin r) n ≃ {x : Fin r → ℕ // x ∈ Finset.Nat.antidiagonalTuple r n} where
  toFun s := ⟨fun i => s.1.count i, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact (sum_multiset_count s.1).trans s.2⟩
  invFun x := ⟨countsMultiset x.1, by
    rw [card_countsMultiset]
    exact Finset.Nat.mem_antidiagonalTuple.mp x.2⟩
  left_inv s := by
    apply Sym.ext
    ext a
    exact count_countsMultiset (fun i => s.1.count i) a
  right_inv x := by
    apply Subtype.ext
    funext a
    exact count_countsMultiset x.1 a

/-- **Stars and bars.** The number of `r`-tuples of naturals with sum `n` is a binomial coefficient. -/
theorem card_antidiagonalTuple (r n : ℕ) :
    (Finset.Nat.antidiagonalTuple r n).card = (r + n - 1).choose n := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_congr (symAntidiagonalEquiv r n)]
  simpa using (Sym.card_sym_eq_choose (α := Fin r) n)

theorem rank_const_eq_filter (c k : ℕ) :
    rank (fun _ : Fin r => c) k =
      ((Finset.Nat.antidiagonalTuple r k).filter (fun x => ∀ i, x i ≤ c)).card := by
  classical
  unfold rank
  congr 1
  ext x
  simp only [Finset.mem_filter, mem_box, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨hx, hsum⟩
    exact ⟨hsum, hx⟩
  · rintro ⟨hsum, hx⟩
    exact ⟨hx, hsum⟩

theorem sum_eq_card_filter_eq_one {r : ℕ} (x : Fin r → ℕ) (hx : ∀ i, x i ≤ 1) :
    (∑ i, x i) = (Finset.univ.filter (fun i => x i = 1)).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 1
  · simp [hi]
  · have hi0 : x i = 0 := by have := hx i; omega
    simp [hi0]

theorem rank_one_eq_choose (r k : ℕ) :
    rank (fun _ : Fin r => 1) k = r.choose k := by
  classical
  rw [rank]
  calc
    _ = (Finset.powersetCard k (Finset.univ : Finset (Fin r))).card := by
      apply Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = 1))
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_powersetCard]
        refine ⟨fun s _ => Finset.mem_univ _, ?_⟩
        rw [← hx.2]
        exact (sum_eq_card_filter_eq_one x (mem_box.mp hx.1)).symm
      · intro x hx y hy hxy
        rw [Finset.mem_filter] at hx hy
        funext i
        have hmem := congrArg (fun s : Finset (Fin r) => i ∈ s) hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hxi := mem_box.mp hx.1 i
        have hyi := mem_box.mp hy.1 i
        by_cases hi : x i = 1
        · have hy' : y i = 1 := hmem.mp hi
          omega
        · have hy' : ¬y i = 1 := fun hy' => hi (hmem.mpr hy')
          omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        let x : Fin r → ℕ := fun i => if i ∈ s then 1 else 0
        have hxbound : ∀ i, x i ≤ 1 := by
          intro i
          by_cases hi : i ∈ s <;> simp [x, hi]
        have hfilter : Finset.univ.filter (fun i => x i = 1) = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [x, hi]
        have hxmem : x ∈ (box (fun _ : Fin r => 1)).filter (fun v => ∑ i, v i = k) := by
          rw [Finset.mem_filter]
          refine ⟨mem_box.mpr hxbound, ?_⟩
          have hsum := sum_eq_card_filter_eq_one x hxbound
          rw [hfilter] at hsum
          exact hsum.trans hs.2
        exact ⟨x, hxmem, hfilter⟩
    _ = r.choose k := by simp

theorem sum_update {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ℕ) (i : α) (v : ℕ) :
    (∑ j, Function.update x i v j) = (∑ j ∈ Finset.univ.erase i, x j) + v := by
  classical
  calc
    (∑ j, Function.update x i v j) =
        (∑ j ∈ Finset.univ.erase i, Function.update x i v j) + Function.update x i v i :=
      (Finset.sum_erase_add Finset.univ (Function.update x i v) (Finset.mem_univ i)).symm
    _ = (∑ j ∈ Finset.univ.erase i, x j) + v := by
      rw [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _

/-- Tuples of sum `t` whose `i`-th coordinate exceeds `c`. -/
def violationTuples (r c t : ℕ) (i : Fin r) : Finset (Fin r → ℕ) :=
  (Finset.Nat.antidiagonalTuple r t).filter (fun x => c < x i)

theorem card_violationTuples {r c t : ℕ} (i : Fin r) (hct : c < t) :
    (violationTuples r c t i).card = (Finset.Nat.antidiagonalTuple r (t - (c + 1))).card := by
  classical
  let d := c + 1
  have hd : d = c + 1 := rfl
  unfold violationTuples
  apply Finset.card_bij (fun x _ => Function.update x i (x i - d))
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.Nat.mem_antidiagonalTuple] at hx ⊢
    rw [sum_update]
    have hs := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    rw [hx.1] at hs
    dsimp [d] at *
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have hxi : d ≤ x i := by dsimp [d]; omega
    have hyi : d ≤ y i := by dsimp [d]; omega
    funext j
    by_cases hji : j = i
    · subst j
      have h := congrFun hxy i
      simp only [Function.update_self] at h
      omega
    · have h := congrFun hxy j
      rw [Function.update_of_ne hji, Function.update_of_ne hji] at h
      exact h
  · intro y hy
    rw [Finset.Nat.mem_antidiagonalTuple] at hy
    let x := Function.update y i (y i + d)
    have hxsum : ∑ j, x j = t := by
      rw [show (∑ j, x j) = (∑ j ∈ Finset.univ.erase i, y j) + (y i + d) from sum_update y i _]
      have hs := Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
      rw [hy] at hs
      dsimp [d] at *
      omega
    have hxmem : x ∈ (Finset.Nat.antidiagonalTuple r t).filter (fun x => c < x i) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨hxsum, ?_⟩
      change c < Function.update y i (y i + d) i
      rw [Function.update_self]
      dsimp [d]
      omega
    refine ⟨x, hxmem, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp only [x, Function.update_self]
      dsimp [d]
      omega
    · simp [x, Function.update_of_ne hji]

theorem rank_const_add_violations {r c t : ℕ} (hct : c < t) (ht : t < 2 * (c + 1)) :
    rank (fun _ : Fin r => c) t + r * (Finset.Nat.antidiagonalTuple r (t - (c + 1))).card =
      (Finset.Nat.antidiagonalTuple r t).card := by
  classical
  let U := Finset.Nat.antidiagonalTuple r t
  let B := U.filter (fun x => ∀ i, x i ≤ c)
  let V := Finset.univ.biUnion (violationTuples r c t)
  have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (violationTuples r c t) := by
    intro i _ j _ hij
    change Disjoint (violationTuples r c t i) (violationTuples r c t j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [violationTuples, Finset.mem_filter] at hxi hxj
    have hsum := Finset.Nat.mem_antidiagonalTuple.mp hxi.1
    have hs := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    have hjle : x j ≤ ∑ k ∈ Finset.univ.erase i, x k := by
      apply Finset.single_le_sum (f := x) (s := Finset.univ.erase i)
      · intro k _
        exact Nat.zero_le _
      · exact Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [hsum] at hs
    omega
  have hVcard : V.card = r * (Finset.Nat.antidiagonalTuple r (t - (c + 1))).card := by
    change (Finset.univ.biUnion (violationTuples r c t)).card = _
    rw [Finset.card_biUnion hdisj]
    simp [card_violationTuples _ hct]
  have hunion : U.filter (fun x => ¬∀ i, x i ≤ c) = V := by
    ext x
    simp only [V, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      violationTuples]
    constructor
    · rintro ⟨hxU, hx⟩
      simp only [not_forall, not_le] at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, hxU, hi⟩
    · rintro ⟨i, hxU, hi⟩
      refine ⟨hxU, ?_⟩
      simp only [not_forall, not_le]
      exact ⟨i, hi⟩
  have hp := Finset.card_filter_add_card_filter_not (s := U) (p := fun x => ∀ i, x i ≤ c)
  change B.card + (U.filter (fun x => ¬∀ i, x i ≤ c)).card = U.card at hp
  rw [hunion] at hp
  change B.card + V.card = U.card at hp
  rw [rank_const_eq_filter]
  change B.card + r * (Finset.Nat.antidiagonalTuple r (t - (c + 1))).card = U.card
  rwa [← hVcard]

theorem rank_const_five_add_shift {c t : ℕ} (hct : c < t) (ht : t < 2 * (c + 1)) :
    rank (fun _ : Fin 5 => c) t + 5 * (t - c + 3).choose 4 = (t + 4).choose 4 := by
  have h := rank_const_add_violations (r := 5) hct ht
  have hU : (Finset.Nat.antidiagonalTuple 5 t).card = (t + 4).choose 4 := by
    rw [card_antidiagonalTuple]
    have hs := Nat.choose_symm (n := t + 4) (k := 4) (by omega)
    have htop : 5 + t - 1 = t + 4 := by omega
    have hbot : t + 4 - 4 = t := by omega
    simpa only [htop, hbot] using hs
  have hS : (Finset.Nat.antidiagonalTuple 5 (t - (c + 1))).card = (t - c + 3).choose 4 := by
    rw [card_antidiagonalTuple]
    have hs := Nat.choose_symm (n := t - c + 3) (k := 4) (by omega)
    have htop : 5 + (t - (c + 1)) - 1 = t - c + 3 := by omega
    have hbot : t - c + 3 - 4 = t - (c + 1) := by omega
    simpa only [htop, hbot] using hs
  rwa [hU, hS] at h

theorem drop_const_five {c t : ℕ} (hc : c + 1 < t) (ht : t < 2 * (c + 1)) :
    (rank (fun _ : Fin 5 => c) t : ℤ) - (rank (fun _ : Fin 5 => c) (t - 1) : ℤ) =
      ((t + 3).choose 3 : ℤ) - 5 * ((t - c + 2).choose 3 : ℤ) := by
  have ht0 := rank_const_five_add_shift (c := c) (t := t) (by omega) (by omega)
  have ht1 := rank_const_five_add_shift (c := c) (t := t - 1) (by omega) (by omega)
  have ht1' : rank (fun _ : Fin 5 => c) (t - 1) + 5 * (t - c + 2).choose 4 =
      (t + 3).choose 4 := by
    have htop : t - 1 - c + 3 = t - c + 2 := by omega
    have htop' : t - 1 + 4 = t + 3 := by omega
    simpa only [htop, htop'] using ht1
  have hc1 : (t + 4).choose 4 = (t + 3).choose 3 + (t + 3).choose 4 := by
    simpa [Nat.succ_eq_add_one, add_assoc] using Nat.choose_succ_succ (t + 3) 3
  have hc2 : (t - c + 3).choose 4 = (t - c + 2).choose 3 + (t - c + 2).choose 4 := by
    simpa [Nat.succ_eq_add_one, add_assoc] using Nat.choose_succ_succ (t - c + 2) 3
  have ht0z : (rank (fun _ : Fin 5 => c) t : ℤ) + 5 * ((t - c + 3).choose 4 : ℤ) =
      ((t + 4).choose 4 : ℤ) := by exact_mod_cast ht0
  have ht1z : (rank (fun _ : Fin 5 => c) (t - 1) : ℤ) + 5 * ((t - c + 2).choose 4 : ℤ) =
      ((t + 3).choose 4 : ℤ) := by exact_mod_cast ht1'
  have hc1z : ((t + 4).choose 4 : ℤ) = ((t + 3).choose 3 : ℤ) + ((t + 3).choose 4 : ℤ) := by
    exact_mod_cast hc1
  have hc2z : ((t - c + 3).choose 4 : ℤ) =
      ((t - c + 2).choose 3 : ℤ) + ((t - c + 2).choose 4 : ℤ) := by exact_mod_cast hc2
  omega

theorem sum_le_deg {r : ℕ} {V v : Fin r → ℕ} (hv : v ∈ box V) : (∑ i, v i) ≤ deg V := by
  rw [deg]
  exact Finset.sum_le_sum (fun i _ => (mem_box.mp hv) i)

theorem rank_cons_eq_card_of_middle {r a : ℕ} {R : Fin r → ℕ} {k : ℕ}
    (hlow : deg R ≤ k) (hhigh : k ≤ a) :
    rank (Fin.cons a R) k = (box R).card := by
  classical
  rw [rank]
  symm
  apply Finset.card_bij (fun (u : Fin r → ℕ) _ => Fin.cons (k - ∑ i, u i) u)
  · intro u hu
    rw [Finset.mem_filter]
    constructor
    · rw [mem_box]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (Nat.sub_le _ _).trans hhigh
      · exact mem_box.mp hu j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hs := sum_le_deg hu
      omega
  · intro u hu v hv huv
    exact congrArg Fin.tail huv
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨Fin.tail v, mem_box.mpr (fun i => mem_box.mp hv.1 i.succ), ?_⟩
    have hs := hv.2
    rw [Fin.sum_univ_succ] at hs
    change v 0 + (∑ i, Fin.tail v i) = k at hs
    have hhead : k - (∑ i, (Fin.tail v) i) = v 0 := by omega
    rw [hhead]
    exact Fin.cons_self_tail v

theorem card_box_cons {r : ℕ} (a : ℕ) (R : Fin r → ℕ) :
    (box (Fin.cons a R)).card = (a + 1) * (box R).card := by
  rw [card_box, card_box, Fin.prod_univ_succ]
  simp

theorem rank_cons_of_le {r a : ℕ} {R : Fin r → ℕ} {k : ℕ} (hak : a ≤ k) :
    rank (Fin.cons a R) k = ∑ j ∈ Finset.range (a + 1), rank R (k - j) := by
  have hp := p_cons a R (k : ℤ)
  rw [p_eq_rank (Fin.cons a R) k] at hp
  have hterm : ∀ j ∈ Finset.range (a + 1),
      p R ((k : ℤ) - (j : ℤ)) = (rank R (k - j) : ℤ) := by
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hcast : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by rw [Nat.cast_sub hjk]
    rw [hcast]
    exact p_eq_rank R (k - j)
  have hsum : (∑ j ∈ Finset.range (a + 1), p R ((k : ℤ) - (j : ℤ))) =
      ∑ j ∈ Finset.range (a + 1), (rank R (k - j) : ℤ) :=
    Finset.sum_congr rfl hterm
  rw [hsum] at hp
  exact_mod_cast hp

theorem rank_cons_cons_eq_card_of_middle {r a b : ℕ} {R : Fin r → ℕ} {k : ℕ}
    (hb : b ≤ k) (hlow : deg R + b ≤ k) (hhigh : k ≤ a) :
    rank (Fin.cons b (Fin.cons a R)) k = (b + 1) * (box R).card := by
  rw [rank_cons_of_le hb]
  have hterm : ∀ j ∈ Finset.range (b + 1), rank (Fin.cons a R) (k - j) = (box R).card := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply rank_cons_eq_card_of_middle <;> omega
  rw [Finset.sum_congr rfl hterm]
  simp

theorem D_cons_cons_eq_card_of_middle {r b : ℕ} {R : Fin r → ℕ} {k : ℕ}
    (hupper : 2 * k ≥ deg (Fin.cons b (Fin.cons b R)))
    (hvanish : deg (Fin.cons b R) < k + 1)
    (hlow : deg R + b ≤ k) (hhigh : k ≤ 2 * b) :
    D (Fin.cons b (Fin.cons b R)) (k : ℤ) = (box R).card := by
  rw [D_cons_high b (Fin.cons b R) (by simp only [nint]; exact_mod_cast hupper)]
  have hzero : p (Fin.cons b R) ((k : ℤ) + 1) = 0 := by
    apply p_zero_of_deg_lt
    simp only [nint]
    exact_mod_cast hvanish
  rw [hzero, sub_zero]
  have hbk : b ≤ k := by have := Nat.zero_le (deg R); omega
  have hcast : (k : ℤ) - (b : ℤ) = ((k - b : ℕ) : ℤ) := by rw [Nat.cast_sub hbk]
  rw [hcast, p_eq_rank]
  exact_mod_cast rank_cons_eq_card_of_middle (a := b) (R := R) (k := k - b) (by omega) (by omega)

theorem rankDrop_cons_cons_eq_card_of_middle {r b : ℕ} {R : Fin r → ℕ} {k : ℕ}
    (hupper : 2 * k ≥ deg (Fin.cons b (Fin.cons b R)))
    (hvanish : deg (Fin.cons b R) < k + 1)
    (hlow : deg R + b ≤ k) (hhigh : k ≤ 2 * b) :
    (rank (Fin.cons b (Fin.cons b R)) k : ℤ) -
      (rank (Fin.cons b (Fin.cons b R)) (k + 1) : ℤ) = (box R).card := by
  have h := D_cons_cons_eq_card_of_middle hupper hvanish hlow hhigh
  rw [D_eq_rdrop (by simp only [nint]; exact_mod_cast hupper)] at h
  have hp1 : p (Fin.cons b (Fin.cons b R)) ((k : ℤ) + 1) =
      (rank (Fin.cons b (Fin.cons b R)) (k + 1) : ℤ) := by
    have hcast : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by norm_num
    rw [hcast]
    exact p_eq_rank (Fin.cons b (Fin.cons b R)) (k + 1)
  rw [rdrop, p_eq_rank (Fin.cons b (Fin.cons b R)) k, hp1] at h
  exact h

theorem rank_cons_zero {r : ℕ} (R : Fin r → ℕ) (k : ℕ) :
    rank (Fin.cons 0 R) k = rank R k := by
  rw [rank_cons_of_le (Nat.zero_le k)]
  simp

theorem deg_append {m n : ℕ} (V : Fin m → ℕ) (W : Fin n → ℕ) :
    deg (Fin.append V W) = deg V + deg W := by
  rw [deg, deg, deg, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem rank_append_zero {m n : ℕ} (V : Fin m → ℕ) (k : ℕ) :
    rank (Fin.append V (fun _ : Fin n => 0)) k = rank V k := by
  classical
  rw [rank, rank]
  apply Finset.card_bij (fun v _ i => v (Fin.castAdd n i))
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    have hvbox := mem_box.mp hv.1
    have hv0 : ∀ j, v (Fin.natAdd m j) = 0 := by
      intro j
      have h := hvbox (Fin.natAdd m j)
      rw [Fin.append_right] at h
      omega
    constructor
    · rw [mem_box]
      intro i
      simpa only [Fin.append_left] using hvbox (Fin.castAdd n i)
    · have hs := hv.2
      rw [Fin.sum_univ_add] at hs
      have hz : (∑ j, v (Fin.natAdd m j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact hv0 j
      rwa [hz, add_zero] at hs
  · intro v hv w hw hvw
    rw [Finset.mem_filter] at hv hw
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact congrFun hvw j
    · intro j
      have hv0 := mem_box.mp hv.1 (Fin.natAdd m j)
      have hw0 := mem_box.mp hw.1 (Fin.natAdd m j)
      simp only [Fin.append_right] at hv0 hw0
      omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    let v : Fin (m + n) → ℕ := Fin.append u (fun _ => 0)
    have hvmem : v ∈ (box (Fin.append V (fun _ : Fin n => 0))).filter
        (fun v => ∑ i, v i = k) := by
      rw [Finset.mem_filter]
      constructor
      · rw [mem_box]
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simpa only [v, Fin.append_left] using mem_box.mp hu.1 j
        · intro j
          simp [v]
      · rw [Fin.sum_univ_add]
        simpa [v] using hu.2
    refine ⟨v, hvmem, ?_⟩
    funext i
    exact Fin.append_left _ _ _

theorem card_union_three {α : Type*} [DecidableEq α] (A B E : Finset α) :
    (A ∪ B ∪ E).card + (A ∩ B).card + (A ∩ E).card + (B ∩ E).card =
      A.card + B.card + E.card + (A ∩ B ∩ E).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) E
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ E) (B ∩ E)
  rw [Finset.union_inter_distrib_right] at h1
  have h4 : (A ∩ E) ∩ (B ∩ E) = A ∩ B ∩ E := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h4] at h3
  omega

theorem box_cap {r : ℕ} (A B : Fin r → ℕ) : box A ∩ box B = box (cap A B) := by
  exact box_inter A B

#print axioms KiwiLean.R229.card_antidiagonalTuple
#print axioms KiwiLean.R229.drop_const_five
#print axioms KiwiLean.R229.rank_one_eq_choose

end KiwiLean.R229
