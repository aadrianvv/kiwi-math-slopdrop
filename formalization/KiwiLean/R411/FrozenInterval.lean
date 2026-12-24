import KiwiLean.R411.JetSpliceBounds

/-! # Exact endpoint gain from a polynomial initial segment

Freeze the highest available derivative on [0,b], or extend a frozen
derivative with maximal slope in either orientation. A common amplitude
normalization makes both changes admissible.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

def Frozen (n : ℕ) (L b : ℝ) (F : ℝ → ℝ) :=
  IntervalAdmissible n 0 L F ∧
  ∀ t ∈ Icc 0 b, iteratedDeriv (n-1) F t = iteratedDeriv (n-1) F b

def adjust (n : ℕ) (b a : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  splice (n-1) b a F x / (1 + loss n (sigma n) b)

variable {n k : ℕ} {a b d L : ℝ} {F : ℝ → ℝ}

theorem loss_nonneg (n : ℕ) (hb : 0 ≤ b) : 0 ≤ loss n (sigma n) b := by
  unfold loss sigma
  positivity

theorem adjust_jet (n k : ℕ) (b a : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (adjust n b a F) x =
      iteratedDeriv k (splice (n-1) b a F) x / (1 + loss n (sigma n) b) := by
  unfold adjust
  rw [iteratedDeriv_div_const]

theorem adjust_admissible (hf : IntervalAdmissible n 0 L F) (hb : b ∈ Icc 0 L)
    (ha : |a| ≤ sigma n)
    (hl : ∀ x ∈ Icc 0 b, |splice (n-1) b a F x - F x| ≤ loss n (sigma n) b) :
    IntervalAdmissible n 0 L (adjust n b a F) := by
  have he := loss_nonneg n hb.1
  have hp : 0 < 1 + loss n (sigma n) b := by linarith
  refine ⟨(smooth_splice hf.1 b a).div_const _,?_,?_⟩
  · intro x hx
    rw [adjust,abs_div,abs_of_pos hp,div_le_one hp]
    rcases le_total x b with h|h
    · have hh := abs_add_le (splice (n-1) b a F x - F x) (F x)
      rw [sub_add_cancel] at hh
      linarith [hl x ⟨hx.1,h⟩,hf.2.1 x hx]
    · rw [splice_right hf.1 h]
      linarith [hf.2.1 x hx]
  intro x hx y hy
  rw [adjust_jet,adjust_jet,←sub_div,abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans (splice_lip hf.1 hb ha hf.2.2 x hx y hy)

theorem freeze (hk : k < n) (hf : IntervalAdmissible n 0 L F) (hb : b ∈ Icc 0 L)
    (hd : d ∈ Icc 0 b) :
    ∃ G : ℝ → ℝ, Frozen n L b G ∧
      |iteratedDeriv k F d| ≤ (1 + loss n (sigma n) b) * |iteratedDeriv k G d| +
        loss (n-k) (sigma n) (b-d) := by
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hh (t : ℝ) (ht : t ∈ Icc 0 b) :
      |iteratedDeriv (n-1) F b - iteratedDeriv (n-1) F t| ≤ sigma n * (b-t) := by
    have hu := hf.2.2 b hb t ⟨ht.1,ht.2.trans hb.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hu
  refine ⟨adjust n b 0 F,⟨adjust_admissible hf hb (by rw [abs_zero]; exact hs.le) ?_,?_⟩,?_⟩
  · intro x hx
    have he := splice_bound hf.1 hx hh
    rw [Nat.sub_add_cancel hn] at he
    exact he.trans (loss_mono n hs.le hx)
  · intro t ht
    rw [adjust_jet,adjust_jet,splice_top hf.1,splice_top hf.1,max_eq_left ht.2,max_self,
      zero_mul,zero_mul]
  have h' (t : ℝ) (ht : t ∈ Icc 0 b) :
      |iteratedDeriv (n-k-1) (iteratedDeriv k F) b -
        iteratedDeriv (n-k-1) (iteratedDeriv k F) t| ≤ sigma n * (b-t) := by
    rw [iterated_compose,show n-k-1+k = n-1 by omega]
    exact hh t ht
  have hu := splice_bound (iterated_smooth hk hf.1) hd h'
  rw [show n-k-1+1 = n-k by omega] at hu
  have he : 0 < 1+loss n (sigma n) b := by linarith [loss_nonneg n hb.1]
  rw [adjust_jet,abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne',splice_jet hf.1 (by omega),
    show n-1-k = n-k-1 by omega]
  have ht := abs_sub (splice (n-k-1) b 0 (iteratedDeriv k F) d)
    (splice (n-k-1) b 0 (iteratedDeriv k F) d - iteratedDeriv k F d)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add_right hu _)

theorem thaw (hk : k < n) (hf : Frozen n L b F) (hb : b ∈ Icc 0 L) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧
      (1 + loss n (sigma n) b) * |iteratedDeriv k G 0| =
        |iteratedDeriv k F 0| + loss (n-k) (sigma n) b := by
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  let m := n-k-1
  let v := iteratedDeriv k F 0
  let u : ℝ := if 0 ≤ v then 1 else -1
  let a := (-1:ℝ)^m * u * sigma n
  have ha : |a| = sigma n := by
    have hu : |u| = 1 := by unfold u; split <;> norm_num
    rw [show a = (-1:ℝ)^m * u * sigma n from rfl,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,hu,abs_of_pos hs,one_mul,one_mul]
  refine ⟨adjust n b a F,adjust_admissible hf.1 hb ha.le ?_,?_⟩
  · intro x hx
    rw [abs_splice_exact hf.1.1 hx hf.2,Nat.sub_add_cancel hn,ha]
    exact loss_mono n hs.le hx
  have h' (t : ℝ) (ht : t ∈ Icc 0 b) :
      iteratedDeriv m (iteratedDeriv k F) t = iteratedDeriv m (iteratedDeriv k F) b := by
    rw [iterated_compose,show m+k = n-1 by unfold m; omega]
    exact hf.2 t ht
  have hh := splice_exact (iterated_smooth hk hf.1.1) (left_mem_Icc.mpr hb.1) h' a
  rw [sub_zero,show n-k-1+1 = n-k by omega,sub_eq_iff_eq_add] at hh
  have he : 0 < 1+loss n (sigma n) b := by linarith [loss_nonneg n hb.1]
  rw [adjust_jet,abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne',splice_jet hf.1.1 (by omega),
    show n-1-k = n-k-1 by omega,hh]
  have hv : (-1:ℝ)^(n-k-1) * loss (n-k) a b = u * loss (n-k) (sigma n) b := by
    change (-1:ℝ)^m * loss (n-k) a b = _
    unfold a loss
    rcases neg_one_pow_eq_or ℝ m with h|h <;> rw [h] <;> ring
  rw [hv]
  change |u * loss (n-k) (sigma n) b + v| = |v| + _
  have ht : 0 ≤ loss (n-k) (sigma n) b := by unfold loss; have := hb.1; positivity
  unfold u
  split
  · rw [one_mul,abs_of_nonneg (by linarith : 0 ≤ v),abs_of_nonneg (by linarith),add_comm]
  · rw [neg_one_mul,abs_of_nonpos (by linarith : v ≤ 0),abs_of_nonpos (by linarith)]
    ring

#print axioms freeze
#print axioms thaw
end KiwiLean.R411.Collar
