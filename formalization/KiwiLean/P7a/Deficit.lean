import KiwiLean.P7a.Retention
import KiwiLean.P7a.Params

/-! Uniform finite estimates for a fixed deficit. -/
namespace KiwiLean.P7a
open Finset

structure Scale (c q : ℝ) (k : ℕ) (K ε D C n b : ℝ) : Prop where
  pos : 0 < c
  opt : Optimal c q
  hk : 3 ≤ k
  kq : (k : ℝ)*q ≤ 1
  next : 1 < ((k : ℝ)+1)*q
  Kbig : 100*c + 1 ≤ K
  eps : 0 < ε
  Dpos : 1 ≤ D
  cut : K ≤ D*ε
  tiny : (((k:ℝ)+1)*(4+K)+K)*ε < q/2
  sep : ∀ r : ℕ, (r:ℝ) ≤ K → (r:ℝ)*q < k+1 →
    (((k:ℝ)+1)*(4+K)+K)*ε < ((k:ℝ)+1-r*q)/2
  big : K^2 + K + 2*K*D + k*D + D + 1 ≤ C
  npos : 0 < n
  large : K^2 ≤ n
  small : K*D ≤ ε*n
  sq : K*n ≤ (ε*n)^2
  lo : 2*(ε*n) ≤ b
  hi : b ≤ q*n/2-C

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y S R : Finset V} {c q K ε D C b n : ℝ} {k : ℕ}

namespace Scale
variable (s : Scale c q k K ε D C n b)
include s

lemma one : 1 ≤ K := by linarith only [s.pos, s.Kbig]
lemma Dgood : 0 < D := by linarith only [s.Dpos]
lemma KD : K ≤ K*D := le_mul_of_one_le_right (by linarith only [s.one]) s.Dpos
lemma Cbig : K + 2*K*D + k*D ≤ C := by linarith only [s.big, sq_nonneg K, s.Dpos]
lemma Cpos : 1 ≤ C := by
  linarith only [s.Cbig, s.KD, s.one, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) s.Dgood.le]
lemma bpos : 0 ≤ b := by linarith only [s.lo, mul_pos s.eps s.npos]
lemma upper : b ≤ q*n/2 := by linarith only [s.hi, s.Cpos]

lemma gap {x y t : ℝ} (total : x+y+t=n) (ht : t ≤ K)
    (g : C ≤ n/2-k*b-(x-y)/2) : D ≤ y-k*(b+D)-t*D := by
  linarith only [total, ht, g, s.big, sq_nonneg K, s.KD, s.one,
    mul_le_mul_of_nonneg_right ht s.Dgood.le]

lemma first_gap : C ≤ n/2-k*b := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := s.hk; omega)
  linarith only [mul_le_mul_of_nonneg_right s.kq s.npos.le,
    mul_le_mul_of_nonneg_left s.hi (Nat.cast_nonneg k),
    le_mul_of_one_le_left (show 0 ≤ C by linarith only [s.Cpos]) hk]

end Scale

variable (s : Scale c q k K ε D C (size V) b) (H : Core G X Y S c)
  (hm : size V^2/4 - c*size V ≤ edges G)
include s H

lemma Scale.count : (S.card:ℝ) ≤ K := by linarith only [s.Kbig, H.small]

include hm

lemma Scale.coarse :
    misses G X Y ≤ D*(ε*size V) ∧ size V/2 - 2*(ε*size V) ≤ X.card := by
  have hs := s.count H
  have hs2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have hsum := sum_nonneg H.cost_nonneg
  have hK : c + 1 ≤ K := by linarith only [s.Kbig,s.pos]
  have ha : misses G X Y + (((X.card:ℝ)-Y.card)/2)^2 ≤ K*size V := by
    linarith only [H.budget hm, hs2, s.large, hsum, s.npos,
      mul_le_mul_of_nonneg_right hK s.npos.le]
  constructor
  · linarith only [ha, sq_nonneg (((X.card:ℝ)-Y.card)/2),
      mul_le_mul_of_nonneg_right s.cut s.npos.le]
  · have hh : ((Y.card:ℝ)-X.card)/2 ≤ ε*size V := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h (mul_pos s.eps s.npos).le (by decide : 2 ≠ 0)
      linarith only [hh, ha, s.sq, misses_nonneg G X Y]
    linarith only [hh, H.total, hs, s.KD, s.small, mul_pos s.eps s.npos]

lemma Scale.refine_budget (book : BookBound G b) (r : Retained G X Y S R b ε D) :
    (R.card:ℝ)*(1/2-q) < c ∧
    (R.card ≠ 0 → misses G X Y + (((X.card:ℝ)-Y.card)/2)^2 ≤ (c-R.card*(1/2-q))*size V) := by
  have h0 := misses_nonneg G X Y
  have h1 := sq_nonneg (((X.card:ℝ)-Y.card)/2)
  by_cases hr : R.card = 0
  · simp [hr, s.pos]
  have hrc : (1:ℝ) ≤ R.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hs := s.count H
  have hs2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have hh : K^2 + 1 ≤ 2*C - 2*D - S.card := by
    linarith only [hs, s.big, s.KD, s.one, sq_nonneg K,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) s.Dgood.le]
  have ht := r.cost H book hm (s.coarse H hm).1 s.Dgood s.lo
  have hu := mul_le_mul_of_nonneg_left s.hi (Nat.cast_nonneg R.card)
  have hv := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R.card)
  have hw := le_mul_of_one_le_left (show 0 ≤ K^2+1 by positivity) hrc
  have hlt : misses G X Y + (((X.card:ℝ)-Y.card)/2)^2 < (c-R.card*(1/2-q))*size V := by
    linarith only [hs2, ht, hu, hv, hw, sq_nonneg K]
  refine ⟨?_,fun _ => hlt.le⟩
  exact sub_pos.mp (pos_of_mul_pos_left ((add_nonneg h0 h1).trans_lt hlt) s.npos.le)

end KiwiLean.P7a
