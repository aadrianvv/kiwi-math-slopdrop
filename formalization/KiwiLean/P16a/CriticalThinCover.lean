module

public import KiwiLean.P16a.CriticalThinProfile
public import KiwiLean.P16a.ReservoirCover

/-! Cover later primes by a common family of reservoirs. -/

@[expose] public section
namespace KiwiLean.P16a.CriticalThin
open Finset Real
noncomputable section

def gain (U J b : ℝ) := ⌈100*(U+J+exp b*J)⌉₊
def colors (F J : ℝ) := ⌈exp (F+2*J)⌉₊

variable {ι : Type} {n : ℕ} {L J U b ℓ F : ℝ} {E : Finset ι} {T : ι → Finset ℕ}

namespace Scale
variable (h : Scale L J U b ℓ)
include h

lemma ep : exp J = L := h.log ▸ exp_log h.pos

lemma gain_le : (gain U J b:ℝ) ≤ exp (b+2*J) := by
  have hj : 0 ≤ J := by linarith only [h.j]
  have hu := h.u
  have hb : 1 ≤ exp b := one_le_exp_iff.mpr h.bl.le
  have he : U+J ≤ L := by linarith only [h.u_small,h.pos,h.j]
  have h₁ : U+J ≤ exp b*L := he.trans (le_mul_of_one_le_left h.pos.le hb)
  have h₂ : exp b*J ≤ exp b*L := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h₃ : 201*L ≤ L^2 := by nlinarith only [h.large]
  have h₄ : 1 ≤ exp b*L := one_le_mul_of_one_le_of_one_le hb (by linarith only [h.large])
  rw [exp_add,two_mul,exp_add,h.ep,← sq,gain]
  have hu' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*(U+J+exp b*J))
  linarith only [h₁,h₂,h₄,hu',mul_le_mul_of_nonneg_left h₃ (exp_pos b).le]

lemma colors_le (hf : 0 ≤ F) : (colors F J:ℝ) ≤ exp (F+3*J) := by
  have he : 1 ≤ exp (F+2*J) := one_le_exp_iff.mpr (by linarith only [hf,h.j])
  rw [show F+3*J = F+2*J+J by ring,exp_add,h.ep,colors]
  linarith only [he,Nat.ceil_lt_add_one (exp_pos (F+2*J)).le,
    mul_le_mul_of_nonneg_left h.large (exp_pos (F+2*J)).le]

lemma cover_size (hn : 1 ≤ n) (hl : Real.log n = L) (he : E.card ≤ n) (F : ℝ) :
    2*(Real.log ((E.card:ℝ)+1)+1) ≤ (colors F J:ℝ)*exp (-F) := by
  have hp : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h₁ : (E.card:ℝ)+1 ≤ 2*n := by linarith only [hp,(Nat.cast_le (α := ℝ)).mpr he]
  have h₂ := log_le_log (by positivity) h₁
  rw [log_mul (by norm_num) (by positivity),hl] at h₂
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp (F+2*J))) (exp_pos (-F)).le)
  rw [← exp_add,show F+2*J + -F = J+J by ring,exp_add,h.ep]
  nlinarith only [h.large,h₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma cover (hn : 1 ≤ n) (hl : Real.log n = L) (he : E.card ≤ n)
    (hrec : ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 10*J)
    (ht : ∀ i ∈ E, T i ⊆ Nat.primesLE n)
    (hs : ∀ i ∈ E, ((T i).card:ℝ) ≤ 8*(U+J))
    (hf : ∀ i ∈ E, ∑ z ∈ T i, CriticalThin.cost b z ≤ F) :
    ∃ (c : ι → Fin (colors F J)) (S : Fin (colors F J) → Finset ℕ),
      (∀ j, (S j).card ≤ 4*gain U J b) ∧ ∀ i ∈ E, T i ⊆ S (c i) := by
  let p (z : ℕ) := exp (-CriticalThin.cost b z)
  have hj : 0 ≤ J := by linarith only [h.j]
  have hu := h.u
  have hm : 100*(U+J+exp b*J) ≤ (gain U J b:ℝ) := Nat.le_ceil _
  have hx : 0 ≤ exp b*J := by positivity
  refine reservoir_cover (p := p) ?_ ?_ ht ?_ (exp_pos (-F)) ?_ (h.cover_size hn hl he F)
  · intro z _
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  · have hh : ∑ z ∈ Nat.primesLE n, p z ≤ exp b * ∑ z ∈ Nat.primesLE n, (z:ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      have hz' : 0 < (z:ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hz).2.pos
      rw [← div_eq_mul_inv, ← exp_log hz', ← exp_sub]
      change exp (-CriticalThin.cost b z) ≤ exp _
      exact exp_le_exp.mpr (by unfold CriticalThin.cost; linarith only [le_max_left (Real.log z-b) 0])
    linarith only [hh,mul_le_mul_of_nonneg_left hrec (exp_pos b).le,hm,hx,hu,hj]
  · intro i hi
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [hs i hi,hx,hu,hj,hm]
  · intro i hi
    unfold p
    rw [← Real.exp_sum,sum_neg_distrib]
    exact exp_le_exp.mpr (neg_le_neg (hf i hi))

end Scale
end
end KiwiLean.P16a.CriticalThin
