import KiwiLean.R412.CrowdBound
import KiwiLean.R412.UniformCount

/-!
# R412: the three probabilities for one finite partition trial
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts
open PrivateGrid

variable {X : Type*} {M r : ℕ}

theorem prob_invalid_word (M : ℕ) :
    prob (fun u : Word M => u.val < 16) ≤ 1 / 2^M := by
  let S := univ.filter (fun u : Word M => u.val < 16)
  have hc : S.card ≤ 16 := by
    have hh : Set.InjOn residue (S : Set (Word M)) := by
      intro i hi j hj he
      have hh : i.val%16 = j.val%16 := congrArg Fin.val he
      rw [Nat.mod_eq_of_lt (mem_filter.mp hi).2,Nat.mod_eq_of_lt (mem_filter.mp hj).2] at hh
      exact Fin.ext hh
    simpa using card_le_card_of_injOn (t := univ) residue (fun _ _ => mem_univ _) hh
  have hh : mass (fun u : Word M => u.val < 16) ≤ 16 := by
    unfold mass
    have := (show (S.card:ℝ) ≤ 16 by exact_mod_cast hc)
    convert this using 3
    congr 1
  have hc' : (Fintype.card (Word M):ℝ) = 2^M*32 := by
    simp [Word,pow_add]
  rw [prob,hc']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^M by positivity),
    show (0:ℝ) ≤ 2^M by positivity]

variable [Fintype X]

theorem prob_invalid (M : ℕ) :
    prob (fun u : Trial X M => ¬valid u) ≤ Fintype.card X / (2:ℝ)^M := by
  have h : (fun u : Trial X M => ¬valid u) = (fun u => ∃ x, (u x).val < 16) := by
    funext u
    simp [valid]
  rw [h]
  refine (prob_exists (fun x (u : Trial X M) => (u x).val < 16)).trans ?_
  calc
    _ ≤ ∑ _x : X, 1 / (2:ℝ)^M := by
      refine sum_le_sum ?_
      intro x _
      rw [prob_at (fun u : Word M => u.val < 16) x]
      exact prob_invalid_word M
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

variable (D : PseudoMetricSpace X) {p : ℝ}

theorem valid_to_padded (hp : 0 < p) (x : X) (M : ℕ) :
    mass (valid (X := X) (M := M)) ≤ 16 * mass (fun u : Trial X M => padded D p u x) := by
  let enc (u : Trial X M) := (boostWinner D p x u,residue (u (winner D p u x)))
  let S := univ.filter (valid (X := X) (M := M))
  let P := univ.filter (fun u : Trial X M => padded D p u x)
  have inj : Set.InjOn enc S := by
    intro u hu v hv hh
    have hu' := (boost_padding D hp (mem_filter.mp hu).2 x).2
    have hv' := (boost_padding D hp (mem_filter.mp hv).2 x).2
    have he : boostWinner D p x u = boostWinner D p x v := congrArg Prod.fst hh
    have hw : winner D p u x = winner D p v x := by rw [← hu',he,hv']
    have hr : residue (u (winner D p u x)) = residue (v (winner D p v x)) := congrArg Prod.snd hh
    unfold boostWinner at he
    rw [hw] at he hr
    exact recover he (by simpa using hr)
  have hs : Set.MapsTo enc S (↑(P ×ˢ (univ : Finset (Fin 16))) : Set _) := by
    intro u hu
    change enc u ∈ P ×ˢ (univ : Finset (Fin 16))
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(boost_padding D hp
      (mem_filter.mp hu).2 x).1⟩,mem_univ _⟩
  have hle := card_le_card_of_injOn enc hs inj
  rw [card_product,card_univ,Fintype.card_fin,mul_comm] at hle
  change (S.card:ℝ) ≤ 16*(P.card:ℝ)
  exact_mod_cast hle

theorem prob_missed (hp : 0 < p) (x : X) (hn : 2*Fintype.card X ≤ 2^M) :
    prob (fun u : Trial X M => ¬padded D p u x) ≤ 31/32 := by
  have hu := prob_invalid (X := X) M
  rw [prob_not] at hu
  have hn' : Fintype.card X / (2:ℝ)^M ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn
  have hprob : prob (valid (X := X) (M := M)) ≤
      16 * prob (fun u : Trial X M => padded D p u x) := by
    rw [prob,prob,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (valid_to_padded D hp x M) (by positivity)
  rw [prob_not]
  linarith

theorem prob_crowd (hp : 0 < p) (x : X) (hr : 64*r ≤ M) :
    prob (fun u => u ∈ crowd D p x M) ≤ 1 / (2:ℝ)^r := by
  have hn : (0:ℝ) < Fintype.card (Trial X M) := by exact_mod_cast Fintype.card_pos
  rw [prob,mass,div_le_div_iff₀ hn (by positivity),one_mul]
  convert (show ((crowd D p x M).card:ℝ) * 2^r ≤ Fintype.card (Trial X M) by
    exact_mod_cast crowd_bound D hp x hr) using 4
  ext
  simp

end KiwiLean.R412.Shifts
