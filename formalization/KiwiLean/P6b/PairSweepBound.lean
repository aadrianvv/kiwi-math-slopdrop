import KiwiLean.P6b.PairSweepMajorant
import KiwiLean.P6b.PairCharge

/-! The limiting pair-polytope deletion inequality. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

private theorem shifted_power (n L : ℕ) :
    Tendsto (fun K : ℕ ↦ ((K:ℝ)+L)^n / (K:ℝ)^n) atTop (𝓝 1) := by
  have H := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (L:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).pow n
  rw [add_zero,one_pow] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (K:ℝ) ≠ 0 := by positivity
  change (1+(L:ℝ)/K)^n = _
  rw [← div_pow]; congr 1; field_simp

private theorem shifted_power_lower (n : ℕ) (hn : 0 < n) :
    Tendsto (fun K : ℕ ↦ ((K:ℝ)+1)^(n-1) / (K:ℝ)^n) atTop (𝓝 0) := by
  have H := (shifted_power (n-1) 1).mul
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_zero] at H
  convert H using 1
  funext K
  conv_lhs => arg 2; rw [← show (n-1)+1=n by omega, pow_succ]
  ring

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem remaining_card (i : V) :
    Fintype.card (Remaining i) = Fintype.card V - 1 := by
  unfold Remaining
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

theorem pairVolume_deletion (G : SimpleGraph V) (hV : Nonempty V)
    (hG : ∀ i, ∃ j, G.Adj i j) :
    pairVolume G ≤ (∑ i, pairVolume (dropVertex G i)) / (2*(Fintype.card V:ℝ)) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos (h := hV)
  have hnR : 0 < 2*(n:ℝ) := by positivity
  have hε : ∀ ε > (0:ℝ), pairVolume G ≤
      (∑ i, (pairVolume (dropVertex G i)+ε)) / (2*(n:ℝ)) := by
    intro ε hε
    have him (i : V) : Nonempty (Remaining i) := by
      obtain ⟨j,hj⟩ := hG i
      exact ⟨⟨j,hj.ne.symm⟩⟩
    choose L hL using fun i : V ↦ pairGrid_shifted_majorant (dropVertex G i) (him i) hε
    let B := ∑ i, (pairVolume (dropVertex G i)+ε) / (2*(n:ℝ))
    have hlim := ((shifted_power_lower n hn).const_mul (2*(n:ℝ)^2)).add
      ((shifted_power n ((univ.sup L)+2)).const_mul B)
    rw [mul_zero,mul_one,zero_add] at hlim
    have hB : B = (∑ i, (pairVolume (dropVertex G i)+ε)) / (2*(n:ℝ)) := by rw [sum_div]
    rw [← hB]
    refine le_of_tendsto_of_tendsto' (pairVolume_tendsto G) hlim (fun K ↦ ?_)
    have hsplit : (2*(n:ℝ)^2*((K:ℝ)+1)^(n-1) +
        B*((K:ℝ)+((univ.sup L)+2:ℕ))^n)/(K:ℝ)^n =
          2*(n:ℝ)^2*(((K:ℝ)+1)^(n-1)/(K:ℝ)^n) +
          B*(((K:ℝ)+((univ.sup L)+2:ℕ))^n/(K:ℝ)^n) := by ring
    rw [← hsplit]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H := pairGrid_recursion G K hV hG
    have hR : ((pairGrid G K).card : ℝ) ≤
          2*(n:ℝ)^2*((K:ℝ)+1)^(n-1) +
        ∑ i : V, ∑ r ∈ range (K/2+1), ((pairGrid (dropVertex G i) (K-2*r)).card:ℝ) := by
      exact_mod_cast H
    refine hR.trans (add_le_add le_rfl ?_)
    rw [show ((K:ℝ)+((univ.sup L)+2:ℕ)) = (K:ℝ)+(univ.sup L:ℕ)+2 by push_cast; ring]
    unfold B
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have hi0 := add_nonneg (pairVolume_nonneg (dropVertex G i)) hε.le
    have hLs : L i ≤ univ.sup L := le_sup (f := L) (mem_univ i)
    calc
      _ ≤ ∑ r ∈ range (K/2+1),
          (pairVolume (dropVertex G i)+ε) * ((K:ℝ)-2*r+(univ.sup L:ℕ))^(n-1) := by
        apply sum_le_sum
        intro r hr
        have hK : 2*r ≤ K := by have := mem_range.mp hr; omega
        have hU := hL i (K-2*r)
        change ((pairGrid (dropVertex G i) (K-2*r)).card:ℝ) ≤
          (pairVolume (dropVertex G i)+ε) * (((K-2*r:ℕ):ℝ)+L i)^(Fintype.card (Remaining i)) at hU
        rw [remaining_card i, Nat.cast_sub hK, Nat.cast_mul, Nat.cast_ofNat] at hU
        refine hU.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hi0)
        · have hK' : (2:ℝ)*r ≤ K := by exact_mod_cast hK
          linarith [Nat.cast_nonneg (α := ℝ) (L i)]
        · have hLs' : (L i : ℝ) ≤ (univ.sup L : ℕ) := by exact_mod_cast hLs
          linarith
      _ = _ := by rw [← mul_sum]
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hi0
        apply (le_div_iff₀ hnR).mpr
        rw [mul_comm]
        exact two_step_pow_sum n K (univ.sup L)
  have hb : ∀ ε > (0:ℝ), pairVolume G ≤
      (∑ i, pairVolume (dropVertex G i)) / (2*(n:ℝ)) + ε/2 := by
    intro ε h
    convert hε ε h using 1
    rw [sum_add_distrib, sum_const, card_univ,nsmul_eq_mul, add_div]
    field_simp
    change (∑ i, pairVolume (dropVertex G i)) + (n:ℝ)*ε = _
    simp [n,mul_comm]
  by_contra! h
  have hh := hb (pairVolume G-(∑ i, pairVolume (dropVertex G i))/(2*(n:ℝ))) (by linarith)
  linarith

#print axioms pairVolume_deletion
end
end KiwiLean.P6b
