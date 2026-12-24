import KiwiLean.P6b.ShuffleFixedSlots
import KiwiLean.P6b.ShuffleComplement

/-! Uniform loss for prescribed fixed-size slots of either color. -/
namespace KiwiLean.P6b.TwoPart
open Filter Finset
open scoped Topology
noncomputable section

open Classical in
theorem forced_good_uniform {N J K D : ℕ → ℕ} {a d ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hN : Tendsto N atTop atTop)
    (hJ : Tendsto (fun n ↦ (J n:ℝ)/N n) atTop (𝓝 a))
    (hK : Tendsto (fun n ↦ (K n:ℝ)/N n) atTop (𝓝 (1/2)))
    (hD : Tendsto (fun n ↦ (D n:ℝ)/N n) atTop (𝓝 d))
    (hJf : ∀ᶠ n in atTop, 2 ≤ J n ∧ J n ≤ N n)
    (hKf : ∀ᶠ n in atTop, K n ≤ N n)
    (hd₁ : d < a/2) (hd₂ : d < (1-a)/2)
    (r : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ B ⊆ range (N i), B.card = r →
      let Ω := (range (N i)).powersetCard (J i)
      let bad := Ω.filter (fun S ↦ ((range (K i)) ∩ S).card ≤ D i ∨
        (S \ range (K i)).card ≤ D i ∨ (range (K i) \ S).card ≤ D i ∨
          (range (N i) \ (range (K i) ∪ S)).card ≤ D i)
      a^r-ε ≤ (((Ω.filter (fun S ↦ B ⊆ S ∧ S ∉ bad)).card:ℝ)/(N i).choose (J i)) ∧
        (1-a)^r-ε ≤ (((Ω.filter (fun S ↦ Disjoint B S ∧ S ∉ bad)).card:ℝ)/(N i).choose (J i)) := by
  classical
  have hcomp : Tendsto (fun i ↦ ((N i - J i:ℕ):ℝ)/N i) atTop (𝓝 (1-a)) := by
    refine ((tendsto_const_nhds (x := (1:ℝ))).sub hJ).congr' ?_
    filter_upwards [hJf,hN.eventually (eventually_gt_atTop 0)] with i hi hn
    have hne : (N i:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_sub hi.2,sub_div,div_self hne]
  have e₁ := (fixed_slots_limit ha hN hJ r).eventually_const_lt
    (show a^r-ε/2 < a^r by linarith)
  have e₂ := (fixed_slots_limit (sub_pos.mpr ha') hN hcomp r).eventually_const_lt
    (show (1-a)^r-ε/2 < (1-a)^r by linarith)
  have e₃ := (midpoint_bad_limit hN hJ hK hD hJf hKf hd₁ hd₂).eventually_lt_const
    (show 0 < ε/2 by linarith)
  let Jc i := N i-J i
  have hjr : ∀ᶠ i in atTop, r ≤ J i := by
    have ha₂ : 0 < a/2 := half_pos ha
    have hn' : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    filter_upwards [hJ.eventually_const_lt (half_lt_self ha),
      hn'.eventually_ge_atTop ((r:ℝ)/(a/2)),hN.eventually (eventually_gt_atTop 0)]
      with i hi hd hn
    have hj : (r:ℝ) ≤ J i :=
      by
        have h₁ := (div_le_iff₀ ha₂).mp hd
        have h₂ := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hi
        nlinarith
    exact_mod_cast hj
  have hcr : ∀ᶠ i in atTop, r ≤ Jc i := by
    have ha₂ : 0 < (1-a)/2 := half_pos (sub_pos.mpr ha')
    have hn' : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    filter_upwards [hcomp.eventually_const_lt (half_lt_self (sub_pos.mpr ha')),
      hn'.eventually_ge_atTop ((r:ℝ)/((1-a)/2)),hN.eventually (eventually_gt_atTop 0)]
      with i hi hd hn
    have hj : (r:ℝ) ≤ Jc i :=
      by
        have h₁ := (div_le_iff₀ ha₂).mp hd
        have h₂ := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hi
        dsimp [Jc] at *
        nlinarith
    exact_mod_cast hj
  filter_upwards [e₁,e₂,e₃,hJf,hjr,hcr] with i h₁ h₂ h₃ hj hr hc
  intro B hB hBr Ω bad
  have hp := shuffle_forced_good hB (by simpa [hBr] using hr) (by simpa using hj.2) bad
  have hq := shuffle_forced_avoiding hB (by simpa [hBr,Jc] using hc) (by simpa using hj.2) bad
  simp only [card_range,hBr] at hp hq
  have hbad : (bad.card:ℝ)/(N i).choose (J i) < ε/2 := h₃
  exact ⟨le_of_lt (by linarith [hp,h₁,hbad]), le_of_lt (by linarith [hq,h₂,hbad])⟩

#print axioms forced_good_uniform
end
end KiwiLean.P6b.TwoPart
