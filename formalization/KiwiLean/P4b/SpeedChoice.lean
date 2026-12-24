import KiwiLean.P4b.TransferPrinciple

/-! For every fixed speed budget d there is a cutoff L after which a
perturbation of size O(dη/(1+L)) pays for all potential deficits.
The same cutoff handles every pair inside the compact parameter band. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

variable {θ : ℝ → ℝ} {a b d l κ c C M t L η δ : ℝ}

theorem calibrated (hθ : Principle θ) (hl : 0 < l)
    (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ a ∈ band l, ∀ b ∈ band l, 0 ≤ θ b → |a-b| ≤ η →
        (∀ t ∈ Icc (0:ℝ) L, R a t ≤ R b ((1+dilation d η L)*t)) →
      (1+dilation d η L/2)*θ b ≤ θ a := by
  obtain ⟨κ,c,hκ,hκ',hc,hrep⟩ := slow_defect hl
  obtain ⟨C,hC,htr⟩ := hθ l κ hl hκ
  obtain ⟨M,hM,hs⟩ := uniform_shapes hl
  have hc' := charge_pos hC
  obtain ⟨L,hL,hcut⟩ := repair_tail hl hκ' (show 0 < 3*M by positivity)
    (show 0 < charge C * d * c by positivity)
  refine ⟨L,hL,?_⟩
  intro η he he' a ha b hb hp hx hgood
  have hδ := dilation_pos hd he hL
  have hδ' := dilation_le hd' he hL
  refine repaired_gain hC htr hrep ha hb hp hδ (hδ'.trans he') ?_
  intro r hr
  rcases le_total r L with h | h
  · exact (sub_nonpos.mpr (hgood r ⟨hr,h⟩)).trans
      (mul_nonneg (by positivity) (weight_nonneg _ _))
  refine (global_loss hl hM hs ha hb hδ hδ' he' hx hr).trans ?_
  unfold dilation
  have h₀ : 0 < 1+L := by linarith
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h₀]
  linarith only [mul_le_mul_of_nonneg_left (hcut r h) he.le]

theorem budget_exists (hm : 0 < M) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 2*M*d ≤ c := by
  let d := min 1 (c/(2*M))
  have hl : d ≤ c/(2*M) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hl
  exact ⟨d,by unfold d; positivity,min_le_left _ _,by linarith⟩

theorem compact_dilate (hl : 0 < l) (hM : 0 < M) (hs : Shapes l M)
    (hb : b ∈ band l) (hκ : 0 < κ) (hk : κ ≤ b) (hk' : κ ≤ 1-b)
    (hL : 1 ≤ L) (hd : 0 < d) (hd' : d ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (ht : t ∈ Icc (0:ℝ) L) :
    R b t - R b ((1+dilation d η L)*t) ≤ 2*M*d*η*lagWeight κ t := by
  have hδ := dilation_pos hd he hL
  have hδ' := (dilation_le hd' he hL).trans he'
  have hu := lag_loss hl hM hs hb hκ hk hk' (show 1 ≤ 1+dilation d η L by linarith)
    (by linarith) ht.1
  rw [add_sub_cancel_left, abs_sub_comm] at hu
  refine ((le_abs_self _).trans hu).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
  have heq : dilation d η L * (1+L) = d*η := div_mul_cancel₀ _ (by linarith)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show 1+t ≤ 1+L by linarith [ht.2]) hδ.le) (by positivity)).trans_eq ?_
  rw [heq]
  ring

#print axioms calibrated
#print axioms compact_dilate
end
end KiwiLean.P4b
