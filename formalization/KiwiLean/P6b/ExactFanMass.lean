import KiwiLean.P6b.ExactFanOrbit
import KiwiLean.P6b.ExactFanWord
import KiwiLean.P6b.ExactFanUnique

/-! Probability that a prescribed physical fan occurs. Every
assignment counted here supplies exactly one legal word whenever
the support is a subset of the omissions. -/
namespace KiwiLean.P6b.Exact
open Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ} {a b : Fin k}

def supportAssignments (n : ℕ) (S : Support m) : Finset (Within m) :=
  univ.filter fun σ ↦ ∃ w : Interleaving m n, wordSupport w σ = S

theorem mem_supportAssignments {S : Support m} {σ : Within m} :
    σ ∈ supportAssignments n S ↔ ∃ w : Interleaving m n, wordSupport w σ = S := by
  simp only [supportAssignments,mem_filter,mem_univ,true_and]

def supportMass (n : ℕ) (S : Support m) : ℝ :=
  ((supportAssignments n S).card:ℝ) / (∏ i, (m i).factorial : ℕ)

theorem supportMass_nonneg (n : ℕ) (S : Support m) : 0 ≤ supportMass n S := by
  unfold supportMass
  positivity

theorem empty_supportMass (hn : Fintype.card (Blocks m) = n) :
    supportMass n (∅ : Support m) = 1 := by
  obtain ⟨w,hw⟩ := empty_word hn
  have he : supportAssignments n (∅ : Support m) = univ :=
    eq_univ_of_forall (fun σ ↦ mem_supportAssignments.mpr ⟨w,hw σ⟩)
  rw [supportMass,he,card_univ,within_card]
  apply div_self
  push_cast
  positivity

theorem fan_mass (hn : Fintype.card (Blocks m) = n) (hab : FanBoundary a b)
    (p : Fin (m a)) {T : Finset (Fin (m b))} (ht : T.Nonempty) :
    supportMass n (fan m a b p T) = 1/((m a:ℝ)*(m b).choose T.card) := by
  have ha : 0 < m a := Nat.zero_lt_of_lt p.isLt
  have hq : T.card ≤ m b := by simpa only [Fintype.card_fin] using T.card_le_univ
  obtain ⟨w,p₀,T₀,hc,hw⟩ := fan_word hn hab ha hq
  have ht₀ := card_pos.mp (hc.symm ▸ card_pos.mpr ht : 0 < T₀.card)
  have he : supportAssignments n (fan m a b p T) =
      univ.filter (fun σ : Within m ↦ (σ a p₀,T₀.image (σ b)) = (p,T)) := by
    ext σ
    rw [mem_supportAssignments,mem_filter,and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨v,hv⟩
      have hh := fan_unique w v 1 σ a b p₀ p T₀ T hab.ne ht₀ hc hw hv
      subst v
      rw [fan_image w p₀ T₀ hw] at hv
      exact (fan_eq_iff (ht₀.image (σ b))).mp hv
    · intro h
      exact ⟨w,(fan_image w p₀ T₀ hw σ).trans ((fan_eq_iff (ht₀.image (σ b))).mpr h)⟩
  have H := pickFan_card hab.ne p₀ p T₀ T hc
  rw [hc,← he] at H
  have hp : 0 < ((m a:ℝ)*(m b).choose T.card) :=
    mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (Nat.choose_pos hq))
  have hf : 0 < (((∏ i, (m i).factorial):ℕ):ℝ) := by push_cast; positivity
  rw [supportMass,div_eq_div_iff hf.ne' hp.ne',one_mul,mul_comm]
  exact_mod_cast H

#print axioms empty_supportMass
#print axioms fan_mass
end
end KiwiLean.P6b.Exact
