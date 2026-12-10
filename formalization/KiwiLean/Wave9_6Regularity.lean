module

public import KiwiLean.Wave9_6Energy

/-! Simultaneous regularity for the three colour graphs, by incrementing the
sum of their energies on a single equipartition. -/
public section
namespace KiwiLean.Wave9_6
open Finset Fintype Finpartition SzemerediRegularity Function
variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def totalEnergy (P : Finpartition (univ : Finset α))
    (G : Fin 3 → SimpleGraph α) [∀ c, DecidableRel (G c).Adj] : ℝ :=
  ∑ c : Fin 3, (P.energy (G c) : ℝ)

private theorem total_increase [Nonempty α] {P : Finpartition (univ : Finset α)}
    (hP : P.IsEquipartition) (G : Fin 3 → SimpleGraph α) [∀ c, DecidableRel (G c).Adj]
    {ε : ℝ} (c : Fin 3) (hc : ¬P.IsUniform (G c) ε) (h₇ : 7 ≤ #P.parts)
    (h₁ : 100 ≤ 4^#P.parts*ε^5) (h₂ : #P.parts*16^#P.parts ≤ card α)
    (he : 0 ≤ ε) (hle : ε ≤ 1) :
    totalEnergy P G + ε^5/10 ≤ totalEnergy (increment hP (G c) ε) G := by
  have gain := energy_increment hP h₇ h₁ h₂ hc he hle
  have base (i : Fin 3) := energy_cross (H := G i) hP h₁ h₂ hc he
  have per (i : Fin 3) :
      (P.energy (G i) : ℝ) - ε^5/25 + (if i=c then ε^5/4 else 0) ≤
      (increment hP (G c) ε).energy (G i) := by
    by_cases hi : i=c
    · subst i
      simp only [ite_true]
      linarith [pow_nonneg he 5]
    · simpa [hi] using base i
  have all := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => per i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,Fintype.sum_ite_eq'] at all
  unfold totalEnergy
  linarith [pow_nonneg he 5]

/-- For any accuracy and minimum cluster count there is a common, bounded
equipartition on which all three graphs are ε-uniform. The threshold on the
ground-set size and the bound on the number of parts are independent of it. -/
theorem simultaneous_regularity {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1) (l : ℕ) :
    ∃ R N₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : Fin 3 → SimpleGraph V) [∀ c, DecidableRel (G c).Adj],
      N₀ ≤ Fintype.card V → ∃ P : Finpartition (univ : Finset V), P.IsEquipartition ∧
        l ≤ #P.parts ∧ #P.parts ≤ R ∧ ∀ c, P.IsUniform (G c) ε := by
  let t := initialBound ε l
  let K := ⌊30 / ε^5⌋₊ + 1
  let R := stepBound^[K] t
  refine ⟨R,R*16^R,?_⟩
  intro V _ _ G _ hN
  have htR : t ≤ R := (monotone_iterate_of_id_le le_stepBound (Nat.zero_le K) t)
  have hRN : R ≤ card V := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hN
  have ht := initialBound_pos ε l
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht (htR.trans hRN))
  obtain ⟨D,hd,hD⟩ := exists_equipartition_card_eq (univ : Finset V) ht.ne'
    (by simpa using htR.trans hRN)
  have iter (i : ℕ) (hi : i ≤ K) :
      ∃ P : Finpartition (univ : Finset V), P.IsEquipartition ∧ t ≤ #P.parts ∧
      #P.parts ≤ stepBound^[i] t ∧ ((∀ c, P.IsUniform (G c) ε) ∨ ε^5/10*i ≤ totalEnergy P G) := by
    induction i with
    | zero =>
      refine ⟨D,hd,hD.ge,hD.le,Or.inr ?_⟩
      simp only [Nat.cast_zero,mul_zero,totalEnergy]
      exact sum_nonneg fun c _ => by exact_mod_cast D.energy_nonneg (G c)
    | succ i ih =>
      obtain ⟨P,hp,hl,hu,hs⟩ := ih (by omega)
      by_cases good : ∀ c, P.IsUniform (G c) ε
      · refine ⟨P,hp,hl,?_,Or.inl good⟩
        rw [iterate_succ_apply']; exact hu.trans (le_stepBound _)
      obtain ⟨c,hc⟩ := Classical.not_forall.mp good
      have hPR := hu.trans (monotone_iterate_of_id_le le_stepBound (show i ≤ K by omega) t)
      have h₂ : #P.parts*16^#P.parts ≤ card V :=
        (Nat.mul_le_mul hPR (Nat.pow_le_pow_right (by decide) hPR)).trans hN
      have h₁ : 100 ≤ 4^#P.parts*ε^5 :=
        (hundred_lt_pow_initialBound_mul he l).le.trans
          (mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hl) (pow_nonneg he.le 5))
      refine ⟨increment hp (G c) ε,increment_isEquipartition ..,?_,?_,Or.inr ?_⟩
      · rw [card_increment h₂ hc]; exact hl.trans (le_stepBound _)
      · rw [card_increment h₂ hc,iterate_succ_apply']; exact stepBound_mono hu
      · have hgain := total_increase hp G c hc ((seven_le_initialBound ε l).trans hl) h₁ h₂ he.le hle
        have hprior := hs.resolve_left good
        rw [Nat.cast_succ,mul_add,mul_one]
        linarith
  obtain ⟨P,hp,hl,hu,hs⟩ := iter K le_rfl
  refine ⟨P,hp,(le_initialBound ε l).trans hl,hu,hs.resolve_right ?_⟩
  intro h
  have bound : totalEnergy P G ≤ 3 := by
    calc
      _ ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun c _ => by exact_mod_cast P.energy_le_one (G c)
      _ = _ := by simp
  have hk := Nat.lt_floor_add_one (30 / ε^5)
  have hK : 30 / ε^5 < (K:ℝ) := by simpa only [K,Nat.cast_add_one] using hk
  have := (div_lt_iff₀ (pow_pos he 5)).mp hK
  nlinarith

#print axioms simultaneous_regularity
end KiwiLean.Wave9_6
