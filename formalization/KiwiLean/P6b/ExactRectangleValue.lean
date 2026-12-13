import KiwiLean.P6b.ExactOrderEquality

/-! Every admissible rectangle candidate is attainable with its
advertised exact value, even when the deficit is too large to use
the local optimizer classification. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
noncomputable section

variable {V I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {a b : I} {s t d : ℕ}

theorem best_chain_value [Fintype V] [DecidableEq V] [PartialOrder V]
    (e : Blocks m ≃ V) (hc : ChainBoxes e) (hd : 1 ≤ d) (ht : d ≤ t)
    (hs : t ≤ s) (hpair : LeastPair m s t) (hb : BestChainOrder e s t d) :
    2*comparisons V + Fintype.card V = (∑ z, (m z)^2) + 2*d ∧
      (extensions V:ℝ) = lowerValue V m s t d := by
  have hh := (best_iff_order e hc hd ht hpair).mpr hb
  constructor
  · rw [chain_count e hc,← demands_card]
    obtain ⟨x,y,_,he⟩ := hh
    rcases he with ⟨he,_⟩|⟨he,_⟩
    · rw [he,card_rectangle,one_mul]
    · rw [he,card_rectangle,mul_one]
  let f := e.trans (Fintype.equivFin V)
  have he : ((Fintype.card V).factorial:ℝ)/(∏ x, ((m x).factorial:ℝ)) =
      (words (Fin (Fintype.card V)) m).card := by
    have hp : 0 < ∏ x, ((m x).factorial:ℝ) :=
      prod_pos (fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
    apply (div_eq_iff hp.ne').mpr
    have hw := words_factorial f
    rw [Fintype.card_fin] at hw
    exact_mod_cast hw.symm
  rw [lowerValue,he,extensions_by_demands e hc,accepted_value,best_exact _ hd ht hs hpair hh,
    mul_sub,mul_one]

theorem feasible_rectangle (m : I → ℕ) (hab : a ≠ b) (hd : 1 ≤ d) (ht : d ≤ m b)
    (hs : m b ≤ m a) (hpair : LeastPair m (m a) (m b)) :
    ∃ c l : ℕ, Realizes (∑ i, m i) c l ∧
      2*c + (∑ i, m i) = (∑ i, (m i)^2) + 2*d ∧
      (l:ℝ) = ((∑ i, m i).factorial:ℝ)/(∏ i, ((m i).factorial:ℝ)) *
        (1-violation (m a) (m b) d) := by
  let e := Equiv.refl (Blocks m)
  let _ := rectangleOrder e hab 1 d
  have he : Fintype.card (Blocks m) = ∑ i, m i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hc : ChainBoxes e := (rectangle_data e hab (hd.trans (ht.trans hs)) ht).1
  have hb : BestChainOrder e (m a) (m b) d := ⟨a,b,hab,Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨hk,hl⟩ := best_chain_value e hc hd ht hs hpair hb
  unfold lowerValue at hl
  rw [he] at hk hl
  exact ⟨comparisons (Blocks m),extensions (Blocks m),
    ⟨Blocks m,inferInstance,inferInstance,inferInstance,he,rfl,rfl⟩,hk,hl⟩

#print axioms best_chain_value
#print axioms feasible_rectangle
end
end KiwiLean.P6b.Exact
