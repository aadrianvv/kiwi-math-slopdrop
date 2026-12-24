import KiwiLean.P6b.ExactHull

/-! Exact lower-count classification in the chain interleaving model.
Only the two endpoint rectangles, on a least pair of sizes and with
the orientation chosen by the binomial ratio, can attain equality. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

def BestOrientation (u v s t d : ℕ) : Prop :=
  (u = s ∧ v = t) ∨ (d = 1 ∧ u = t ∧ v = s)

variable {I : Type} [DecidableEq I] {m : I → ℕ} {D : Finset (Demand I)}
    {s t d : ℕ}

def BestDemand (m : I → ℕ) (D : Finset (Demand I)) (s t d : ℕ) : Prop :=
  ∃ a b, a ≠ b ∧
    ((D = rectangle a b 1 d ∧ BestOrientation (m a) (m b) s t d) ∨
     (D = rectangle a b d 1 ∧ BestOrientation (m b) (m a) s t d))

variable [Fintype I] {X : Type} [Fintype X] [LinearOrder X]

theorem best_exact (X : Type) [Fintype X] [LinearOrder X] (hd : 1 ≤ d) (ht : d ≤ t)
    (hs : t ≤ s) (hpair : LeastPair m s t) (hbest : BestDemand m D s t d) :
    ((rejected X m D).card:ℝ) = (words X m).card * violation s t d := by
  obtain ⟨a,b,hab,he⟩ := hbest
  obtain ⟨hl,hu⟩ := hpair a b hab
  have ha := ht.trans (hl.trans (min_le_left _ _))
  have hb := ht.trans (hl.trans (min_le_right _ _))
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [first_rejected X hab hd ha hb,(violation_optimal hd ht hs hl hu).2.mpr h]
  · obtain ⟨hl',hu'⟩ := hpair b a hab.symm
    rw [last_rejected X hab hd ha hb,(violation_optimal hd ht hs hl' hu').2.mpr h]

theorem compare_rejected (h : ClosedDemands m D) (hc : D.card = d)
    (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t)
    (hsmall : 16*d ≤ s) (hbudget : 258*d*(Fintype.card I)^2 < s) (hw : (words X m).Nonempty) :
    ((rejected X m D).card:ℝ) ≤ (words X m).card * violation s t d ∧
      (((rejected X m D).card:ℝ) = (words X m).card * violation s t d ↔ BestDemand m D s t d) := by
  have hp : 0 < ((words X m).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  suffices hh : ((rejected X m D).card:ℝ) < (words X m).card * violation s t d ∨
      BestDemand m D s t d by
    have H := best_exact (D := D) X hd ht hs hpair
    rcases hh with hh|hh
    · exact ⟨hh.le,fun h' ↦ (hh.ne h').elim,H⟩
    · exact ⟨(H hh).le,fun _ ↦ hh,H⟩
  by_cases h₁ : ∃ a b, ((a,b),1,d) ∈ D
  · obtain ⟨a,b,hz⟩ := h₁
    have hab := (h.valid _ _ _ _ hz).1
    have he := h.exhaust hz (by rw [hc,one_mul])
    obtain ⟨hl,hu⟩ := hpair a b hab
    obtain ⟨hle,heq⟩ := violation_optimal hd ht hs hl hu
    rcases hle.eq_or_lt with he'|hlt
    · exact Or.inr ⟨a,b,hab,Or.inl ⟨he,heq.mp he'⟩⟩
    · left
      rw [he,first_rejected X hab hd (ht.trans (hl.trans (min_le_left _ _)))
        (ht.trans (hl.trans (min_le_right _ _)))]
      exact mul_lt_mul_of_pos_left hlt hp
  by_cases h₂ : ∃ a b, ((a,b),d,1) ∈ D
  · obtain ⟨a,b,hz⟩ := h₂
    have hab := (h.valid _ _ _ _ hz).1
    have he := h.exhaust hz (by rw [hc,mul_one])
    obtain ⟨hl,hu⟩ := hpair b a hab.symm
    obtain ⟨hle,heq⟩ := violation_optimal hd ht hs hl hu
    rcases hle.eq_or_lt with he'|hlt
    · exact Or.inr ⟨a,b,hab,Or.inr ⟨he,heq.mp he'⟩⟩
    · left
      rw [he,last_rejected X hab hd (ht.trans (hl.trans (min_le_right _ _)))
        (ht.trans (hl.trans (min_le_left _ _)))]
      exact mul_lt_mul_of_pos_left hlt hp
  left
  push Not at h₁ h₂
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (no_corner X h hc h₁ h₂)))
    (minor_union_strict hd ht hs hpair hsmall hbudget hw)

def accepted (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ) (D : Finset (Demand I)) :=
  words X m \ rejected X m D

theorem accepted_value (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ)
    (D : Finset (Demand I)) :
    ((accepted X m D).card:ℝ) = (words X m).card - (rejected X m D).card := by
  have h : rejected X m D ⊆ words X m := by
    refine biUnion_subset.mpr fun _ _ ↦ ?_
    exact filter_subset _ _
  rw [accepted,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

theorem missing_minimum (h : ClosedDemands m D) (hc : D.card = d)
    (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t)
    (hsmall : 16*d ≤ s) (hbudget : 258*d*(Fintype.card I)^2 < s) (hw : (words X m).Nonempty) :
    (words X m).card * (1-violation s t d) ≤ ((accepted X m D).card:ℝ) ∧
      (((accepted X m D).card:ℝ) = (words X m).card * (1-violation s t d) ↔
        BestDemand m D s t d) := by
  obtain ⟨hle,heq⟩ := compare_rejected h hc hd ht hs hpair hsmall hbudget hw
  rw [accepted_value,mul_sub,mul_one,← heq]
  exact ⟨sub_le_sub_left hle _,by constructor <;> intro he <;> linarith only [he]⟩

#print axioms compare_rejected
#print axioms missing_minimum
end
end KiwiLean.P6b.Exact
