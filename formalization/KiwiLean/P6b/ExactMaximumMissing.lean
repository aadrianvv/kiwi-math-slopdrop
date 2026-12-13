import KiwiLean.P6b.ExactStarGainOrder
import KiwiLean.P6b.ExactStarStrict
import KiwiLean.P6b.ExactFanBudget
import KiwiLean.P6b.ExactFanEquality

/-! Exact missing-only upper bound at a fixed size list, including its
equality characterization. -/
namespace KiwiLean.P6b.Exact

open KiwiLean.P6a Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  {k s t : ℕ} {m : Fin k → ℕ}

def BestFan (D : Support m) (s t : ℕ) : Prop :=
  ∃ (a b : Fin k) (p : Fin (m a)) (T : Finset (Fin (m b))),
    FanBoundary a b ∧ D = fan m a b p T ∧
      ((m a = s ∧ m b = t) ∨ (D.card = 1 ∧ m a = t ∧ m b = s))

theorem pairs_pos_card {α : Type*} [DecidableEq α] {D : Finset (α × α)}
    (h : 0 < (orderedPairs D).card) : 1 < D.card := by
  obtain ⟨z,hz⟩ := card_pos.mp h
  have hh := mem_filter.mp ((congrArg (fun S : Finset ((α × α) × (α × α)) ↦ z ∈ S)
    (orderedPairs_offDiag D)).mp hz)
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hh.1
  exact one_lt_card.mpr ⟨_,h₁,_,h₂,hne⟩

theorem upper_missing_at_list (e : Blocks m ≃ V)
    (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val)
    (hne : 0 < (omissions e).card) (ht : (omissions e).card ≤ t) (hst : t ≤ s)
    (hpair : LeastPair m s t) (hsn : s ≤ Fintype.card V) (htn : t ≤ Fintype.card V)
    {C : ℝ} (hC : C < Fintype.card V)
    (hz : ∑ w ∈ usableNonstar e, wordMass e w ≤
      C*((orderedPairs (omissions e)).card:ℝ)/(Fintype.card V:ℝ)^4) :
    (extensions V:ℝ)/(∏ i,(m i).factorial : ℕ) ≤ 1+starGain s t (omissions e).card ∧
    ((extensions V:ℝ)/(∏ i,(m i).factorial : ℕ) = 1+starGain s t (omissions e).card ↔
      BestFan (omissions e) s t) := by
  classical
  let D := omissions e
  let n := Fintype.card V
  let d := D.card
  let P := ((orderedPairs D).card:ℝ)
  let A (q : ℕ) := fanTerm n D q
  let z := ∑ w ∈ usableNonstar e, wordMass e w
  have hpos : 0 < s := by omega
  have hP : 0 ≤ P := by unfold P; positivity
  have hA (q : ℕ) (hq : q < d) : A q ≤ starBudget d s t q :=
    fanTerm_le (Fintype.card_congr e) ht hst hpair q hq
  have hgap (h : 0 < P) : 1 < d ∧
      A 1 ≤ starBudget d s t 1 - P/((s:ℝ)*t*((t:ℝ)-1)) := by
    have hh := pairs_pos_card (Nat.cast_pos.mp h)
    exact ⟨hh,fanTerm_gap (Fintype.card_congr e) hh ht hst hpair⟩
  have hU := upper_gain_le ht hpos hsn htn hA hP hC hgap hz
  have hdecomp : (extensions V:ℝ)/(∏ i,(m i).factorial : ℕ) =
      1+(∑ q ∈ range d,A q)+z := extensions_fan_split e hs ho
  refine ⟨?_,?_⟩
  · rw [hdecomp,add_assoc]
    exact add_le_add_right hU.1 _
  constructor
  · intro h
    have he : (∑ q ∈ range d,A q)+z = starGain s t d := by
      rw [hdecomp,add_assoc] at h
      exact add_left_cancel h
    have hP₀ : P = 0 := le_antisymm (le_of_not_gt (fun hp ↦ (hU.2 hp).ne he)) hP
    have hz₀ : z ≤ 0 := by
      change z ≤ C*P/(n:ℝ)^4 at hz
      simpa only [hP₀,mul_zero,zero_div] using hz
    have hf : IsFan D := by
      by_contra hn
      have hh := fanTerm_last_zero n hne hn
      exact (zero_full_fan_strict hne ht hpos hA hh hz₀).ne he
    obtain ⟨a,b,c,T,hab,hf⟩ := hf
    have hne' : a ≠ b := by
      intro hh
      subst b
      rcases hab with h₁ | h₁ <;> omega
    have hdT : d = T.card := by change D.card = _; rw [hf,card_fan]
    have hG : starGain (m a) (m b) d = starGain s t d := by
      have hh := fan_extensions e hs ho hab c T hf
      rw [← hdT, h] at hh
      exact (add_left_cancel hh).symm
    obtain ⟨ht',hs'⟩ := hpair a b hne'
    refine ⟨a,b,c,T,hab,hf,?_⟩
    rcases le_total (m b) (m a) with hsab|hsba
    · simp only [min_eq_right hsab,max_eq_left hsab] at ht' hs'
      exact Or.inl ((starGain_ordered ht hne hpos hsab ht' hs').2.2.1.mp hG)
    · simp only [min_eq_left hsba,max_eq_right hsba] at ht' hs'
      obtain ⟨hS,hT,hd'|hT'⟩ := (starGain_ordered ht hne hpos hsba ht' hs').2.2.2.mp hG
      · exact Or.inr ⟨hd',hT,hS⟩
      · exact Or.inl ⟨hT'.trans hS,hT'.symm.trans hT⟩
  · rintro ⟨a,b,c,T,hab,hf,hgood⟩
    have hdT : (omissions e).card = T.card := by rw [hf,card_fan]
    have hh := fan_extensions e hs ho hab c T hf
    rw [← hdT] at hh
    rcases hgood with ⟨h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
    · rwa [h₁,h₂] at hh
    · rw [h₁,h₂] at hh
      rw [h₀] at hh ⊢
      simpa [starGain,mul_comm (s:ℝ) (t:ℝ)] using hh

#print axioms upper_missing_at_list

end
end KiwiLean.P6b.Exact
