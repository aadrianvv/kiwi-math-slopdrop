import KiwiLean.P6b.ExactMaximumMissing
import KiwiLean.P6b.ExactInternalFits

/-! The exact upper recipes carry only the order shape, the exact
comparison count, and a numerical score computed from the layer sizes. -/
namespace KiwiLean.P6b.Exact

open KiwiLean.P6a Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

def MaximumRecipe (k : ℕ) (p x : ℝ) : Prop :=
  comparisons V = targetEdges p (Fintype.card V) ∧
  ((∃ (c : V → Fin k) (i : Fin k) (h : ℕ),
      (∀ a, 0 < sizes c a) ∧ Joined c ∧ UpperStar c ∧
      internalCount (compGraph V) c = h ∧ h+1 ≤ sizes c i ∧
      crossCount (sizes c)+h = targetEdges p (Fintype.card V) ∧
      x = layerBase (sizes c)/((h:ℝ)+1)) ∨
    ∃ (m : Fin k → ℕ) (e : Blocks m ≃ V) (a b : Fin k) (d : ℕ),
      (∀ i, 0 < m i) ∧ a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
      1 ≤ d ∧ d ≤ m b ∧ (omissions e).card = d ∧
      (∀ x y, e x < e y → x.1 < y.1) ∧
      (∀ x y, (x,y) ∈ omissions e → x.1.val+1 = y.1.val) ∧
      BestFan (omissions e) (m a) (m b) ∧
      crossCount m = targetEdges p (Fintype.card V)+d ∧
      x = layerBase m*(1+starGain (m a) (m b) d))

theorem bestFan_value {k s t : ℕ} {m : Fin k → ℕ} (e : Blocks m ≃ V)
    (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val+1 = y.1.val)
    (hf : BestFan (omissions e) s t) :
    (extensions V:ℝ) = layerBase m*(1+starGain s t (omissions e).card) := by
  obtain ⟨a,b,c,T,hab,he,hgood⟩ := hf
  have hdT : (omissions e).card = T.card := by rw [he,card_fan]
  have hh := fan_extensions e hs ho hab c T he
  rw [← hdT] at hh
  have heq : (extensions V:ℝ)/(∏ i,(m i).factorial : ℕ) =
      1+starGain s t (omissions e).card := by
    rcases hgood with ⟨h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
    · rwa [h₁,h₂] at hh
    · rw [h₁,h₂] at hh
      rw [h₀] at hh ⊢
      simpa [starGain,mul_comm (s:ℝ) (t:ℝ)] using hh
  have hP : (0:ℝ) < ((∏ i,(m i).factorial : ℕ):ℝ) := by push_cast; positivity
  have hy := (div_eq_iff hP.ne').mp heq
  rw [mul_comm] at hy
  simpa only [layerBase,Nat.cast_prod] using hy

theorem MaximumRecipe.correct {k : ℕ} {p x : ℝ} (h : MaximumRecipe (V := V) k p x) :
    comparisons V = targetEdges p (Fintype.card V) ∧
    (extensions V:ℝ) = x ∧ x ∈ maximumScores k p (Fintype.card V) := by
  obtain ⟨hc,h⟩ := h
  refine ⟨hc,?_⟩
  rcases h with ⟨c,i,h,hm,hj,hs,hc,hi,hcross,rfl⟩ |
    ⟨m,e,a,b,d,hm,hab,hs,hpair,hd,ht,hcard,Hs,Ho,Hf,hcross,rfl⟩
  · have _ : Nonempty (Fin k) := ⟨i⟩
    obtain ⟨v,_⟩ := card_pos.mp (hm i)
    let _ : Nonempty V := ⟨v⟩
    have hh := (joined_upper c hm hj).2.mpr hs
    rw [hc] at hh
    have he : (extensions V:ℝ) = layerBase (sizes c)/((h:ℝ)+1) := by
      apply (eq_div_iff (by positivity)).mpr
      unfold layerBase
      exact_mod_cast hh
    exact ⟨he,⟨sizes c,hm,color_total c,Or.inl ⟨i,h,hi,hcross,rfl⟩⟩⟩
  · have hh := Fintype.card_congr e
    rw [Fintype.card_sigma] at hh
    simp only [Fintype.card_fin] at hh
    exact ⟨hcard ▸ bestFan_value e Hs Ho Hf,
      ⟨m,hm,hh,Or.inr ⟨a,b,d,hab,hs,hpair,hd,ht,hcross,rfl⟩⟩⟩

#print axioms MaximumRecipe.correct

end
end KiwiLean.P6b.Exact
