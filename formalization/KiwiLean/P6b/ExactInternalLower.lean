import KiwiLean.P6b.ExactInternalPivot
import KiwiLean.P6b.ExactInternalUpper

/-! Put the disjoint parts in an arbitrary ordinal order. Their
internal incomparabilities are now the only incomparabilities left. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread Finset
open scoped Classical
noncomputable section

variable {V I : Type} [P : PartialOrder V]

def ChainParts (c : V → I) (z : V) :=
  ∀ a b : V, c a = c b → a ≠ z → b ≠ z → a ≤ b ∨ b ≤ a

def Consecutive (z : V) :=
  ∀ a b d : V, a ≤ b → b ≤ d → (compGraph V)ᶜ.Adj z a →
    (compGraph V)ᶜ.Adj z d → (compGraph V)ᶜ.Adj z b

def LowerStar (c : V → I) := ∃ z, ChainParts c z ∧ Consecutive z

theorem consecutive_pivot (z : V) : Consecutive z := by
  intro a b d hab hbd ha hd
  refine ⟨?_,?_⟩
  · intro he
    have hh : a ≤ z := hab.trans he.symm.le
    exact ha.2 (.inr (lt_of_le_of_ne hh ha.1.symm))
  · rintro (h|h)
    · exact hd.2 (.inl (h.trans_le hbd))
    · exact ha.2 (.inr (hab.trans_lt h))

theorem stack_complement (c : V → I) (r : I → ℕ) (hr : Function.Injective r) :
    (@compGraph V (stackOrder P c r))ᶜ = insideGraph (compGraph V)ᶜ c := by
  ext x y
  change (x ≠ y ∧ ¬ (((c x = c y ∧ x < y) ∨ r (c x) < r (c y)) ∨
    ((c y = c x ∧ y < x) ∨ r (c y) < r (c x)))) ↔ ((x ≠ y ∧ ¬(x < y ∨ y < x)) ∧ c x = c y)
  by_cases h : c x = c y
  · simp [h]
  rcases lt_or_gt_of_ne (hr.ne h) with h'|h' <;> simp [h,h']

theorem stack_chain (c : V → I) (r : I → ℕ) (hr : Function.Injective r) (z : V) :
    @ChainAway V (stackOrder P c r) z ↔ ChainParts c z := by
  have he (x y : V) (h : c x = c y) : (stackOrder P c r).le x y ↔ x ≤ y := by
    change (x = y ∨ (c x = c y ∧ x < y) ∨ r (c x) < r (c y)) ↔ x ≤ y
    constructor
    · rintro (he|⟨_,hxy⟩|hs)
      · exact he.le
      · exact hxy.le
      · exact (hs.ne (congrArg r h)).elim
    · intro hxy
      rcases hxy.eq_or_lt with he|hl
      · exact .inl he
      · exact .inr (.inl ⟨h,hl⟩)
  constructor
  · intro h a b hc ha hb
    exact (h a b ha hb).imp (he a b hc).mp (he b a hc.symm).mp
  · intro h a b ha hb
    by_cases hc : c a = c b
    · exact (h a b hc ha hb).imp (he a b hc).mpr (he b a hc.symm).mpr
    rcases lt_or_gt_of_ne (hr.ne hc) with h'|h'
    · exact .inl (.inr (.inr h'))
    · exact .inr (.inr (.inr h'))

variable [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] [LinearOrder I] [Nonempty I]

theorem parallel_lower (c : V → I) (hs : ∀ i, 0 < sizes c i)
    (hd : missingCount (compGraph V)ᶜ c = 0) :
    (internalCount (compGraph V)ᶜ c + 1) * (Fintype.card V).factorial ≤
      extensions V * (∏ i, (sizes c i).factorial) ∧
    (extensions V * (∏ i, (sizes c i).factorial) =
      (internalCount (compGraph V)ᶜ c + 1) * (Fintype.card V).factorial ↔ LowerStar c) := by
  let r (i : I) := (Fintype.equivFin I i).val
  have hr : Function.Injective r := Fin.val_injective.comp (Fintype.equivFin I).injective
  have hP (x y : V) (h : x < y) : c x = c y := by
    by_contra hn
    exact ((missing_zero _ _).mp hd x y hn).2 (.inl h)
  have he := stack_transfer c r hr hs P (stackOrder P c r) hP (by
    intro x y
    change ((c x = c y ∧ x < y) ∨ r (c x) < r (c y)) ↔ (x < y ∨ r (c x) < r (c y))
    exact or_congr ⟨And.right,fun h ↦ ⟨hP x y h,h⟩⟩ Iff.rfl)
  have hc : (@compGraph V (stackOrder P c r))ᶜ.edgeFinset.card = internalCount (compGraph V)ᶜ c :=
    graph_count_eq (stack_complement c r hr)
  have hb := @extensions_ge_incomparabilities V _ _ (stackOrder P c r)
  have hh := @pivot_extension_iff V _ (stackOrder P c r) _ _
  rw [hc] at hb hh
  rw [he]
  refine ⟨Nat.mul_le_mul_right _ hb,?_⟩
  constructor
  · intro h
    rw [mul_comm,mul_comm (_ + 1)] at h
    obtain ⟨z,hz⟩ := hh.mp (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h)
    exact ⟨z,(stack_chain c r hr z).mp hz,consecutive_pivot z⟩
  · rintro ⟨z,hz,_⟩
    exact congrArg (fun v ↦ v*(Fintype.card V).factorial)
      (hh.mpr ⟨z,(stack_chain c r hr z).mpr hz⟩)

#print axioms stack_complement
#print axioms stack_chain
#print axioms parallel_lower
end
end KiwiLean.P6b.Exact
