import KiwiLean.P6b.ExactChainCount
import KiwiLean.P6b.ExactPosetMinimum

/-! Explicit witness for the minimum: a single comparison between
chains and all its transitive consequences. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
noncomputable section

variable {V I : Type} {m : I → ℕ} {a b : I} {i j s t d : ℕ}

def rectRel (a b : I) (i j : ℕ) (x y : Blocks m) :=
  (x.1 = y.1 ∧ x.2.val < y.2.val) ∨
    (x.1 = a ∧ y.1 = b ∧ x.2.val < i ∧ m b-y.2.val ≤ j)

private theorem rect_irrefl (hab : a ≠ b) (i j : ℕ) (x : Blocks m) : ¬rectRel a b i j x x := by
  rintro (h|h)
  · exact lt_irrefl _ h.2
  · exact hab (h.1.symm.trans h.2.1)

private theorem rect_trans (hab : a ≠ b) {x y z : Blocks m}
    (h : rectRel a b i j x y) (h' : rectRel a b i j y z) : rectRel a b i j x z := by
  rcases h with ⟨he,hx⟩|⟨ha,hb,hx,hy⟩ <;> rcases h' with ⟨he',hy'⟩|⟨ha',hb',hy',hz⟩
  · exact Or.inl ⟨he.trans he',hx.trans hy'⟩
  · exact Or.inr ⟨he.trans ha',hb',hx.trans hy',hz⟩
  · exact Or.inr ⟨ha,he'.symm.trans hb,hx,by omega⟩
  · exact (hab (ha'.symm.trans hb)).elim

@[instance_reducible]
def rectangleOrder (e : Blocks m ≃ V) (hab : a ≠ b) (i j : ℕ) : PartialOrder V where
  le x y := x = y ∨ rectRel a b i j (e.symm x) (e.symm y)
  lt x y := rectRel a b i j (e.symm x) (e.symm y)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl|h) (rfl|h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (rect_trans hab h h')
  le_antisymm := by
    rintro x y (rfl|h) (he|h')
    · rfl
    · rfl
    · exact he.symm
    · exact (rect_irrefl hab i j _ (rect_trans hab h h')).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl|h')
      · exact rect_irrefl hab i j _ h
      · exact rect_irrefl hab i j _ (rect_trans hab h h')
    · rintro ⟨rfl|h,hn⟩
      · exact (hn (Or.inl rfl)).elim
      · exact h

variable [Fintype I] [DecidableEq I]

theorem rectangle_data (e : Blocks m ≃ V) (hab : a ≠ b) (hi : i ≤ m a) (hj : j ≤ m b) :
    let _ := rectangleOrder e hab i j
    ChainBoxes e ∧ demands e = rectangle a b i j := by
  let _ := rectangleOrder e hab i j
  have hr (x y : Blocks m) : e x < e y ↔ rectRel a b i j x y := by
    change rectRel a b i j (e.symm (e x)) (e.symm (e y)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  constructor
  · exact fun _ _ _ h ↦ (hr _ _).mpr (Or.inl ⟨rfl,Fin.lt_def.mp h⟩)
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨⟨⟨c,u⟩,⟨f,v⟩⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hlt⟩ := (mem_crossPairs _ _ _).mp h
    rcases (hr _ _).mp hlt with h'|⟨ha,hb,hx,hy⟩
    · exact (hne h'.1).elim
    · change c = a at ha
      change f = b at hb
      subst c f
      exact mem_rectangle.mpr ⟨rfl,rfl,Nat.succ_pos _,hx,
        Nat.sub_pos_of_lt v.isLt,hy⟩
  · rintro ⟨⟨c,f⟩,u,v⟩ hz
    obtain ⟨ha,hb,hu,hu',hv,hv'⟩ := mem_rectangle.mp hz
    subst c f
    let x : Fin (m a) := ⟨u-1,by omega⟩
    let y : Fin (m b) := ⟨m b-v,by omega⟩
    have hh := (mem_demands e a b x y).mpr ⟨hab,(hr _ _).mpr
      (Or.inr ⟨rfl,rfl,show u-1 < i by omega,show m b-(m b-v) ≤ j by omega⟩)⟩
    rwa [show x.val+1=u by exact Nat.sub_add_cancel hu,
      show m b-y.val=v by exact Nat.sub_sub_self (hv'.trans hj)] at hh

variable [Fintype V] [DecidableEq V]

theorem lower_attained (e : Blocks m ≃ V) (hab : a ≠ b) (ha : m a = s) (hb : m b = t)
    (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t)
    (hsmall : 16*d ≤ s) (hbudget : 258*d*(Fintype.card I)^2 < s) :
    ∃ c l : ℕ, Realizes (Fintype.card V) c l ∧
      2*c + Fintype.card V = (∑ z, (m z)^2) + 2*d ∧ (l:ℝ) = lowerValue V m s t d := by
  let _ := rectangleOrder e hab 1 d
  obtain ⟨hc,he⟩ := rectangle_data e hab (show 1 ≤ m a by omega) (show d ≤ m b by omega)
  have hD : (crossPairs e).card = d := by
    rw [← demands_card,he,card_rectangle,one_mul]
  have hh := exact_chain_minimum e hc hD hd ht hs hpair hsmall hbudget
  refine ⟨comparisons V,extensions V,⟨V,inferInstance,inferInstance,inferInstance,rfl,rfl,rfl⟩,
    ?_,hh.2.mpr ⟨a,b,hab,Or.inl ⟨he,Or.inl ⟨ha,hb⟩⟩⟩⟩
  rw [chain_count e hc,hD]

#print axioms rectangle_data
#print axioms lower_attained
end
end KiwiLean.P6b.Exact
