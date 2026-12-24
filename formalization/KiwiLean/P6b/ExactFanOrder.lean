import KiwiLean.P6b.ExactFanWord
import KiwiLean.P6b.ExactOmissions

/-! The adjacent layers order omitting exactly one physical fan.
Transitivity through any third layer is automatic, because each
omission spans just one boundary. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {V : Type} {k : ℕ} {m : Fin k → ℕ} {a b : Fin k}

theorem fan_adjacent (hab : FanBoundary a b) (p : Fin (m a)) (T : Finset (Fin (m b)))
    (x y : Blocks m) (h : (x,y) ∈ fan m a b p T) : x.1.val+1 = y.1.val := by
  obtain ⟨j,_,he⟩ := mem_fan.mp h
  unfold FanBoundary at hab
  unfold link at he
  split at he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    change a.val+1 = b.val
    omega
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    change b.val+1 = a.val
    omega

private def outside (D : Support m) (x y : Blocks m) : Prop :=
  x.1 < y.1 ∧ (x,y) ∉ D

private theorem outside_trans {D : Support m}
    (ho : ∀ x y, (x,y) ∈ D → x.1.val+1 = y.1.val)
    {x y z : Blocks m} (h : outside D x y) (h' : outside D y z) : outside D x z := by
  refine ⟨h.1.trans h'.1,fun hz ↦ ?_⟩
  have hh := ho _ _ hz
  have hx := h.1
  have hy := h'.1
  omega

@[instance_reducible]
def fanOrder (e : Blocks m ≃ V) (hab : FanBoundary a b)
    (p : Fin (m a)) (T : Finset (Fin (m b))) : PartialOrder V where
  le x y := x = y ∨ outside (fan m a b p T) (e.symm x) (e.symm y)
  lt x y := outside (fan m a b p T) (e.symm x) (e.symm y)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl|h) (rfl|h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (outside_trans (fan_adjacent hab p T) h h')
  le_antisymm := by
    rintro x y (rfl|h) (he|h')
    · rfl
    · rfl
    · exact he.symm
    · exact (h.1.not_gt h'.1).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl|h')
      · exact lt_irrefl _ h.1
      · exact h.1.not_gt h'.1
    · rintro ⟨rfl|h,hn⟩
      · exact (hn (Or.inl rfl)).elim
      · exact h

theorem fan_order_data (e : Blocks m ≃ V) (hab : FanBoundary a b)
    (p : Fin (m a)) (T : Finset (Fin (m b))) :
    let _ := fanOrder e hab p T
    (∀ x y, e x < e y → x.1 < y.1) ∧ omissions e = fan m a b p T := by
  let _ := fanOrder e hab p T
  have he (x y : Blocks m) : e x < e y ↔ x.1 < y.1 ∧ (x,y) ∉ fan m a b p T := by
    change outside _ (e.symm (e x)) (e.symm (e y)) ↔ _
    rw [e.symm_apply_apply,e.symm_apply_apply]
    rfl
  refine ⟨fun x y h ↦ ((he x y).mp h).1,?_⟩
  ext ⟨x,y⟩
  rw [mem_omissions,he]
  constructor
  · rintro ⟨hxy,hn⟩
    exact of_not_not fun h ↦ hn ⟨hxy,h⟩
  · intro h
    have hh := fan_adjacent hab p T x y h
    exact ⟨by omega,fun he ↦ he.2 h⟩

theorem order_of_fan [O : PartialOrder V] (e : Blocks m ≃ V)
    (hs : ∀ x y, e x < e y → x.1 < y.1)
    (hab : FanBoundary a b) (p : Fin (m a)) (T : Finset (Fin (m b)))
    (he : omissions e = fan m a b p T) : O = fanOrder e hab p T := by
  apply PartialOrder.ext_lt
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  change e x < e y ↔ outside _ (e.symm (e x)) (e.symm (e y))
  rw [e.symm_apply_apply,e.symm_apply_apply,outside,← he,mem_omissions]
  exact ⟨fun h ↦ ⟨hs x y h,fun hh ↦ hh.2 h⟩,
    fun h ↦ of_not_not (fun hh ↦ h.2 ⟨h.1,hh⟩)⟩

#print axioms fan_order_data
#print axioms order_of_fan
end
end KiwiLean.P6b.Exact
