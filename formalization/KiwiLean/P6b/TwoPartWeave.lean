import KiwiLean.P6a.Poset
import KiwiLean.P6b.TwoPartProjection

/-! Insert a chain into a prescribed interleaving by listing its cuts.
A cut is the number of core vertices before that point. Encoding the
isolate ranks recovers the cuts first, then all the original core ranks. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V X : Type} {q : ℕ}

def inserted (p : Fin q → ℕ) (t : ℕ) : ℕ :=
  t + (univ.filter (fun i ↦ p i ≤ t)).card

theorem inserted_strict (p : Fin q → ℕ) : StrictMono (inserted p) := by
  intro t s h
  exact Nat.add_lt_add_of_lt_of_le h (card_le_card (monotone_filter_right univ
    (fun _ _ hi ↦ le_trans hi h.le)))

theorem inserted_before {p : Fin q → ℕ} (hp : Monotone p) {t : ℕ} {i : Fin q}
    (h : t < p i) : inserted p t < p i+i.val := by
  have H : univ.filter (fun a ↦ p a ≤ t) ⊆ Iio i := by
    intro a ha
    exact mem_Iio.mpr (lt_of_not_ge (fun h' ↦
      h.not_ge ((hp h').trans (mem_filter.mp ha).2)))
  have hh := card_le_card H
  rw [Fin.card_Iio] at hh
  exact Nat.add_lt_add_of_lt_of_le h hh

theorem inserted_after {p : Fin q → ℕ} (hp : Monotone p) {t : ℕ} {i : Fin q}
    (h : p i ≤ t) : p i+i.val < inserted p t := by
  have H : Iic i ⊆ univ.filter (fun a ↦ p a ≤ t) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(hp (mem_Iic.mp ha)).trans h⟩
  have hh := card_le_card H
  rw [Fin.card_Iic] at hh
  exact Nat.add_lt_add_of_le_of_lt h hh

def weave (t : X → ℕ) (p : Fin q → ℕ) : X ⊕ Fin q → ℕ :=
  Sum.elim (fun x ↦ inserted p (t x)) (fun i ↦ p i+i.val)

theorem weave_injective {t : X → ℕ} {p : Fin q → ℕ} (ht : Function.Injective t)
    (hp : Monotone p) : Function.Injective (weave t p) := by
  have hi : StrictMono (fun i : Fin q ↦ p i+i.val) :=
    fun _ _ h ↦ Nat.add_lt_add_of_le_of_lt (hp h.le) h
  have hne (x : X) (i : Fin q) : inserted p (t x) ≠ p i+i.val := by
    rcases lt_or_ge (t x) (p i) with h|h
    · exact (inserted_before hp h).ne
    · exact (inserted_after hp h).ne'
  rintro (x|i) (y|j) h
  · exact congrArg Sum.inl (ht ((inserted_strict p).injective h))
  · exact (hne x j h).elim
  · exact (hne y i h.symm).elim
  · exact congrArg Sum.inr (hi.injective h)

theorem weave_unique {t s : X → ℕ} {p r : Fin q → ℕ} (h : weave t p = weave s r) :
    t = s ∧ p = r := by
  have hp : p = r := funext fun i ↦ Nat.add_right_cancel (show p i+i.val = r i+i.val from
    congrFun h (.inr i))
  subst r
  exact ⟨funext (fun x ↦ (inserted_strict p).injective (congrFun h (.inl x))),rfl⟩

variable [Fintype X] [PartialOrder V]

structure CoreOrder (e : X ⊕ Fin q ≃ V) (t : X → ℕ) : Prop where
  inj : Function.Injective t
  bound : ∀ x, t x < Fintype.card X
  strict : ∀ x y, baseMap e x < baseMap e y → t x < t y

def ValidCut (e : X ⊕ Fin q ≃ V) (t : X → ℕ) (i : Fin q) (r : ℕ) : Prop :=
  r ≤ Fintype.card X ∧
  (∀ x, baseMap e x < returned e i → t x < r) ∧
  (∀ x, returned e i < baseMap e x → r ≤ t x)

structure CutOrder (e : X ⊕ Fin q ≃ V) (t : X → ℕ) (p : Fin q → ℕ) : Prop where
  mono : Monotone p
  cut : ∀ i, ValidCut e t i (p i)

theorem weave_order [Fintype V] [DecidableEq V] (e : X ⊕ Fin q ≃ V)
    (hi : StrictMono (returned e)) {t : X → ℕ} {p : Fin q → ℕ}
    (ht : CoreOrder e t) (hp : CutOrder e t p) :
    (weave t p ∘ e.symm) ∈ (orders V (Fintype.card V-1)).filter Function.Injective := by
  refine mem_filter.mpr ⟨mem_orders.mpr ⟨?_,?_⟩,(weave_injective ht.inj hp.mono).comp
    e.symm.injective⟩
  · apply StrictMono.monotone
    intro x y h
    obtain ⟨x|i,rfl⟩ := e.surjective x <;> obtain ⟨y|j,rfl⟩ := e.surjective y <;>
      simp only [Function.comp_apply,Equiv.symm_apply_apply,weave,Sum.elim_inl,Sum.elim_inr]
    · exact inserted_strict _ (ht.strict x y h)
    · exact inserted_before hp.mono ((hp.cut j).2.1 x h)
    · exact inserted_after hp.mono ((hp.cut i).2.2 y h)
    · have h' : i < j := hi.lt_iff_lt.mp h
      exact Nat.add_lt_add_of_le_of_lt (hp.mono h'.le) h'
  · intro x
    have hc : Fintype.card X+q = Fintype.card V := by
      simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr e
    obtain ⟨y|i,rfl⟩ := e.surjective x <;>
      simp only [Function.comp_apply,Equiv.symm_apply_apply,weave,Sum.elim_inl,Sum.elim_inr]
    · have h₁ := ht.bound y
      have h₂ := card_le_univ (univ.filter (fun a ↦ p a ≤ t y))
      rw [Fintype.card_fin] at h₂
      unfold inserted
      omega
    · have h₁ := (hp.cut i).1
      omega

theorem count_codes [Fintype V] [DecidableEq V] (e : X ⊕ Fin q ≃ V)
    (hi : StrictMono (returned e)) {α : Type} (S : Finset α)
    (t : α → X → ℕ) (p : α → Fin q → ℕ)
    (ht : ∀ a ∈ S, CoreOrder e (t a)) (hp : ∀ a ∈ S, CutOrder e (t a) (p a))
    (hu : ∀ a ∈ S, ∀ b ∈ S, t a = t b → p a = p b → a = b) :
    S.card ≤ extensions V := by
  unfold extensions
  refine card_le_card_of_injOn (fun a ↦ weave (t a) (p a) ∘ e.symm)
    (fun a ha ↦ weave_order e hi (ht a ha) (hp a ha)) ?_
  intro a ha b hb he
  have H : weave (t a) (p a) = weave (t b) (p b) := by
    funext x
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun he (e x)
  exact hu a ha b hb (weave_unique H).1 (weave_unique H).2

#print axioms count_codes
end
end KiwiLean.P6b.TwoPart
