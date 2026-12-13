import KiwiLean.P6b.ExactWordInversion

/-! The ordered colors of the touched slots determine their relative order,
because within each color the slots must appear in their intrinsic order. -/
namespace KiwiLean.P6b.ExactWordInversion

variable {m : ℕ → ℕ} {n v : ℕ} {T : Set (Slot m)}

def respects (f : Slot m ≃ Fin n) : Prop :=
  ∀ a, StrictMono fun j : Fin (m a) ↦ f ⟨a,j⟩

theorem touched_colors_inj (u w : Slot m ≃ Fin n)
    (hu : respects u) (hw : respects w)
    (e g : Fin v ≃ T)
    (he : StrictMono fun j ↦ u (e j).val)
    (hg : StrictMono fun j ↦ w (g j).val)
    (hc : ∀ j, (e j).val.1 = (g j).val.1) : e = g := by
  apply Equiv.ext
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have H (x y : T) (h : x.val.1 = y.val.1) :
        x = y ∨
          (u x.val < u y.val ∧ w x.val < w y.val) ∨
          (u y.val < u x.val ∧ w y.val < w x.val) := by
      obtain ⟨⟨a,k⟩,ha⟩ := x
      obtain ⟨⟨b,l⟩,hb⟩ := y
      change a = b at h
      subst b
      rcases lt_trichotomy k l with hkl | rfl | hlk
      · exact Or.inr (Or.inl ⟨hu a hkl,hw a hkl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hu a hlk,hw a hlk⟩)
    rcases H (e j) (g j) (hc j) with hh | ⟨_,h⟩ | ⟨h,_⟩
    · exact hh
    · let i := g.symm (e j)
      have hi : g i = e j := g.apply_symm_apply _
      have hij : i < j := hg.lt_iff_lt.mp (by simpa only [hi] using h)
      have hh := ih i hij
      have hh' : e i = e j := hh.trans hi
      exact False.elim (hij.ne (e.injective hh'))
    · let i := e.symm (g j)
      have hi : e i = g j := e.apply_symm_apply _
      have hij : i < j := he.lt_iff_lt.mp (by simpa only [hi] using h)
      have hh := ih i hij
      have hh' : g i = g j := hh.symm.trans hi
      exact False.elim (hij.ne (g.injective hh'))

theorem recover_from_colors (u w : Slot m ≃ Fin n)
    (hu : respects u) (hw : respects w)
    (e g : Fin v ≃ T)
    (he : StrictMono fun j ↦ u (e j).val)
    (hg : StrictMono fun j ↦ w (g j).val)
    (hc : ∀ j, (e j).val.1 = (g j).val.1)
    (hU : ∀ x y, Inv u x y → x ∈ T ∧ y ∈ T)
    (hV : ∀ x y, Inv w x y → x ∈ T ∧ y ∈ T) : u = w := by
  have hh := touched_colors_inj u w hu hw e g he hg hc
  subst g
  apply recover_from_touched u w hu hw T hU hV
  intro x hx y hy
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
  have h₁ : u (e i).val < u (e j).val ↔ i < j := he.lt_iff_lt
  have h₂ : w (e i).val < w (e j).val ↔ i < j := hg.lt_iff_lt
  have hr := h₁.trans h₂.symm
  simpa only [hi,hj] using hr

#print axioms recover_from_colors

end KiwiLean.P6b.ExactWordInversion
