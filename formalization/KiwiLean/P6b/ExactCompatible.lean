import KiwiLean.P6b.ExactInterleavings
import KiwiLean.P6b.ExactOmissions
import KiwiLean.P6b.ExactZeroSlots

/-! Legal interleavings are exactly the words whose inversions
land on physical omissions under the within-block assignments. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6b.ExactWordInversion Finset
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] {k : ℕ} {m : Fin k → ℕ}
    {e : Blocks m ≃ V} {w : Interleaving m (Fintype.card V)} {σ : Within m}

theorem compatible_iff (hs : ∀ x y, e x < e y → x.1 < y.1) :
    Compatible e w σ ↔ ∀ x y : Blocks m,
      x.1 < y.1 → sorted w.property y < sorted w.property x →
      (assign σ x,assign σ y) ∈ omissions e := by
  constructor
  · intro h x y hxy hrev
    exact (mem_omissions ..).mpr ⟨hxy,fun he ↦ hrev.not_ge (h x y he).le⟩
  · intro h x y hxy
    have hc : x.1 < y.1 := hs (assign σ x) (assign σ y) hxy
    have hne : sorted w.property x ≠ sorted w.property y := fun he ↦
      hc.ne (congrArg Sigma.fst ((sorted w.property).injective he))
    exact (lt_or_gt_of_ne hne).resolve_right (fun hr ↦
      ((mem_omissions ..).mp (h x y hc hr)).2 hxy)

theorem compatible_wide_iff (hs : ∀ x y, e x < e y → x.1 < y.1) :
    Compatible e w σ ↔ ∀ x y, Inv (wide (sorted w.property)) x y →
      (assign σ ((zeroSlots m).symm x),assign σ ((zeroSlots m).symm y)) ∈ omissions e := by
  rw [compatible_iff hs]
  constructor
  · intro h x y hxy
    exact h _ _ (Fin.lt_def.mpr hxy.1) hxy.2
  · intro h x y hxy hrev
    have hh := h _ _ ((wide_inv (sorted w.property) x y).mpr ⟨hxy,hrev⟩)
    simpa only [Equiv.symm_apply_apply] using hh

theorem wide_adjacent (hs : ∀ x y, e x < e y → x.1 < y.1)
    (ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val)
    (hw : (assignments e w).Nonempty) :
    ∀ x y, Inv (wide (sorted w.property)) x y → y.1 = x.1+1 := by
  obtain ⟨σ,hσ⟩ := hw
  intro x y hxy
  have hh := (compatible_wide_iff hs).mp (mem_assignments.mp hσ) x y hxy
  exact (ho _ _ hh).symm

#print axioms compatible_iff
#print axioms compatible_wide_iff
#print axioms wide_adjacent
end
end KiwiLean.P6b.Exact
