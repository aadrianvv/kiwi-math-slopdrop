import KiwiLean.P6b.ExactFanSupport
import KiwiLean.P6b.ExactZeroSlots

/-! Pull back a physical fan through its within-color assignments.
The resulting ordered-slot support determines the whole word. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6b.ExactWordInversion
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

def wordSlots (w : Interleaving m n) : Support m :=
  wordSupport w (fun _ ↦ Equiv.refl _)

theorem mem_wordSlots {w : Interleaving m n} {x y : Blocks m} :
    (x,y) ∈ wordSlots w ↔ x.1 < y.1 ∧ sorted w.property y < sorted w.property x := by
  rw [wordSlots,mem_wordSupport]
  rfl

theorem wordSlots_injective : Function.Injective (wordSlots (m := m) (n := n)) := by
  intro u w he
  have hh : wide (sorted u.property) = wide (sorted w.property) := by
    refine recover _ _ (wide_sorted u.property) (wide_sorted w.property) ?_
    intro x y
    obtain ⟨i,rfl⟩ := (zeroSlots m).surjective x
    obtain ⟨j,rfl⟩ := (zeroSlots m).surjective y
    rw [wide_inv,wide_inv,← mem_wordSlots,← mem_wordSlots,he]
  apply Subtype.ext
  exact (paint_sorted u.property).symm.trans ((congrArg paint (wide_injective hh)).trans
    (paint_sorted w.property))

theorem fan_pullback {w : Interleaving m n} {σ : Within m} {a b : Fin k}
    {p : Fin (m a)} {T : Finset (Fin (m b))}
    (h : wordSupport w σ = fan m a b p T) :
    wordSlots w = fan m a b ((σ a).symm p) (T.image (σ b).symm) := by
  have hm (j : Fin (m b)) :
      Prod.map (assign σ) (assign σ) (link m a b ((σ a).symm p) ((σ b).symm j)) =
        link m a b p j := by
    have hh (i : Fin k) (t : Fin (m i)) : assign σ ⟨i,(σ i).symm t⟩ = ⟨i,t⟩ :=
      congrArg (Sigma.mk i) ((σ i).apply_symm_apply t)
    unfold link
    split <;> simp only [Prod.map,hh]
  ext ⟨x,y⟩
  rw [mem_wordSlots,← mem_wordSupport_at (σ := σ),h,mem_fan,mem_fan]
  constructor
  · rintro ⟨j,hj,hxy⟩
    refine ⟨(σ b).symm j,mem_image_of_mem _ hj,?_⟩
    have hh := (hm j).trans hxy
    exact Prod.ext ((assign σ).injective (congrArg Prod.fst hh))
      ((assign σ).injective (congrArg Prod.snd hh))
  · rintro ⟨i,hi,hxy⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j,hj,(hm j).symm.trans (congrArg (Prod.map (assign σ) (assign σ)) hxy)⟩

#print axioms wordSlots_injective
#print axioms fan_pullback
end
end KiwiLean.P6b.Exact
