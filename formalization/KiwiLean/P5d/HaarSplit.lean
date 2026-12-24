import Mathlib

/-! Even and odd sample indices give a measure-preserving split
of any finite iid vector of dyadic length. -/
namespace KiwiLean.P5d.Haar
open MeasureTheory
noncomputable section

abbrev Idx (m : ℕ) := Fin (2^m)
abbrev Row (m : ℕ) (E : Type) := Idx m → E

variable {m : ℕ} {E : Type} [MeasurableSpace E]

theorem level_succ (m : ℕ) : (2:ℕ)^(m+1) = 2*2^m := by rw [pow_succ,Nat.mul_comm]

def even (i : Idx m) : Idx (m+1) :=
  ⟨2*i.val,by rw [level_succ]; have := i.isLt; omega⟩

def odd (i : Idx m) : Idx (m+1) :=
  ⟨2*i.val+1,by rw [level_succ]; have := i.isLt; omega⟩

def parent (i : Idx (m+1)) : Idx m :=
  ⟨i.val/2,by have := i.isLt.trans_eq (level_succ m); omega⟩

theorem parity (i : Idx (m+1)) : i = even (parent i) ∨ i = odd (parent i) := by
  by_cases he : i.val = 2 * (i.val / 2)
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Fin.ext (show i.val = 2*(i.val/2)+1 by omega))

def pair (m : ℕ) : Idx m ⊕ Idx m ≃ Idx (m+1) :=
  Equiv.ofBijective (Sum.elim even odd) (by
    constructor
    · rintro (i|i) (j|j) h
      all_goals
        have hh := congrArg (fun z : Idx (m+1) ↦ z.val) h
        simp only [Sum.elim_inl,Sum.elim_inr,even,odd] at hh
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    · intro i
      rcases parity i with h|h
      · exact ⟨Sum.inl (parent i),h.symm⟩
      · exact ⟨Sum.inr (parent i),h.symm⟩)

def split (m : ℕ) (E : Type) [MeasurableSpace E] :
    Row (m+1) E ≃ᵐ Row m E × Row m E :=
  (MeasurableEquiv.arrowCongr' (pair m).symm (MeasurableEquiv.refl E)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx m ⊕ Idx m ↦ E))

theorem split_left (v : Row (m+1) E) (i : Idx m) :
    (split m E v).1 i = v (even i) := rfl

theorem split_right (v : Row (m+1) E) (i : Idx m) :
    (split m E v).2 i = v (odd i) := rfl

theorem join_even (v : Row m E × Row m E) (i : Idx m) :
    (split m E).symm v (even i) = v.1 i := by
  exact congrArg (fun z : Row m E × Row m E ↦ z.1 i) ((split m E).apply_symm_apply v)

theorem join_odd (v : Row m E × Row m E) (i : Idx m) :
    (split m E).symm v (odd i) = v.2 i := by
  exact congrArg (fun z : Row m E × Row m E ↦ z.2 i) ((split m E).apply_symm_apply v)

def iid (m : ℕ) (μ : Measure E) := Measure.pi (fun _ : Idx m ↦ μ)

instance {μ : Measure E} [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid m μ) := by
  unfold iid
  infer_instance

theorem split_preserving (m : ℕ) (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (split m E) (iid (m+1) μ) ((iid m μ).prod (iid m μ)) := by
  have ha := measurePreserving_arrowCongr'
    (fun _ : Idx (m+1) ↦ μ) (fun _ : Idx m ⊕ Idx m ↦ μ)
    (pair m).symm (MeasurableEquiv.refl E) (fun _ ↦ MeasurePreserving.id μ)
  have hb := measurePreserving_sumPiEquivProdPi
    (X := fun _ : Idx m ⊕ Idx m ↦ E) (fun _ ↦ μ)
  exact hb.comp ha

#print axioms split_preserving
end
end KiwiLean.P5d.Haar
