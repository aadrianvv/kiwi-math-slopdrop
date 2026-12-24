import KiwiLean.P6b.ExactTouched

/-! Select two disjoint oriented inversions before performing any label
assignment, and enumerate all remaining touched positions separately. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6b.ExactWordInversion Finset
open scoped Classical
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

def WordInv (w : Interleaving m n) (x y : Blocks m) : Prop :=
  x.1 < y.1 ∧ sorted w.property y < sorted w.property x

def WordIncident (w : Interleaving m n) : Prop :=
  ∀ x y z t, Edge (wide (sorted w.property)) x y →
    Edge (wide (sorted w.property)) z t → x = z ∨ x = t ∨ y = z ∨ y = t

theorem WordInv.touched {w : Interleaving m n} {x y : Blocks m} (h : WordInv w x y) :
    x ∈ touchedBlocks w ∧ y ∈ touchedBlocks w := by
  have hh := (wide_inv (sorted w.property) x y).mpr h
  exact ⟨(mem_touchedBlocks ..).mpr (Or.inr ⟨_,hh⟩),
    (mem_touchedBlocks ..).mpr (Or.inl ⟨_,hh⟩)⟩

theorem nonstar_edges (w : Interleaving m n) (h : ¬WordIncident w) :
    ∃ a b c d : Blocks m, WordInv w a b ∧ WordInv w c d ∧ EdgeDisjoint (a,b) (c,d) := by
  unfold WordIncident at h
  push Not at h
  obtain ⟨a,b,c,d,hab,hcd,hac,had,hbc,hbd⟩ := h
  let r := (zeroSlots m).symm
  have hinv (x y) (hx : Inv (wide (sorted w.property)) x y) : WordInv w (r x) (r y) :=
    ⟨Fin.lt_def.mpr hx.1,hx.2⟩
  have ha := r.injective.ne hac
  have hb := r.injective.ne had
  have hc := r.injective.ne hbc
  have hd := r.injective.ne hbd
  rcases hab with hab|hab <;> rcases hcd with hcd|hcd
  · exact ⟨_,_,_,_,hinv _ _ hab,hinv _ _ hcd,ha,hb,hc,hd⟩
  · exact ⟨_,_,_,_,hinv _ _ hab,hinv _ _ hcd,hb,ha,hd,hc⟩
  · exact ⟨_,_,_,_,hinv _ _ hab,hinv _ _ hcd,hc,hd,ha,hb⟩
  · exact ⟨_,_,_,_,hinv _ _ hab,hinv _ _ hcd,hd,hc,hb,ha⟩

private theorem first_four {α : Type} [Fintype α] {v : ℕ} (h : Fintype.card α = v)
    (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ v ∧ ∃ f : Fin 4 ⊕ Fin (v - 4) ≃ α,
      f (.inl 0) = a ∧ f (.inl 1) = b ∧ f (.inl 2) = c ∧ f (.inl 3) = d := by
  let g : Fin 4 → α := ![a,b,c,d]
  have hg : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g,hab,hac,had,hbc,hbd,hcd,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hl := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,h] at hl
  have hh : Fintype.card (Set.range g) = 4 := by
    rw [← Fintype.card_congr (Equiv.ofInjective g hg),Fintype.card_fin]
  have hr : Fintype.card ↥(Set.range g)ᶜ = v - 4 := by
    rw [Fintype.card_compl_set,h,hh]
  let e := (Equiv.sumCongr (Equiv.ofInjective g hg)
    (Fintype.equivFinOfCardEq hr).symm).trans (Equiv.Set.sumCompl (Set.range g))
  exact ⟨hl,e,rfl,rfl,rfl,rfl⟩

theorem nonstar_witness (w : Interleaving m n) (h : ¬WordIncident w) :
    4 ≤ touchedCount w ∧ ∃ f : Fin 4 ⊕ Fin (touchedCount w - 4) ≃ ↥(touchedBlocks w),
      WordInv w (f (.inl 0)).val (f (.inl 1)).val ∧
      WordInv w (f (.inl 2)).val (f (.inl 3)).val := by
  obtain ⟨a,b,c,d,h₁,h₂,hac,had,hbc,hbd⟩ := nonstar_edges w h
  have hab : a ≠ b := fun he ↦ h₁.1.ne (congrArg Sigma.fst he)
  have hcd : c ≠ d := fun he ↦ h₂.1.ne (congrArg Sigma.fst he)
  have hc : Fintype.card ↥(touchedBlocks w) = touchedCount w := by
    rw [Fintype.card_coe,touchedBlocks_card]
  obtain ⟨hl,f,fa,fb,fc,fd⟩ := first_four hc
    ⟨a,h₁.touched.1⟩ ⟨b,h₁.touched.2⟩ ⟨c,h₂.touched.1⟩ ⟨d,h₂.touched.2⟩
    (fun e ↦ hab (congrArg Subtype.val e)) (fun e ↦ hac (congrArg Subtype.val e))
    (fun e ↦ had (congrArg Subtype.val e)) (fun e ↦ hbc (congrArg Subtype.val e))
    (fun e ↦ hbd (congrArg Subtype.val e)) (fun e ↦ hcd (congrArg Subtype.val e))
  refine ⟨hl,f,?_⟩
  rw [fa,fb,fc,fd]
  exact ⟨h₁,h₂⟩

#print axioms nonstar_edges
#print axioms nonstar_witness
end
end KiwiLean.P6b.Exact
