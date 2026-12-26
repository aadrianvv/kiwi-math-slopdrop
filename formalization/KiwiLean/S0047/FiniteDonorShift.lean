import KiwiLean.S0047.FiniteAtlasRemaining
import KiwiLean.S0047.FinitePacketCone

/-! A donor can restore two arbitrary ordinary packets on opposite
sides of a source transpose. Only the donor must have both signs.
The target can have any height. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def Prior (i : Fin 55) : Prop :=
  ∀ j : Fin 55, 5 ≤ j.val → j.val < i.val → Active j → Solved j

def DonorShift (i j : Fin 55) (τ : YoungDiagram) : Prop :=
  ∃ (c d mid : List ℕ) (σ ρ : YoungDiagram),
    ConjugateTable (finiteSourceRows j++c) mid ∧
    (mid++d).Perm (finiteSourceRows i) ∧
    SomeSign (rowsShape c) σ ∧ SomeSign (rowsShape d) ρ ∧ hAdd σ ρ = τ

def Removable (τ μ : YoungDiagram) : Prop :=
  GapFits τ μ ∧ τ.rowLen 0+2 ≤ μ.rowLen 0 ∧
    (τ.rowLen 2 < μ.rowLen 2 ∨ τ.rowLen 1+3 ≤ μ.rowLen 1)

def HasShift (i : Fin 55) (μ : YoungDiagram) : Prop :=
  ∃ (j : Fin 55) (τ : YoungDiagram), 5 ≤ j.val ∧ j.val < i.val ∧ Active j ∧
    DonorShift i j τ ∧ Removable τ μ

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem donor_shift_both {i j : Fin 55} {τ ν : YoungDiagram}
    (step : DonorShift i j τ) (A : Both (finiteSource j) ν) :
    Both (finiteSource i) (hAdd τ ν) := by
  obtain ⟨c,d,mid,σ,ρ,turn,perm,C,D,rfl⟩ := step
  rw [←source_as_rows] at A
  have B := A.vertical C
  rw [←rowsShape_append] at B
  have E : Both (rowsShape mid) (hAdd ν σ) := by
    intro q
    rw [←source_turn turn]
    exact (B q).source_transpose
  have H := E.vertical D
  have R : hAdd (hAdd ν σ) ρ = hAdd (hAdd σ ρ) ν := by
    apply eq_of_rows
    intro k
    simp only [hAdd_row]
    omega
  rwa [←rowsShape_append,rowsShape_perm perm,source_as_rows,R] at H

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem donor_shift_size {i j : Fin 55} {τ : YoungDiagram} (step : DonorShift i j τ) :
    j.val+10+τ.card = i.val+10 := by
  obtain ⟨c,d,mid,σ,ρ,turn,perm,⟨_,C⟩,⟨_,D⟩,rfl⟩ := step
  have S : vAdd (rowsShape mid) (rowsShape d) = finiteSource i := by
    rw [←rowsShape_append,rowsShape_perm perm,source_as_rows]
  have H := congrArg YoungDiagram.card S
  rw [vAdd_card,←source_turn turn,card_transpose,rowsShape_append,vAdd_card,
    source_as_rows,finiteSource_card,finiteSource_card,C.1,D.1] at H
  rw [hAdd_card]
  omega

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem shifted_of_prior {i : Fin 55} (prior : Prior i) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (H : HasShift i μ) : Both (finiteSource i) μ := by
  obtain ⟨j,τ,low,earlier,active,step,fit,width,tail⟩ := H
  obtain ⟨ν,E,_⟩ := gap_split fit
  have size : ν.card = j.val+10 := by
    have X := donor_shift_size step
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [←E,hAdd_card] at Y
    omega
  have req : ExteriorRequired ν := by
    rw [←E,hAdd_row] at width
    simp only [←E,hAdd_row] at tail
    have height : 2 ≤ ν.colLen 0 := by
      by_contra! h
      have := rowLen_zero_of_height_le ν (by omega : ν.colLen 0 ≤ 1)
      have := ν.rowLen_anti 1 2 (by decide)
      omega
    unfold ExteriorRequired
    by_cases h : ν.colLen 0 = 2
    · have := rowLen_zero_of_height_le ν h.le
      omega
    omega
  let a := canonicalTableau _ (finiteSource_card j)
  let r := canonicalTableau ν size
  have P := (prior j low earlier active a).double_required ν r req
  rw [←E]
  apply donor_shift_both step
  intro q
  exact Occurs.from_one a r (by cases q <;> first | exact P.1 | exact P.2)

#print axioms donor_shift_both
#print axioms shifted_of_prior
end
end KiwiLean.S0047.FiniteCore
