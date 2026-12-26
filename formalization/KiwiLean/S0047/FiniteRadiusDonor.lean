import KiwiLean.S0047.FiniteRouteCatalogue
import KiwiLean.S0047.FiniteSixBoundary

/-! The three alternate radius witnesses can be omitted from the donor
pool. Both the strip table and the rectangle catalogue remain usable. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000

def Eligible (i : Fin 55) : Prop :=
  Active i ∧ i.val+10 ≠ 57 ∧ i.val+10 ≠ 59 ∧ i.val+10 ≠ 63

instance (i : Fin 55) : Decidable (Eligible i) := by unfold Eligible;infer_instance

theorem strip_eligible : ∀ s, Eligible (stripDonor s) := by decide +kernel

theorem rect_eligible : ∀ w ∈ rectangles, Eligible w.donor := by decide +kernel

def Transfer (i j : Fin 55) (τ : YoungDiagram) : Prop :=
  DonorShift i j τ ∨ ∃ w, τ = columnShape w ∧ Route j (finiteSourceRows i) w

def HasTransfer (i : Fin 55) (μ : YoungDiagram) : Prop :=
  ∃ (j : Fin 55) (τ : YoungDiagram), 5 ≤ j.val ∧ j.val < i.val ∧ Eligible j ∧
    Transfer i j τ ∧ Removable τ μ

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem transfer_law {i j : Fin 55} {τ : YoungDiagram} (H : Transfer i j τ) :
    j.val+10+τ.card = i.val+10 ∧
    ∀ {ν : YoungDiagram}, Both (finiteSource j) ν → Both (finiteSource i) (hAdd τ ν) := by
  rcases H with S|⟨w,rfl,sz,step⟩
  · exact ⟨donor_shift_size S,fun H => donor_shift_both S H⟩
  rw [source_as_rows,finiteSource_card] at sz
  rw [source_as_rows] at step
  exact ⟨sz.symm,step⟩

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem transfer_of_eligible {i : Fin 55}
    (prior : ∀ j : Fin 55, 5 ≤ j.val → j.val < i.val → Eligible j → Solved j)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (H : HasTransfer i μ) : Both (finiteSource i) μ := by
  obtain ⟨j,lowShape,lo,earlier,active,T,fit,width,tail⟩ := H
  obtain ⟨sz,step⟩ := transfer_law T
  obtain ⟨ν,E,_⟩ := gap_split fit
  have size : ν.card = j.val+10 := by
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
  have P := (prior j lo earlier active a).double_required ν r req
  rw [←E]
  apply step
  intro q
  exact Occurs.from_one a r (by cases q <;> first | exact P.1 | exact P.2)

theorem no_early_transfer {i : Fin 55} {μ : YoungDiagram}
    (h : ¬ HasTransfer i μ) (early : i.val ≤ 47) : ¬ HasShift i μ ∧ ¬ HasRoute i μ := by
  constructor
  · rintro ⟨j,τ,lo,lt,active,S,R⟩
    exact h ⟨j,τ,lo,lt,⟨active,by omega,by omega,by omega⟩,Or.inl S,R⟩
  rintro ⟨w,⟨j,lo,lt,active,S⟩,R⟩
  exact h ⟨j,_,lo,lt,⟨active,by omega,by omega,by omega⟩,Or.inr ⟨w,rfl,S⟩,R⟩

theorem no_route_catalogue {i : Fin 55} {μ : YoungDiagram}
    (h : ¬ HasTransfer i μ) : AvoidsRoutes i μ := by
  by_cases early : i.val ≤ 47
  · exact avoids_of_no_route (no_early_transfer h early).2
  have bound : ∀ t ∈ routeCatalogue, t.1.val ≤ 47 := by decide +kernel
  intro W mem
  exact (early (bound (i,W) mem)).elim

theorem no_rectangle_catalogue {i : Fin 55} {μ : YoungDiagram}
    (h : ¬ HasTransfer i μ) : AvoidsRectangles i μ := by
  intro w hw E fit
  subst i
  apply h
  obtain ⟨lo,hi,_,turn,perm,C,D⟩ := rectangles_valid w hw
  refine ⟨w.donor,rect w.height (w.a+w.b),lo,hi,rect_eligible w hw,Or.inl ?_,?_⟩
  · refine ⟨w.left,w.right,w.mid,_,_,turn,perm,single_rectangle C,single_rectangle D,?_⟩
    apply eq_of_rows
    intro i
    simp only [hAdd_row,rect_row]
    split <;> omega
  obtain ⟨gap,width,tail⟩ := fit
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H := μ.rowLen_anti i (i+1) (by omega)
    rw [rect_col] at hi
    rw [rect_row,rect_row]
    by_cases h : i+1 = w.height
    · rw [←h,Nat.add_sub_cancel] at gap
      rw [←h]
      split_ifs <;> omega
    split_ifs <;> omega
  · rw [rect_row]
    split <;> omega
  rw [rect_row,rect_row]
  split_ifs <;> omega

#print axioms transfer_of_eligible
#print axioms no_rectangle_catalogue
#print axioms no_route_catalogue
end
end KiwiLean.S0047.FiniteCore
