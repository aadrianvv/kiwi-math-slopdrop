module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerTropicalFubini

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

theorem euler_left_closed_right_open {I : Type*} [Fintype I] (P : I→OpenLinePiece) (c : I→ℚ)
    (a b : ℝ) (ab : a < b)
    (H : ∀ t,∑ i,c i*indicator (P i).carrier t=indicator (Ico a b) t) :
    ∑ i,c i*(P i).euler=0 := by
  let Q : I⊕Bool→OpenLinePiece := Sum.elim P (fun z=>if z then .point a else .interval a b ab)
  let d : I⊕Bool→ℚ := Sum.elim c (fun _=>-1)
  have V (t : ℝ) : ∑ i,d i*indicator (Q i).carrier t = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Q,d,Sum.elim_inl,Sum.elim_inr,H]
    by_cases h : t=a
    · subst t
      simp [OpenLinePiece.carrier,indicator,ab]
    · have h' : (t∈Ico a b) ↔ t∈Ioo a b := by
        simp only [mem_Ico,mem_Ioo]
        exact and_congr_left' ⟨fun x=>lt_of_le_of_ne x (fun e=>h e.symm),le_of_lt⟩
      simp [OpenLinePiece.carrier,indicator,h,h']
  have K := open_line_euler_relation Q d V
  rw [Fintype.sum_sum_type] at K
  simpa [Q,d,Fintype.sum_bool,OpenLinePiece.euler] using K

theorem left_closed_fibers_euler_zero {n : ℕ} {I : Type*} [Fintype I] (P : I→EulerChart (n+1))
    (hne : ∀ i,(P i).carrier.Nonempty) (c : I→ℚ) {S : Set (XSpace (n+1))}
    (HS : ∀ y : XSpace n, {t : ℝ | Fin.cons t y∈S}=∅ ∨
      ∃ a b, a < b ∧ {t : ℝ | Fin.cons t y∈S}=Ico a b)
    (H : ∀ x,∑ i,c i*indicator (P i).carrier x=indicator S x) :
    ∑ i,c i*(-1:ℚ)^(P i).dim=0 := by
  let s (i : I) : ℚ := if axisZero n∈(P i).direction then -1 else 1
  have Htail (y : XSpace n) :
      ∑ i,(c i*s i)*indicator (P i).project.carrier y=0 := by
    choose Q hQ he using fun i=>finite_open_chart_fiber (P i) y
    have V (t : ℝ) : ∑ i,c i*indicator (Q i).carrier t = indicator S (Fin.cons t y) := by
      simpa only [hQ,eulerFiber,indicator,mem_ofPred_eq] using H (Fin.cons t y)
    have W : ∑ i,c i*(Q i).euler=0 := by
      rcases HS y with h|⟨a,b,hab,h⟩
      · apply open_line_euler_relation Q c
        intro t
        rw [V,indicator,ite_eq_right]
        intro ht
        have G : t∈{u : ℝ | Fin.cons u y∈S} := ht
        rw [h] at G
        exact G
      · apply euler_left_closed_right_open Q c a b hab
        intro t
        rw [V,indicator,indicator]
        have G : Fin.cons t y∈S ↔ t∈Ico a b := by rw [←h]; rfl
        by_cases ht : t∈Ico a b <;> simp [G,ht]
    simpa only [he,←mul_assoc] using W
  have hn' (i : I) : (P i).project.carrier.Nonempty := by
    obtain ⟨x,hx⟩ := hne i
    rw [project_carrier]
    exact ⟨_,x,hx,rfl⟩
  have C := open_chart_euler_relation n (fun i=>(P i).project) hn' _ Htail
  convert C using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [dim_project,pow_add]
  by_cases hz : axisZero n∈(P i).direction <;> simp [s,hz]

#print axioms left_closed_fibers_euler_zero
end KiwiLean.Speyer.Structure.Cells
