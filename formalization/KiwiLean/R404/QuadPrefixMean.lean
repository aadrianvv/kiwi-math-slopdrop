import KiwiLean.R404.QuadPrefix

/-! Only one-dimensional means are needed on this family,
even for simultaneous tests on the same field with different
domains and terminal pairs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

variable {w : ℕ} {b : ℤ}

theorem finite_common (low : -(3*(w:ℤ)) ≤ b) (F : Finset Signal)
    (sub : ∀ E ∈ F, E ∈ tests w b) (non : F.Nonempty) : common F ∈ tests w b := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty non).elim
  | @insert E F _ ih =>
    have first := sub E (Finset.mem_insert_self _ _)
    by_cases ne : F.Nonempty
    · have eq : common (insert E F) = fun n => E n ∩ common F n := by ext;simp [common]
      rw [eq]
      exact closed low first (ih (fun _ m => sub _ (Finset.mem_insert_of_mem m)) ne)
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    rw [show common (insert E ∅) = E by ext;simp [common]]
    exact first

theorem single_limit (wp : 0 < w) {E : Signal} (mem : E ∈ tests w b)
    (avg : ∃ v, Mean (fun n => mass (E n)) v) :
    ∃ v, Tendsto (fun n => mass (E n)) atTop (𝓝 v) := by
  obtain ⟨v,h⟩ := avg
  obtain ⟨u,l,r,top,bl,lh,br,rh,rfl⟩ := mem
  have g : Geometry (box w b u) (west w b l) (east w b r) := by
    refine ⟨?_,?_,?_,Or.inl ⟨rfl,bl⟩,Or.inl ⟨rfl,br⟩,disjoint_left.mpr ?_⟩
    · exact ⟨by dsimp [box];omega,bl.trans_le lh⟩
    · exact ⟨le_rfl,by dsimp [west,box];omega,le_rfl,lh⟩
    · exact ⟨by dsimp [east,box];omega,le_rfl,le_rfl,rh⟩
    intro x a c
    simp only [west,east,Rect.sites,Set.mem_ofPred_eq] at a c
    omega
  exact ⟨v,(g.slow true).limit h⟩

theorem joint_iff (wp : 0 < w) (low : -(3*(w:ℤ)) ≤ b) :
    PositivePrices (tests w b) ↔
      ∀ E ∈ tests w b, ∃ v, Mean (fun n => mass (E n)) v := by
  constructor
  · intro pay E he
    obtain ⟨v,t⟩ := pay {E} (by simpa using he)
    rw [show common {E} = E by ext;simp [common]] at t
    exact ⟨v,t.cesaro.congr fun n => by rw [div_eq_inv_mul,total];rfl⟩
  intro single F sub
  by_cases ne : F.Nonempty
  · have m := finite_common low F sub ne
    exact single_limit wp m (single _ m)
  have eq (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [eq]
  exact ⟨_,tendsto_const_nhds⟩

#print axioms joint_iff

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
