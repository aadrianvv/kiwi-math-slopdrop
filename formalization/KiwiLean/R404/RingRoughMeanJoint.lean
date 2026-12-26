import KiwiLean.R404.RingRoughMeanStable

/-! The full same-field joint law inherits slow decrease by a
union bound, even for overlapping rectangles and both colors in
the same intersection. The ordinary probability limit follows. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {E F : Signal}

theorem Steady.neg (ok : Steady E) : Steady (fun n => (E n)ᶜ) := by
  have eq (m n) : errors (E m)ᶜ (E n)ᶜ = errors (E m) (E n) := by
    unfold errors
    tauto_set
  simpa only [Steady,eq] using ok

theorem Steady.both (a : Steady E) (b : Steady F) :
    Steady (fun n => E n ∩ F n) := by
  intro ε ep
  obtain ⟨A,u⟩ := a _ (half_pos ep)
  obtain ⟨B,v⟩ := b _ (half_pos ep)
  refine ⟨A+B,?_⟩
  intro n hn t ht
  have x := u n (by omega) t ((Nat.mul_le_mul_left t (by omega : A ≤ A+B)).trans ht)
  have y := v n (by omega) t ((Nat.mul_le_mul_left t (by omega : B ≤ A+B)).trans ht)
  have sub : errors (E n ∩ F n) (E (n+t) ∩ F (n+t)) ⊆
      errors (E n) (E (n+t)) ∪ errors (F n) (F (n+t)) := by unfold errors;tauto_set
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    ((add_le_add x y).trans_eq (add_halves ε))

theorem Steady.slow (a : Steady E) : Slow (fun n => mass (E n)) := by
  intro ε ep
  obtain ⟨K,ok⟩ := a ε ep
  refine ⟨K,?_⟩
  intro n hn t ht
  have sub : E n ⊆ E (n+t) ∪ errors (E n) (E (n+t)) := by unfold errors;tauto_set
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    (add_le_add le_rfl (ok n hn t ht))

theorem Averaged.steady (avg : Averaged) (mem : E ∈ segments) : Steady E := by
  obtain ⟨D,P,Q,b,d,p,q,u,v,off,rfl⟩ := mem
  have h : Geometry D P Q := ⟨d,p,q,u,v,off⟩
  obtain ⟨_,lim⟩ := avg.marginal h b
  have ok := h.steady lim
  unfold event signed
  split
  · exact ok
  exact ok.neg

theorem Averaged.joint (avg : Averaged) (F : Finset Signal) (sub : ∀ E ∈ F, E ∈ segments) :
    Steady (common F) := by
  induction F using Finset.induction_on with
  | empty =>
    intro ε ep
    refine ⟨0,?_⟩
    intro n _ t _
    simpa [common,mass,errors] using ep.le
  | @insert E F _ ih =>
    rw [Finset.forall_mem_insert] at sub
    have eq : common (insert E F) = fun n => E n ∩ common F n := by ext; simp [common]
    rw [eq]
    exact (avg.steady sub.1).both (ih sub.2)

theorem Averaged.prices (avg : Averaged) : SegmentPrices := by
  intro F sub
  obtain ⟨v,h⟩ := avg F sub
  exact ⟨v,(avg.joint F sub).slow.limit h⟩

#print axioms Averaged.prices
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
