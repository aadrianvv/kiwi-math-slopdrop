import KiwiLean.R404.Dec25CorridorCCKMatching

/-! A coordinate-wise limit of the actual CCK padded finite enumerations
determines a bijective matching, uniformly over *all* microscopic
counts. Only the limiting length needs a tail cutoff. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology
variable {E:Type*} [MetricSpace E]
abbrev Bag := Compacts (NonemptyCompacts E)

structure FiniteListing (A:Bag (E:=E)) where
  length:ℕ
  enum:Fin length≃↥A

def FiniteListing.padded {A:Bag (E:=E)}(a:FiniteListing A)(pad:NonemptyCompacts E)(j:ℕ):NonemptyCompacts E:=
  if h:j<a.length then (a.enum ⟨j,h⟩).val else pad

theorem matching_of_initial_window {A B:Bag (E:=E)}(a:FiniteListing A)(b:FiniteListing B)
    (pad:NonemptyCompacts E){M:ℕ}{r c:ℝ}(length:b.length≤M)
    (isolA:∀x∈A,c≤dist x pad)(isolB:∀x∈B,c≤dist x pad)
    (close:∀j≤M,dist (a.padded pad j) (b.padded pad j)<min r c):matched A B r:=by
  have same:a.length=b.length:=by
    rcases lt_trichotomy a.length b.length with h|h|h
    · have bad:=close a.length (h.le.trans length)
      simp only [FiniteListing.padded,lt_self_iff_false,dite_false,h,dite_true] at bad
      rw [dist_comm] at bad
      exact False.elim ((isolB _ (b.enum ⟨a.length,h⟩).property).not_gt (bad.trans_le (min_le_right ..)))
    · exact h
    · have bad:=close b.length length
      simp only [FiniteListing.padded,lt_self_iff_false,dite_false,h,dite_true] at bad
      exact False.elim ((isolA _ (a.enum ⟨b.length,h⟩).property).not_gt (bad.trans_le (min_le_right ..)))
  let e:=a.enum.symm.trans ((finCongr same).trans b.enum)
  refine ⟨e,?_⟩
  intro x
  let i:=a.enum.symm x
  have hi:i.val<a.length:=i.isLt
  have hj:i.val<b.length:=by simpa only [←same] using hi
  have bound:=close i.val (hj.le.trans length)
  simp only [FiniteListing.padded,hi,hj,dite_true] at bound
  have eq:a.enum ⟨i.val,hi⟩=x:=a.enum.apply_symm_apply x
  rw [eq] at bound
  exact bound.trans_le (min_le_left ..)

#print axioms matching_of_initial_window
end KiwiLean.R404.GPSRoom
end
