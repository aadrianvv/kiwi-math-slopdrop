import KiwiLean.R412.AxisRows
import KiwiLean.R412.ShortRows

/-!
# R412: the rational directional metric block

Besides the ordinary pseudometric rows, test exactly the specified
paired edges, forced zero distances and two order inequalities
for every observed triple. No comparison to an individual base
distance is imposed.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Tests

abbrev OrderIndex (X : Type*) :=
  MetricIndex X ⊕ (X × X) ⊕ (X × X) ⊕ (X × X × X) ⊕ (X × X × X)

variable {X : Type*} {m n b : ℕ} {D : ℝ} (R : Ruler X n D) (f : X → X → Fin m)

def orderMatrix (s : ℚ) : Tests (OrderIndex X) m :=
  merge (metric f) (merge (edges R.paired f s)
    (merge (fun t => guard (R.tied t.1 t.2) ⟨[f t.1 t.2],[],0⟩)
      (merge (fun t => guard (R.before t.1 t.2.1 ∧ R.before t.2.1 t.2.2)
        ⟨[f t.1 t.2.1],[f t.1 t.2.2],0⟩)
        (fun t => guard (R.before t.1 t.2.1 ∧ R.before t.2.1 t.2.2)
          ⟨[f t.2.1 t.2.2],[f t.1 t.2.2],0⟩))))

theorem holds_orderMatrix (s : ℚ) (w : Fin m → ℝ) :
    (orderMatrix R f s).Holds w ↔ R.DistRows (fun x y => w (f x y)) s := by
  rw [orderMatrix,holds_merge,holds_metric,holds_merge,holds_edges,holds_merge,holds_merge]
  simp only [Holds,Prod.forall,valid_guard]
  simp [SparseRow.valid,cost,-one_div]
  constructor
  · rintro ⟨⟨h,hc⟩,he,hz,h₁,h₂⟩
    exact ⟨h,hc,he,fun x y ht => le_antisymm (hz x y ht) (h.nn x y),
      fun x y z hl hr => max_le (h₁ x y z hl hr) (h₂ x y z hl hr)⟩
  · intro h
    exact ⟨⟨h.metric,h.cap⟩,h.edge,fun x y ht => (h.zero x y ht).le,
      fun x y z hl hr => (max_le_iff.mp (h.ordered x y z hl hr)).1,
      fun x y z hl hr => (max_le_iff.mp (h.ordered x y z hl hr)).2⟩

theorem short_orderMatrix {s : ℚ} (hs : Short b s) (hb : 4 ≤ 2^b) :
    (orderMatrix R f s).ShortRows b := by
  rw [orderMatrix]
  apply ShortRows.merge (short_metric _ (by omega))
  apply ShortRows.merge (short_edges _ _ hs)
  apply ShortRows.merge
  · intro j
    apply short_guard
    exact ⟨one_le_pow₀ (by norm_num),Short.zero⟩
  · apply ShortRows.merge <;> intro j <;> apply short_guard <;>
      exact ⟨show 2 ≤ 2^b by omega,Short.zero⟩

end KiwiLean.R412.Adaptive.Tests
