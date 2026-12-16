import KiwiLean.R412.StubDiagram
import KiwiLean.R412.FoldedStub

/-!
# R412: a canonical rescaled target with private stubs

Here the folded target is constructed, not assumed. The only
inputs are the old side lengths, the chosen short set, the size
cap and connectivity of the original finite nontrivial diagram.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

def shortPrice (w : E → ℝ) (D : Finset E) (h : ℕ) (e : E) :=
  (if e ∈ D then w e / 2 else w e)/((h:ℝ)+1)

theorem shortPrice_pos {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (D : Finset E) (h : ℕ) (e : E) : 0 < shortPrice w D h e := by
  have := hw e
  unfold shortPrice
  split <;> positivity

def deleted (H : Diagram V E) (w : E → ℝ) (S : Finset E) := S \ H.priced w S

abbrev StubSpace (H : Diagram V E) (w : E → ℝ) (S : Finset E) (h : ℕ) :=
  IntervalPoints (V ⊕ ↥(H.deleted w S)) (shortPrice w (H.deleted w S) h)

variable {H : Diagram V E} {w : E → ℝ} {S : Finset E} {h : ℕ}

theorem Whole.target [Fintype E] [Nonempty E] (hc : H.Whole) (hw : ∀ e, 0 < w e)
    (hs : S.card ≤ h) :
    ∃ _m : MetricSpace (H.StubSpace w S h),
      ∃ T : Host (H.StubSpace w S h) E, ∃ p : V ⊕ ↥(H.deleted w S) → H.StubSpace w S h,
        (H.stub (H.deleted w S)).Intrinsic T p ∧ H.Fold w S h T (fun x => p (.inl x)) := by
  let D := H.deleted w S
  let A := (H.stub D).glued _ (hc.stub w S) (shortPrice_pos hw D h)
  let _ := A.metric
  have hi := A.intrinsic
  refine ⟨A.metric,A.chart,_,hi,hw,hs,hi.start,?_,fun _ => rfl⟩
  intro e he
  have hn := hi.finish e
  rw [H.stub_old D he] at hn
  exact hn

end Diagram
end KiwiLean.R412.Routing
