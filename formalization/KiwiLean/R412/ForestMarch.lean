import KiwiLean.R412.JoinMarch

/-!
# R412: the forest connector and the round-trip clock

The disjoint-visit proof charges each edge once. The folded edge
itself has one additional reverse passage on the same interval.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace March

variable {T : Host Y E} {x y z : Y} {a b : ℝ} {S R : Finset E}

theorem RunsOn.disjoint {P : March T x y a} {Q : March T y z b}
    (hp : P.RunsOn S) (hq : Q.RunsOn R) (hd : Disjoint S R) :
    Disjoint P.pieces Q.pieces := disjoint_left.mpr fun i hi hj =>
  disjoint_left.mp hd (hp i hi) (hq i hj)

theorem RunsOn.join {P : March T x y a} {Q : March T y z b}
    (hp : P.RunsOn S) (hq : Q.RunsOn R) (hd : Disjoint S R) :
    (P.join Q (hp.disjoint hq hd)).RunsOn (S ∪ R) := by
  intro i hi
  exact mem_union.mpr ((mem_union.mp hi).imp (hp i) (hq i))

theorem direct_support (e : E) (h : 0 ≤ T.length e) : (direct e h).RunsOn {e} := by
  simp [RunsOn,direct]

theorem back_support (e : E) (h : 0 ≤ T.length e) : (back e h).RunsOn {e} := by
  simp [RunsOn,back]

theorem stub (e : E) (h : 0 ≤ T.length e) :
    ∃ P : March T (T.atPos e 0) (T.atPos e 0) (T.length e + T.length e),
      P.RunsOn {e} ∧ P.Onto e := by
  have hd : Disjoint (direct e h).pieces (back e h).pieces := by simp [direct,back]
  refine ⟨_,?_,join_onto _ (back e h) hd (direct_onto e h)⟩
  intro i hi
  exact (mem_union.mp hi).elim (direct_support e h i) (back_support e h i)

end March

theorem Diagram.Visits.march {H : Diagram V E} {x y : V} {A : Finset E} (h : H.Visits A x y)
    (T : Host Y E) (p : V → Y)
    (hs : ∀ e ∈ A, 0 ≤ T.length e ∧ T.atPos e 0 = p (H.src e) ∧
      T.atPos e (T.length e) = p (H.dst e)) :
    ∃ J : March T (p x) (p y) (∑ e ∈ A, T.length e), J.RunsOn A := by
  induction h with
  | stay x =>
    rw [sum_empty]
    exact ⟨March.stay T (p x),by simp [March.RunsOn,March.stay]⟩
  | forward e =>
    obtain ⟨he,h₁,h₂⟩ := hs e (mem_singleton_self _)
    rw [sum_singleton,← h₁,← h₂]
    exact ⟨_,March.direct_support e he⟩
  | backward e =>
    obtain ⟨he,h₁,h₂⟩ := hs e (mem_singleton_self _)
    rw [sum_singleton,← h₁,← h₂]
    exact ⟨_,March.back_support e he⟩
  | join _ _ hd ih ih' =>
    obtain ⟨P,hP⟩ := ih (fun e he => hs e (mem_union_left _ he))
    obtain ⟨Q,hQ⟩ := ih' (fun e he => hs e (mem_union_right _ he))
    rw [sum_union hd]
    exact ⟨_,hP.join hQ hd⟩

end KiwiLean.R412.Routing
