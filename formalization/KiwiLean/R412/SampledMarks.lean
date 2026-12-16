import KiwiLean.R412.Survey
import KiwiLean.R412.ForcedPatch

/-!
# R412: the five actual marks and their probes

The large-spread pair forces a one-sided excursion from the
chosen endpoint representative. Mesh first passages give five
samples on the original edge. Their order and the computed
collar signs refer to the very same table of interval positions.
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

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

namespace Readout

variable (R : H.Readout O p F D)

structure Marks (e : E) (J : ℝ) where
  mark : Fin 5 → X
  probe : Fin 5 → X
  large : 10*D ≤ J
  mono : StrictMono (fun i => R.pos (mark i))
  onEdge : ∀ i, R.edge (mark i) = e
  inside : ∀ i, R.pos (mark i) ∈ Set.Ioo 0 (O.length e)
  remote : ∀ i, R.Remote e (mark i) (1000*J)
  apart : ∀ i j, i < j → 1000*J < gd G (mark i) (mark j)
  ahead : ∀ i, R.pos (mark i) < R.pos (probe i) ∧ R.pos (probe i) < O.length e
  gap : ∀ i, 1000*D ≤ gd G (mark i) (probe i) ∧ gd G (mark i) (probe i) < 1010*D

theorem marks {J : ℝ} (hj : 10*D ≤ J)
    (hl : ∃ a ∈ Spread.cloud O F.send e, ∃ b ∈ Spread.cloud O F.send e,
      2*1100000*J < gd G a b) : Nonempty (R.Marks e J) := by
  obtain ⟨a,ha,b,hb,hg⟩ := hl
  have he : ∃ z ∈ Spread.cloud O F.send e, 1100000*J ≤ gd G (R.rep (H.src e)) z := by
    by_cases h : 1100000*J ≤ gd G (R.rep (H.src e)) a
    · exact ⟨_,ha,h⟩
    refine ⟨_,hb,?_⟩
    linarith [gd_tri R.connected a (R.rep (H.src e)) b,gd_sym G a (R.rep (H.src e))]
  obtain ⟨z,hz,h₁⟩ := he
  obtain ⟨N,U,hU⟩ := R.survey hz
  have hN : 1100000*J ≤ gd G (U.mesh.z 0) (U.mesh.z N) := by rw [hU,U.first]; exact h₁
  obtain ⟨k,_,hm,hk,hg,hp⟩ := U.mesh.five_marks R.positive hj hN
  choose j hj' using hp
  have h₀ (i : Fin 5) : R.Remote e (U.mesh.z (k i)) (1000*J) := by
    rw [R.remote_iff,← U.first,← U.right]
    exact (hk i).2.2.2
  rw [U.pos] at hm
  refine ⟨⟨fun i => U.mesh.z (k i),fun i => U.mesh.z (j i),hj,hm,?_,?_,h₀,hg,?_,?_⟩⟩
  · intro i
    apply U.inside _ (hk i).1
    intro u hu
    linarith [h₀ i u hu,R.positive]
  · intro i
    rw [← U.pos,← U.len]
    exact ⟨(hk i).2.1,(hk i).2.2.1⟩
  · intro i
    rw [← U.pos,← U.len]
    exact ⟨(hj' i).2.2.1,(hj' i).2.2.2.1⟩
  exact fun i => (hj' i).2.2.2.2

namespace Marks

variable {R} {J : ℝ} (M : R.Marks e J)

theorem signs (i : Fin 5) {z : X} (hz : gd G (M.mark i) z ≤ 100*D)
    (hf : 10*D < gd G (M.mark i) z) :
    G.dist z (M.probe i) < G.dist (M.mark i) (M.probe i) ↔ R.pos (M.mark i) < R.pos z :=
  R.detect M.large (M.onEdge i) (M.remote i) (M.gap i).1 (M.gap i).2.le (M.ahead i).1 hz hf

theorem open_ball (i : Fin 5) {z : X} (hz : gd G (M.mark i) z ≤ 500*J) :
    R.edge z = e :=
  R.stay (M.onEdge i) (M.remote i) (by linarith [M.large,R.positive]) hz

theorem probe_edge (i : Fin 5) : R.edge (M.probe i) = e :=
  M.open_ball i (by linarith [(M.gap i).2,M.large,R.positive])

theorem foreign {f : E} (N : R.Marks f J) (hef : e ≠ f) (i j : Fin 5) :
    500*J < gd G (M.mark i) (N.mark j) :=
  lt_of_not_ge fun h => hef ((M.open_ball i h).symm.trans (N.onEdge j))

end Marks
end Readout
end Diagram
end KiwiLean.R412.Routing
