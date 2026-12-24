import KiwiLean.R412.ForestGrid
import KiwiLean.R412.ScoreDomination

/-!
# R412: the forest-trial score estimates

The norm and the level cap fix T₀. We obtain the upper score
bound on one coherent minimizing route, the sharper edge bound
on common supports, and the opposite inequality (8) on *every*
tested route of the trial.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Markers

variable {X J I E : Type*} {B L : Type} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I]
  [Nonempty I] [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests)

abbrev Trial.Bscore (e : E) (x : X) := T.O.score e R.T₀ x

include H

omit [DecidableEq X] in
theorem LocalTests.T_large :
    1 ≤ R.T₀ ∧ ∀ e, 2*(R.N+1:ℝ)*(R.ruler e).norm ≤ R.T₀ := by
  obtain ⟨x⟩ := H.connected.nonempty
  have hc : (R.N:ℝ)+1 ≤ R.M := by exact_mod_cast (H.toChecks.schedule x).count
  have hu : 1 ≤ (R.Δ:ℝ) := by exact_mod_cast H.delta
  have hm : 1 ≤ (R.M:ℝ) := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hc
  change 1 ≤ 10*(1000000*R.Δ:ℝ)*R.M ∧
    ∀ e, 2*(R.N+1:ℝ)*(R.ruler e).norm ≤ 10*(1000000*R.Δ:ℝ)*R.M
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) hm
  intro e
  rw [H.norm]
  have h := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) R.Δ)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R.M) (Nat.cast_nonneg R.Δ)]

namespace Trial

theorem eight {x z : X} {p : Route L} (hp : p ∈ R.atlas.choices x z)
    (hg : R.sheet.tested R.aux x z p) :
    pdist T.D x z ≤ peak univ (T.O.legDiff R.T₀ (R.plan.parts x z p)) :=
  T.O.eight (V := R.plan) rfl (H.toChecks.schedule x).charts H.flats H.T_large.1
    H.T_large.2 T.complete T.start T.joint hp hg

theorem best_scores (x z : X) :
    ∃ p ∈ R.atlas.choices x z, let P := R.plan.parts x z p
      ∀ i : Fin P.n, T.O.legDiff R.T₀ P i ≤ 2*R.T₀*(R.b*pdist T.D x z) := by
  obtain ⟨p,hp,hh,_⟩ := T.joint.best x z
  refine ⟨p,hp,?_⟩
  intro P i
  exact T.O.score_bound (P.edge i) (mul_nonneg T.O.pos.le (pdist_nn ..)) (H.T_large.2 _)
    (fun a => (P.one_le_cost _ i).trans ((div_le_iff₀' T.O.pos).mp (hh a)))

theorem score_step {x z : X} {e : E} (h : R.graph.Adj x z) (hx : x ∈ R.support e)
    (hz : z ∈ R.support e) : |T.Bscore e x-T.Bscore e z| ≤ 2*R.T₀ := by
  have hc := H.coarse _ _ (H.edge_near h) e hx hz
  rw [gd_adj h] at hc
  have hu : 1 ≤ (R.D:ℝ) := by exact_mod_cast H.unit
  exact (T.O.score_bound e zero_le_one (H.T_large.2 e)
    (T.O.vector_step (by exact_mod_cast H.delta) e (H.norm e)
      (H.paired x z h e hx hz) (hc.trans hu))).trans_eq (mul_one _)

theorem score_rise {x z : X} {e : E}
    (h : (R.ruler e).ρ x+10*R.D < (R.ruler e).ρ z) :
    R.T₀*(((R.ruler e).ρ z-(R.ruler e).ρ x)/R.D-20) ≤ T.Bscore e z-T.Bscore e x :=
  T.O.score_steep (e := e) (zero_le_one.trans H.T_large.1) h

end Trial
end KiwiLean.R412.Routing.Scheme
