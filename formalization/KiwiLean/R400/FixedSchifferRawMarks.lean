import KiwiLean.R400.FixedSchifferRawSplice
import KiwiLean.R400.FixedSchifferExteriorMarks
import KiwiLean.R400.FixedSchifferStationarity
import Mathlib.Order.Filter.Finite

/-!
# The actual inverse exterior motion carries exactly the three marks

The compact cutoff core omits 0 and 1. Outside it the splice is the
actual holomorphic composition, so strict exterior uniqueness of
the preimages proves the zero and one descriptions on the whole
original disk, not just in small neighborhoods of the old marks.
-/

namespace KiwiLean.R400.FixedSchifferRawMarks

open Complex Set Filter Metric
open scoped Topology
open FixedSchifferRawSplice FixedSchifferExterior FixedSchifferExteriorMarks FixedSchifferStationarity

structure RawMovingMarks (R : ℝ) (g : ℂ→ℂ) (p : Fin 3→ℂ) : Prop where
  inDisk : ∀ i, p i∈ball (0:ℂ) R
  distinct : Function.Injective p
  zeros : ∀ z∈ball (0:ℂ) R, g z=0 ↔ z=p 0
  ones : ∀ z∈ball (0:ℂ) R, g z=1 ↔ z=p 1 ∨ z=p 2
  analyticAt : ∀ i, AnalyticAt ℂ g (p i)
  simple : ∀ i, deriv g (p i)≠0

theorem exists_raw_splice_mark_motion
    {R r C : ℝ} {x : ℂ} {f v E : ℂ→ℂ} {z : Fin 3→ℂ}
    (bump : ContDiffBump x) (cp : 0≤C) (rSmall : r<bump.rIn)
    (initial : MovingMarks R f z)
    (analytic : AnalyticOnNhd ℂ v (closedExterior R r x))
    (oldOmit : ∀ u∈closedBall x bump.rOut, f u≠0 ∧ f u≠1)
    (legal : ∀ᶠ t : ℝ in nhds (0:ℝ),
      MapsTo (adjustedMotion C v t) (exterior R r x) (ball (0:ℂ) R))
    (newOmit : ∀ᶠ t : ℝ in nhds (0:ℝ), ∀ u∈closedBall x bump.rOut,
      rawSplice bump C f v E t u≠0 ∧ rawSplice bump C f v E t u≠1) :
    ∃ p : ℝ→Fin 3→ℂ, (∀ i, p 0 i=z i) ∧
      (∀ i, HasDerivAt (fun t => p t i) (-(v (z i))) 0) ∧
      ∀ᶠ t : ℝ in nhds (0:ℝ), RawMovingMarks R (rawSplice bump C f v E t) (p t) := by
  have vals0 : f (z 0)=0 := (initial.zeros _ (initial.inDisk 0)).2 rfl
  have vals1 : f (z 1)=1 := (initial.ones _ (initial.inDisk 1)).2 (Or.inl rfl)
  have vals2 : f (z 2)=1 := (initial.ones _ (initial.inDisk 2)).2 (Or.inr rfl)
  have away (i : Fin 3) : z i∈(closedBall x bump.rOut)ᶜ := by
    intro hi
    have no := oldOmit _ hi
    fin_cases i
    · exact no.1 vals0
    · exact no.2 vals1
    · exact no.2 vals2
  have shift (i : Fin 3) :
      ∃ q : ℝ→ℂ, q 0=z i ∧ HasDerivAt q (-(v (z i))) 0 ∧
        ∀ᶠ t : ℝ in nhds (0:ℝ), q t∈exterior R r x ∧
          deriv (adjustedMotion C v t) (q t)≠0 ∧
          ∀ u∈exterior R r x, adjustedMotion C v t u=z i ↔ u=q t := by
    refine exists_unique_simple_mark_preimage_exterior cp ⟨initial.inDisk i,?_⟩ analytic
    intro h
    exact away i (mem_closedBall.mpr ((mem_closedBall.mp h).trans
      (rSmall.trans bump.rIn_lt_rOut).le))
  choose q qZero qDeriv qMotion using shift
  have qAway (i : Fin 3) : ∀ᶠ t : ℝ in nhds (0:ℝ), q i t∈(closedBall x bump.rOut)ᶜ :=
    (qDeriv i).continuousAt.eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds (by simpa only [qZero i] using away i))
  refine ⟨fun t i => q i t,qZero,qDeriv,?_⟩
  filter_upwards [legal,newOmit,eventually_all.2 qMotion,eventually_all.2 qAway] with t map omits motion outside
  let p := fun i : Fin 3 => q i t
  let g := rawSplice bump C f v E t
  have pIn (i : Fin 3) : p i∈exterior R r x := (motion i).1
  have move (i : Fin 3) : adjustedMotion C v t (p i)=z i :=
    ((motion i).2.2 _ (pIn i)).2 rfl
  have outerAt (u : ℂ) (uOut : u∈(closedBall x bump.rOut)ᶜ) :
      g u=f (adjustedMotion C v t u) :=
    rawSplice_eq_outer bump C t f v E (le_of_lt (lt_of_not_ge fun h => uOut (mem_closedBall.mpr h)))
  have movedExterior (u : ℂ) (uD : u∈ball (0:ℂ) R) (uOut : u∈(closedBall x bump.rOut)ᶜ) :
      u∈exterior R r x := ⟨uD,fun h => uOut (mem_closedBall.mpr ((mem_closedBall.mp h).trans
        (rSmall.trans bump.rIn_lt_rOut).le))⟩
  have included : exterior R r x ⊆ closedExterior R r x :=
    inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall)
  have aOuter (i : Fin 3) : AnalyticAt ℂ (adjustedMotion C v t) (p i) :=
    adjustedMotion_analytic cp (analytic _ (included (pIn i)))
  have same (i : Fin 3) : g =ᶠ[nhds (p i)] (fun u => f (adjustedMotion C v t u)) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (outside i)] with u hu
    exact outerAt u hu
  refine ⟨fun i => (pIn i).1,?_,?_,?_,?_,?_⟩
  · intro i j eq
    exact initial.distinct ((move i).symm.trans ((congrArg (adjustedMotion C v t) eq).trans (move j)))
  · intro u uD
    change g u=0 ↔ u=p 0
    by_cases uc : u∈closedBall x bump.rOut
    · exact ⟨fun h => ((omits u uc).1 h).elim,fun h => ((outside 0) (show p 0∈closedBall x bump.rOut from h ▸ uc)).elim⟩
    · have ue := movedExterior u uD uc
      rw [outerAt u uc,initial.zeros _ (map ue)]
      exact (motion 0).2.2 u ue
  · intro u uD
    change g u=1 ↔ u=p 1 ∨ u=p 2
    by_cases uc : u∈closedBall x bump.rOut
    · exact ⟨fun h => ((omits u uc).2 h).elim,
        fun h => h.elim (fun eq => ((outside 1) (show p 1∈closedBall x bump.rOut from eq ▸ uc)).elim) (fun eq => ((outside 2) (show p 2∈closedBall x bump.rOut from eq ▸ uc)).elim)⟩
    · have ue := movedExterior u uD uc
      rw [outerAt u uc,initial.ones _ (map ue),(motion 1).2.2 u ue,(motion 2).2.2 u ue]
  · intro i
    exact ((initial.analytic _ (map (pIn i))).comp (aOuter i)).congr (same i).symm
  · intro i
    have hD := (initial.analytic _ (map (pIn i))).differentiableAt.hasDerivAt.comp (p i)
      (aOuter i).differentiableAt.hasDerivAt
    change HasDerivAt (fun u => f (adjustedMotion C v t u)) _ (p i) at hD
    change deriv g (p i)≠0
    rw [(same i).deriv_eq,hD.deriv,move i]
    exact mul_ne_zero (initial.simple i) (motion i).2.1

end KiwiLean.R400.FixedSchifferRawMarks
