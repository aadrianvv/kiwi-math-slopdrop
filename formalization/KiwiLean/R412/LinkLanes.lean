import KiwiLean.R412.AlignedProfiles
import KiwiLean.R412.CommonLift

/-!
# R412: the lane hypotheses from two actual nets

Read only the edge supports, endpoints, scale, projections and
coarse span. The row budget, two-arc comparison, exceptional
mass and the lower net scale no longer enter as assumptions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters

variable {X I E : Type*} {B L : Type} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) {V : StarPlan S.atlas E} {Δ : ℝ}

theorem link (h : S.parts = V.parts) (H : V.Substitutes) (G : V.GateEnds)
    (j : Fin (N+1)) (e : E) (U : V.Situated e) (a : Bool) :
    (O.lane j e a).Linked S.labels S.K b (C.profile j) := by
  refine Lane.Linked.mk (V.array (O.metric j) O.pos)
    (U.carried H G (O.tied j) O.pos rfl rfl (O.direct j e a)) ?_
  intro x z
  obtain ⟨p,hp,hc⟩ := (O.pricing j).1 x z
  have hp' := (mem_filter.mp hp).2
  exact ⟨p,hp',by rw [V.records _ _ _ _ _ hp',hc,h]⟩

theorem lane_valid (h : S.parts = V.parts) (H : V.Substitutes) (G : V.GateEnds)
    (j : Fin (N+1)) (e : E) (U : V.Situated e) (a : Bool)
    (hΔ : 1 ≤ Δ) (hn : (S.ruler e).norm = 1000000*Δ)
    (ht : ∀ i ∈ S.labels.labels, ∀ x ∈ S.labels.points i ∩ S.support e,
      ∀ z ∈ S.labels.points i ∩ S.support e, (S.ruler e).ρ z-(S.ruler e).ρ x ≤ 200*Δ*S.D) :
    (O.lane j e a).Valid S.labels S.K b (C.profile j) (1000000*Δ) (lam M b/(10*b)) := by
  refine ⟨O.link h H G j e U a,?_,hn.le,fun k => (O.valid.directions j e).pay k.val,
    Δ,hΔ,hn.ge,ht⟩
  change _ ≤ spacing M b a
  unfold spacing
  split
  · have := O.lam_pos
    exact (div_le_self this.le (by linarith [O.one] : 1 ≤ 10*b)).trans (by linarith)
  · exact le_rfl

def bundle (hΔ : 1 ≤ Δ) (R : E → X → ℝ) : Charts X E where
  lane j := O.lane ⟨min j N,Nat.lt_succ_of_le (min_le_right ..)⟩
  radial := R
  norm := 1000000*Δ
  span := 200*Δ
  epsilon := lam M b/(10*b)
  hn := by linarith
  hd := by linarith
  he := O.step false

theorem bundle_valid (h : S.parts = V.parts) (H : V.Substitutes) (G : V.GateEnds)
    (U : ∀ e, V.Situated e) (hΔ : 1 ≤ Δ) (hn : ∀ e, (S.ruler e).norm = 1000000*Δ)
    (ht : ∀ e, ∀ i ∈ S.labels.labels, ∀ x ∈ S.labels.points i ∩ S.support e,
      ∀ z ∈ S.labels.points i ∩ S.support e, (S.ruler e).ρ z-(S.ruler e).ρ x ≤ 200*Δ*S.D)
    (R : E → X → ℝ) : (O.bundle hΔ R).Valid C := by
  constructor
  intro j hj e a
  rw [O.labels,O.K_eq,O.b_eq]
  simp only [bundle,min_eq_left hj]
  exact O.lane_valid h H G ⟨j,Nat.lt_succ_of_le hj⟩ e (U e) a hΔ (hn e) (ht e)

theorem bundle_metric (hΔ : 1 ≤ Δ) (R : E → X → ℝ) (j : Fin (N+1)) (e : E) :
    (O.bundle hΔ R).eta C j e = O.metric j e := by
  rw [Charts.eta,O.labels,O.K_eq]
  have hi : (⟨min j.val N,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (N+1)) = j :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  exact congrArg (fun k => O.metric k e) hi

end KiwiLean.R412.Adaptive.Sheet.Aligned
