import KiwiLean.R398.PeelLabels

/-!
# Local binary rules imply the uniform transform estimate

The starting history, stopping histories, freshness, site-law
integrability, exact clock comparison and all block counts are
derived. The remaining assumptions are local deterministic motion,
quantitative crossing approximation and the short-arc hit estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

namespace Plan

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

theorem active (i : P.trace.Index) (h : (P.trace.block i).Active) :
    (P.trace.block i).start.clock ≤ log (radius U)/2 ∧ Revealed (P.trace.block i) ε K A := by
  have hj : i.1.val < U.ncard := i.1.isLt
  apply (P.rule (P.decode i.2)).active h (P.fresh_label hj.le i.2) rfl
  intro ω mem
  change P.trace.atTime (i.1.val+1) ω = _
  rw [P.time hj,P.step,(P.label_iff hj.le ω i.2).mp mem]

theorem terminal (dom : Domain U) (i : Fin P.trace.width) (ne : (branch P.trace i).Nonempty) :
    Terminal U (branch P.trace i) (P.trace.state P.trace.height i) ε (3*ε^(1/2:ℝ)) (M*ε^b) := by
  have eq (ω : Config) (mem : ω ∈ branch P.trace i) : P.stage U.ncard ω = P.decode i :=
    (P.label_iff le_rfl ω i).mp mem
  obtain ⟨ω,mem⟩ := ne
  have cut := P.cut dom.1 ω
  have sub := P.inside U.ncard ω
  rw [eq ω mem] at sub cut
  have sound := P.sound (P.decode i)
  refine ⟨_,_,dom.1.subset sub,sound.zero,sound.pos,P.fresh_label le_rfl i,?_,sound.clock,cut⟩
  intro ν hν
  have v := P.valid dom U.ncard ν
  rwa [eq ν hν] at v

theorem frontier (dom : Domain U) : FrontierTrace P.trace ε K A M b :=
  ⟨fun i h => (P.active i h).1,fun i h => (P.active i h).2,P.terminal dom⟩

end Plan

def PlanPower : Prop :=
  ∃ q b A M K₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧ ∀ K : ℝ, K₀ ≤ K →
    ∃ R₀ : ℝ, ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      Nonempty (Plan U (radius U ^ (-q)) K A M b)

theorem PlanPower.frontier (h : PlanPower) : FrontierPower := by
  obtain ⟨q,b,A,M,K₀,qp,bp,ap,mp,plans⟩ := h
  refine ⟨q,b,A,M,K₀,qp,bp,ap,mp,?_⟩
  intro K large
  obtain ⟨R₀,start⟩ := plans K large
  refine ⟨R₀,?_⟩
  intro U dom big
  obtain ⟨P⟩ := start U dom big
  exact ⟨P.trace,P.frontier dom⟩

theorem PlanPower.transform_power (h : PlanPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.frontier.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
