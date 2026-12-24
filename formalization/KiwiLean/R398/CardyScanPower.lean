import KiwiLean.R398.CardyScanSurvey

/-!
# Reduction to binary reveal trees

No hypotheses of terminal freshness, crossing preservation or stopped
conditional expectation are needed. Both trees have actual finite sites,
arcs specified by their contact sets, and a branch for each bit value.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def Scanned (B₀ : Block) (p : Triple) (u A : ℝ) (w : Config → ℝ) : Prop :=
  ∃ (Q : Quad) (S : Scan Q), Fresh B₀.cell Q.sites ∧
    ‖Q.offsets-p‖ ≤ A*u^3 ∧ |Q.prob-Phi Q.offsets| ≤ A*u^3 ∧
    ∀ ω ∈ B₀.cell, Move Q.offsets (S.final ω).offsets (w ω) (dt B₀.start (B₀.next ω)) u A ∧
      |(S.final ω).prob - Phi (S.final ω).offsets| ≤ A*u^3

theorem Scanned.observed {B₀ : Block} {p : Triple} {u A : ℝ} {w : Config → ℝ}
    (h : Scanned B₀ p u A w) : ∃ S : Survey B₀, Observed S p u A w := by
  obtain ⟨Q,S,start,close,prob,final⟩ := h
  refine ⟨S.survey start,close,?_,prob,?_⟩
  · intro ω mem
    rw [S.survey_final]
    exact (final ω mem).1
  · intro ω mem
    rw [S.survey_final]
    exact (final ω mem).2

def Revealed (B₀ : Block) (ε K A : ℝ) : Prop :=
  ∃ w : Config → ℝ, Lift B₀ ε K A w ∧ Scanned B₀ regular (mesh ε) A w ∧
    Scanned B₀ skew (mesh ε) A w

theorem Revealed.inspected {B₀ : Block} {ε K A : ℝ}
    (h : Revealed B₀ ε K A) : Inspected B₀ ε K A := by
  obtain ⟨w,l,a,b⟩ := h
  obtain ⟨S,s⟩ := a.observed
  obtain ⟨V,v⟩ := b.observed
  exact ⟨w,S,V,l,s,v⟩

structure RevealTrace {U : Set Site} (T : Trace U) (ε K A M b : ℝ) : Prop where
  start : ∀ i : T.Index, (T.block i).Active →
    (T.block i).start.clock ≤ log (radius U)/2
  reveal : ∀ i : T.Index, (T.block i).Active → Revealed (T.block i) ε K A
  capture : Captures U T.terminal ε (M * ε ^ (1/2:ℝ)) (M * ε ^ b)

def RevealPower : Prop :=
  ∃ q b A M K₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ ∀ K : ℝ, K₀ ≤ K →
    ∃ R₀ : ℝ, ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, RevealTrace T (radius U ^ (-q)) K A M b

theorem RevealPower.crossing (H : RevealPower) : CrossingPower := by
  obtain ⟨q,b,A,M,K₀,qp,bp,ap,witness⟩ := H
  refine ⟨q,b,A,M,K₀,qp,bp,ap,?_⟩
  intro K large
  obtain ⟨R₀,start⟩ := witness K large
  refine ⟨R₀,?_⟩
  intro U dom big
  obtain ⟨T,rev⟩ := start U dom big
  exact ⟨T,rev.start,fun i active => (rev.reveal i active).inspected,rev.capture⟩

theorem RevealPower.transform_power (H : RevealPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := H.crossing.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
