import KiwiLean.R398.PeelChart

/-!
# A single angular stop reduced to a fresh white boundary hit

The clock is the loss of the current domain, not the loss of the
unknown terminal core. Only the probability of a fresh boundary hit
is an input. Log losses are compared by the retained chart.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

theorem Valid.clock_le {U V W : Set Site} {ω : Config} (h : Valid U ω V W)
    (fin : U.Finite) (p : 0 < radius (core U ω)) :
    log (radius U) - log (radius V) ≤ loss U ω := by
  obtain ⟨R,b⟩ := tileRegion_bound (fin.subset h.inside)
  exact sub_le_sub_left (log_le_log p
    (crad_mono (zero_mem_of_crad p) (tileRegion_mono h.remains) b)) _

theorem Valid.tip {U V W : Set Site} {ω : Config} (h : Valid U ω V W) (fin : U.Finite)
    (zero : (0:Site) ∈ V) (rp : 0 < radius V) {z : State} {ε δ : ℝ}
    (clock : z.clock = log (radius U) - log (radius V))
    (ang : 2*π-z.angle ≤ ε) (dp : 0 ≤ δ) (small : δ ≤ 1/2)
    (f : Chart V) (safe : ω ∉ breach (f.image (1-δ)) V W) :
    TipStop U ε (2*δ) z ω := by
  have p : 0 < 1-δ := by linarith
  have le : 1-δ ≤ 1 := by linarith
  have sub := h.protected_set fin zero (f.connected le) (f.origin p) (f.inside le) safe
  have lower := f.radius_lower (fin.subset (core_subset U ω)) p le sub
  obtain ⟨pos,late⟩ := log_late rp dp small lower
  refine ⟨ang,pos,clock.trans_le (h.clock_le fin pos),?_⟩
  rw [loss,clock]
  linarith only [late]

theorem fresh_breach_prob {G : Set ℂ} {V W : Set Site} {E : Set Config} (fin : V.Finite)
    (me : MeasurableSet E) (fresh : Fresh E V) :
    (siteLaw critical).real (E ∩ breach G V W) =
      (siteLaw critical).real E * (siteLaw critical).real (breach G V W) := by
  have mp := refresh_preserves V
  have pull : (fun p : Config × Config => refresh V p.1 p.2) ⁻¹' (E ∩ breach G V W) =
      E ×ˢ breach G V W := by
    ext p
    have l := fresh (refresh V p.1 p.2) p.1 (fun _ hx => refresh_out hx p.1 p.2)
    have r := fresh_breach (G := G) (W := W) (V := V) (ω := refresh V p.1 p.2) (ν := p.2)
      (fun _ hx => refresh_in hx p.1 p.2)
    exact and_congr l r
  rw [← mp.measureReal_preimage (me.inter (measurable_breach G fin W)).nullMeasurableSet,
    pull,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

def Terminal (U : Set Site) (E : Set Config) (z : State) (ε δ e : ℝ) : Prop :=
  ∃ V W : Set Site, V.Finite ∧ (0:Site) ∈ V ∧ 0 < radius V ∧ Fresh E V ∧
    (∀ ω ∈ E, Valid U ω V W) ∧ z.clock = log (radius U) - log (radius V) ∧
    (log (radius U)/2 ≤ z.clock ∨ (2*π-z.angle ≤ ε ∧
      ∃ f : Chart V, (siteLaw critical).real (breach (f.image (1-δ)) V W) ≤ e))

theorem Terminal.local_capture {U : Set Site} {E : Set Config} {z : State} {ε δ e : ℝ}
    (h : Terminal U E z ε δ e) (fin : U.Finite) (me : MeasurableSet E)
    (dp : 0 ≤ δ) (small : δ ≤ 1/2) (ep : 0 ≤ e) :
    ∃ F : Set Config, MeasurableSet F ∧ F ⊆ E ∧
      (siteLaw critical).real F ≤ (siteLaw critical).real E * e ∧
      ∀ ω ∈ E, ω ∉ F → LongStop U z ω ∨ TipStop U ε (2*δ) z ω := by
  obtain ⟨V,W,vf,zero,rp,fresh,valid,clock,long|⟨ang,f,bound⟩⟩ := h
  · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,?_⟩
    · rw [measureReal_empty]
      exact mul_nonneg measureReal_nonneg ep
    · intro ω mem _
      exact Or.inl ⟨long,fun p => clock.trans_le ((valid ω mem).clock_le fin p)⟩
  · refine ⟨E ∩ breach (f.image (1-δ)) V W,me.inter (measurable_breach _ vf _),
      inter_subset_left,?_,?_⟩
    · rw [fresh_breach_prob vf me fresh]
      exact mul_le_mul_of_nonneg_left bound measureReal_nonneg
    · intro ω mem good
      exact Or.inr ((valid ω mem).tip fin zero rp clock ang dp small f
        (fun bad => good ⟨mem,bad⟩))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
