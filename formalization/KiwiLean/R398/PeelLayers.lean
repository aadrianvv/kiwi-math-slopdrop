import KiwiLean.R398.PeelBand

/-!
# Independence of separated layers under the lattice site law

No continuum probability model is used. Each new layer is sampled
by replacing its sites with a fresh independent configuration.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

theorem bridge_local {V : Set Site} {ρ : Site → ℝ} {h : ℝ} {ω ν : Config}
    (same : ∀ x ∈ band V ρ h, ω x = ν x) : ω ∈ bridge V ρ h ↔ ν ∈ bridge V ρ h := by
  have eq : openSites ω ∩ band V ρ h = openSites ν ∩ band V ρ h := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  simp only [bridge,mem_ofPred_eq,eq]

theorem bridge_measurable {V : Set Site} {ρ : Site → ℝ} {h : ℝ} (fin : V.Finite) :
    MeasurableSet (bridge V ρ h) := by
  classical
  let f := fun ω => decide (ω ∈ bridge V ρ h)
  have vf : (band V ρ h).Finite := fin.subset fun _ hx => hx.1
  have m : Measurable f := by
    apply finite_local_measurable vf
    intro ω ν he
    simp only [f,bridge_local he]
  have pull : bridge V ρ h = f ⁻¹' {true} := by ext ω;simp [f]
  rw [pull]
  exact (measurableSet_singleton true).preimage m

theorem bridge_fresh {V : Set Site} {ρ : Site → ℝ} {h : ℝ} {E : Set Config}
    (fin : V.Finite) (me : MeasurableSet E) (fresh : Fresh E (band V ρ h)) :
    (siteLaw critical).real (E ∩ bridge V ρ h) =
      (siteLaw critical).real E * (siteLaw critical).real (bridge V ρ h) := by
  let B := band V ρ h
  have mp := refresh_preserves B
  have pull : (fun p : Config × Config => refresh B p.1 p.2) ⁻¹' (E ∩ bridge V ρ h) =
      E ×ˢ bridge V ρ h := by
    ext p
    have l := fresh (refresh B p.1 p.2) p.1 (fun _ hx => refresh_out hx p.1 p.2)
    have r := bridge_local (V := V) (ρ := ρ) (h := h) (ω := refresh B p.1 p.2) (ν := p.2)
      (fun _ hx => refresh_in hx p.1 p.2)
    exact and_congr l r
  rw [← mp.measureReal_preimage (me.inter (bridge_measurable fin)).nullMeasurableSet,
    pull,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

def layers (V : Set Site) (ρ : Site → ℝ) : ℝ → ℕ → Set Config
  | _,0 => univ
  | h,n+1 => layers V ρ (32*h) n ∩ bridge V ρ h

theorem layers_measurable {V : Set Site} {ρ : Site → ℝ} {h : ℝ} (fin : V.Finite) (n : ℕ) :
    MeasurableSet (layers V ρ h n) := by
  induction n generalizing h with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact (ih (h := 32*h)).inter (bridge_measurable fin)

theorem layers_fresh {V : Set Site} {ρ : Site → ℝ} {h k : ℝ} (kp : 0 < k)
    (sep : 32*k ≤ h) (n : ℕ) : Fresh (layers V ρ h n) (band V ρ k) := by
  induction n generalizing h with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    intro ω ν same
    have old := ih (h := 32*h) (by linarith) ω ν same
    apply and_congr old
    apply bridge_local
    intro x hx
    apply same
    intro hk
    linarith only [hx.2.1,hk.2.2,kp,sep]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
