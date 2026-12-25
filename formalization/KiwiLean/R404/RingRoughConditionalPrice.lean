import KiwiLean.R404.RingRoughCompactPrice
import KiwiLean.R404.MixFreeBits

/-! The exceptional event for interior determination reads only the
outer shell. It is independent of every deep conditioning cylinder,
including cylinders whose probability tends to zero with the mesh. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

theorem interior_failure_reads {V : Set Site} (D : Pointed V) (z : Triple) (d w : ℝ) :
    ReadsColors (V \ D.deepSites (1/4)) {ω | ¬ D.interiorRead z d w ω} := by
  have move {ω ν : Config} (eq : EqOn ω ν (V \ D.deepSites (1/4)))
      (ok : D.interiorRead z d w ω) : D.interiorRead z d w ν := by
    intro W same
    refine ok W ?_
    intro x vx t low
    have e := eq (show x ∈ V \ D.deepSites (1/4) from
      ⟨vx,fun far => low.not_gt (far t)⟩)
    exact (same x vx t low).trans (show ν x = true ↔ ω x = true by rw [e])
  intro ω ν eq
  exact not_congr ⟨move eq,move eq.symm⟩

theorem interior_probe_error {V : Set Site} (D : Pointed V) (dom : Domain V)
    {z : Triple} {d w ε : ℝ} (ep : 0 < ε)
    (price : (siteLaw critical).real {ω | ¬ D.interiorRead z d w ω} < ε)
    {G E F : Set Config} {U : Set Site} (uf : U.Finite) (read : ReadsColors U G)
    (deep : U ⊆ D.deepSites (1/4) ∪ Vᶜ)
    (agree : ∀ ω, D.interiorRead z d w ω → (ω ∈ E ↔ ω ∈ F)) :
    |Bridge.probe G E - Bridge.probe G F| < ε := by
  let B := {ω | ¬ D.interiorRead z d w ω}
  have dis : Disjoint U (V \ D.deepSites (1/4)) := by
    apply disjoint_left.mpr
    intro x hx bad
    exact (deep hx).elim bad.2 (fun out => out bad.1)
  have pay : |Bridge.mass (G ∩ E) - Bridge.mass (G ∩ F)| ≤ Bridge.mass (G ∩ B) := by
    have eq (ω : Config) (ok : ω ∉ G ∩ B) : ω ∈ G ∩ E ↔ ω ∈ G ∩ F := by
      by_cases good : ω ∈ G
      · exact and_congr Iff.rfl (agree ω (of_not_not fun h => ok ⟨good,h⟩))
      simp [good]
    have cmp := conditioned_panel_error (siteLaw critical) (G:=univ) eq
    rw [univ_inter,univ_inter] at cmp
    exact cmp
  have factor : Bridge.mass (G ∩ B) = Bridge.mass G * Bridge.mass B :=
    Bridge.independent uf dom.1.sdiff dis read (D.interior_failure_reads z d w)
  unfold Bridge.probe
  rcases (Bridge.mass_nn G).eq_or_lt with zero | pos
  · rw [← zero,div_zero,div_zero,sub_zero,abs_zero]
    exact ep
  rw [← sub_div,abs_div,abs_of_pos pos,div_lt_iff₀ pos,mul_comm ε]
  exact pay.trans_lt (factor.trans_lt (mul_lt_mul_of_pos_left price pos))

#print axioms interior_probe_error
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
