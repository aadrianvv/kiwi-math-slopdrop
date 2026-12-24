import KiwiLean.R404.GateLongLower

/-! The four prescribed gates leave their central bit unobserved. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger
open scoped Classical

def occupiedGate (h : ℕ) (x : Site) : Set Config :=
  {ω | ω x = true ∧ shiftConfig x ω ∈ cross h (34*h) (34*h)}

private theorem spoke_off {ω ν : Config} (same : ∀ z ≠ 0, ω z = ν z)
    {h a : ℕ} (yes : ω ∈ spoke h a) : ν ∈ spoke h a := by
  obtain ⟨x,y,e,t,w⟩ := yes
  refine ⟨x,y,e,t,Walk.mono ?_ w⟩
  intro z hz
  exact ⟨⟨(same z hz.2).symm.trans hz.1.1,hz.1.2⟩,hz.2⟩

private theorem pair_off {ω ν : Config} (same : ∀ z ≠ 0, ω z = ν z)
    {h a : ℕ} (yes : ω ∈ pair h a) : ν ∈ pair h a := by
  refine ⟨spoke_off same yes.1,spoke_off (ω:=orientConfig false true ω)
    (ν:=orientConfig false true ν) ?_ yes.2⟩
  intro z hz
  exact same (-z) (neg_ne_zero.mpr hz)

private theorem cross_off {ω ν : Config} (same : ∀ z ≠ 0, ω z = ν z)
    {h a : ℕ} (yes : ω ∈ cross h a a) : ν ∈ cross h a a := by
  refine ⟨pair_off same yes.1,pair_off (ω:=exchange ω) (ν:=exchange ν) ?_ yes.2⟩
  intro z hz
  apply congrArg Bool.not
  apply same (z.2,z.1)
  exact fun e => hz (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem occupiedGate_measurable (h : ℕ) (x : Site) : MeasurableSet (occupiedGate h x) :=
  ((measurableSet_singleton true).preimage (measurable_pi_apply x)).inter
    (((cross_reads ..).measurableSet (finite_boxAround ..)).preimage
      (measurePreserving_shiftConfig critical x).measurable)

theorem occupiedGate_mass (h : ℕ) (x : Site) :
    (siteLaw critical).real (occupiedGate h x) =
    (1/2:ℝ) * (siteLaw critical).real (cross h (34*h) (34*h)) := by
  let A := cross h (34*h) (34*h)
  let D := boxAround 0 (h+34*h+34*h)
  have read : Pivotal.ReadsSites (D \ {0}) A := by
    intro ω ν he
    have same : EqOn ω (Function.update ν 0 (ω 0)) D := by
      intro z hz
      by_cases e : z = 0
      · simp [e]
      rw [Function.update_of_ne e,he z ⟨hz,e⟩]
    have off (z : Site) (nz : z ≠ 0) : Function.update ν 0 (ω 0) z = ν z :=
      Function.update_of_ne nz _ _
    exact ((cross_reads h (34*h) (34*h)) same).trans
      ⟨cross_off off,cross_off (fun z hz => (off z hz).symm)⟩
  let E := {ω : Config | ω 0 = true}
  have eq : occupiedGate h x = shiftConfig x ⁻¹' (E ∩ A) := by
    ext ω
    simp [occupiedGate,shiftConfig,E,A]
  have meas : MeasurableSet (E ∩ A) :=
    ((measurableSet_singleton true).preimage (measurable_pi_apply 0)).inter
      ((cross_reads ..).measurableSet (finite_boxAround ..))
  have bit : Pivotal.ReadsSites {0} E := fun _ _ e => by simp [E,e 0 rfl]
  rw [eq,(measurePreserving_shiftConfig critical x).measureReal_preimage meas.nullMeasurableSet,
    measureReal_inter_of_reads critical (finite_singleton 0) (finite_boxAround ..).sdiff
      (disjoint_left.mpr fun _ l r => r.2 l) bit read]
  exact congrArg (· * (siteLaw critical).real A) (open_site_mass critical 0)

#print axioms occupiedGate_mass
end KiwiLean.R404.Triangular.Nolin.Gates
