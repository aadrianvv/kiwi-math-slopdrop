import KiwiLean.R404.Dec23RecordCritical
import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.Dec23CanonicalMassGeneral

/-! The *actual whole two-colour reservoir* has probability comparable to the true
one-arm law, up to an exponential-in-the-number-of-boxes cost. This statement has no
arm-exponent, scaling-limit, or near-critical stability premise. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

/-- Quantitative lower and upper inclusions at all k≥1 and l≥20: no limiting form of
the one-arm probability is assumed. The finite endpoint is the actual canonical shield. -/
theorem critical_canonical_shield_mass : ∃ t : ℝ, 0<t ∧ t≤1 ∧
    ∀ k l : ℕ, 0<k → 20≤l →
      (siteLaw critical).real (fullPlaneArm 0 (2*l)) * t * (t^40)^k ≤
        (siteLaw critical).real (canonicalShieldEvent k l) ∧
      (siteLaw critical).real (canonicalShieldEvent k l) ≤
        (siteLaw critical).real (fullPlaneArm 0 (l/1000)) := by
  obtain ⟨q,hq,closed,bridge⟩ := critical_record_crossings
  obtain ⟨a,ha,circ⟩ := critical_record_rings
  let u := min (min q a) 1
  have up : 0<u := lt_min (lt_min hq ha) zero_lt_one
  have u1 : u≤1 := min_le_right _ _
  have uq : u≤q := (min_le_left _ _).trans (min_le_left _ _)
  have ua : u≤a := (min_le_left _ _).trans (min_le_right _ _)
  have u3 : u^3≤u := by
    calc u^3 = u*u^2 := by ring
         _ ≤ u*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ up.le u1) up.le
         _ = u := mul_one u
  refine ⟨u^3,pow_pos up _,u3.trans u1,?_⟩
  intro k l hk hl
  have hl' : 0<l := by omega
  have C (z : Site) : u≤(siteLaw critical).real (SupportedColorTest.annularOpenTest z l).event :=
    ua.trans (circ z l hl)
  obtain ⟨root,joins⟩ := bridge l (by omega)
  exact canonical_mass_of_cylinders critical hk hl up u1 C (uq.trans root)
    (fun i hi => uq.trans (joins i hi)) (fun j _ => uq.trans (closed k l hl' j))

#print axioms critical_canonical_shield_mass
end
end KiwiLean.R404.Triangular.RecordCross
