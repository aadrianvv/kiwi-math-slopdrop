import KiwiLean.R404.Dec23CoreWalkGeometry
import KiwiLean.R404.TriangularCanonicalGoodRecords

/-! True joint two-colour record mass, relative to the origin arm, under any Bernoulli
parameter. The primitive tests are the actual finite crossing cylinders. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

/-- Recover the direct root-one-arm factor, without assuming the arm exponent. -/
theorem root_lower_relative {p : Icc (0:ℝ) 1} {l : ℕ} (hl : 20≤l) {q : ℝ} (hq : 0≤q)
    (circ0 : q≤(siteLaw p).real (SupportedColorTest.annularOpenTest 0 l).event)
    (circ1 : q≤(siteLaw p).real (SupportedColorTest.annularOpenTest (shieldCenter l 1) l).event)
    (bridge : q≤(siteLaw p).real (literalRootBridgeTest l).event) :
    (siteLaw p).real (fullPlaneArm 0 (2*l)) * q^3 ≤ (siteLaw p).real (literalShieldRootTest l).event := by
  let M := (siteLaw p).real (fullPlaneArm 0 (2*l))
  let L := (l:ℝ)^(-armExponent)
  have L0 : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<l by omega)) _
  have M0 : 0≤M := measureReal_nonneg
  have H := literalShieldRootTest_lower_of_ordinary_tests p hl hq (div_nonneg M0 L0.le)
    ((div_mul_cancel₀ M L0.ne').le) circ0 circ1 bridge
  change M*q^3≤_
  change (M/L*q^3)*L≤_ at H
  rwa [mul_right_comm,div_mul_cancel₀ _ L0.ne'] at H

theorem canonical_mass_of_cylinders (p : Icc (0:ℝ) 1) {k l : ℕ} (hk : 0<k) (hl : 20≤l)
    {u : ℝ} (up : 0<u) (u1 : u≤1)
    (circ : ∀ z : Site, u≤(siteLaw p).real (SupportedColorTest.annularOpenTest z l).event)
    (root : u≤(siteLaw p).real (literalRootBridgeTest l).event)
    (joins : ∀ i : ShieldOpenIndex, i.1≠0 → u≤(siteLaw p).real (literalShieldBridgeTest l i).event)
    (closed : ∀ j ∈ shieldClosedIndices k, u≤(siteLaw p).real (literalShieldClosedTest k l j).event) :
    (siteLaw p).real (fullPlaneArm 0 (2*l)) * u^3 * ((u^3)^40)^k ≤
        (siteLaw p).real (canonicalShieldEvent k l) ∧
      (siteLaw p).real (canonicalShieldEvent k l) ≤ (siteLaw p).real (fullPlaneArm 0 (l/1000)) := by
  have hl' : 0<l := by omega
  have root' := root_lower_relative hl up.le (circ 0) (circ (shieldCenter l 1)) root
  have u3 : u^3≤u := by
    calc u^3 = u*u^2 := by ring
         _ ≤ u*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ up.le u1) up.le
         _ = u := mul_one u
  let T := canonicalLiteralShieldTests k l
  let D := T.skeleton hk hl'
  have O (i) (hi : i∈shieldOpenIndices k) : u^3≤(siteLaw p).real (D.opened i).event := by
    rw [T.skeleton_opened_eq hk hl' hi]
    exact literalShieldOpenTest_lower_of_ordinary_crossings p hl up.le u1
      (fun j=>circ (shieldCenter l j)) joins i
  have F (j) (hj : j∈shieldClosedIndices k) : u^3≤(siteLaw p).real (D.closed j).event := by
    rw [T.skeleton_closed_eq hk hl' hj]
    exact u3.trans (closed j hj)
  have S := D.skeleton_probability_ge_root_mul_pow p (shieldOpenIndices k) (shieldClosedIndices k)
    (pow_nonneg up.le 3) (u3.trans u1) (shieldRequirements_card_le hk) O F
  change (siteLaw p).real (literalShieldRootTest l).event * ((u^3)^40)^k ≤
    (siteLaw p).real ((((canonicalLiteralShieldTests k l).skeleton hk hl').skeleton
      (shieldOpenIndices k) (shieldClosedIndices k)).event) at S
  rw [canonicalShieldEvent_eq_skeleton hk hl'] at S
  exact ⟨(mul_le_mul_of_nonneg_right root' (by positivity)).trans S,
    measureReal_mono (canonicalShieldEvent_implies_zeroArm hk hl')⟩

#print axioms canonical_mass_of_cylinders
end
end KiwiLean.R404.Triangular.RecordCross
