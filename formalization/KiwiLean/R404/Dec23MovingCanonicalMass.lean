import KiwiLean.R404.Dec23CriticalCanonicalMass
import KiwiLean.R404.Dec23RecordAreas

/-! A genuinely moving, input-free bias window for entire canonical shields. Its
width is proportional to l⁻¹, strictly narrower than the ranked l^(-3/4) regime.
No exploration scaling convergence, critical multi-arm power or stability assumption. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

theorem moving_canonical_shield_mass : ∃ t : ℝ, 0<t ∧ t≤1 ∧
    ∀ k l : ℕ, 0<k → 20≤l → ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-1/2| *((l:ℝ)+1)≤1/100 →
      (siteLaw p).real (fullPlaneArm 0 (2*l)) * t * (t^40)^k ≤
        (siteLaw p).real (canonicalShieldEvent k l) ∧
      (siteLaw p).real (canonicalShieldEvent k l) ≤ (siteLaw p).real (fullPlaneArm 0 (l/1000)) := by
  obtain ⟨q,hq,closed,both⟩ := critical_record_crossings
  obtain ⟨a,ha,circ⟩ := critical_record_rings
  let v := min (min q a) 1
  have vp : 0<v := lt_min (lt_min hq ha) zero_lt_one
  have v1 : v≤1 := min_le_right _ _
  have vq : v≤q := (min_le_left _ _).trans (min_le_left _ _)
  have va : v≤a := (min_le_left _ _).trans (min_le_right _ _)
  let u := v^2/2
  have up : 0<u := by dsimp [u]; positivity
  have u1 : u≤1 := by dsimp [u]; linarith only [pow_le_one₀ vp.le v1 (n:=2)]
  refine ⟨u^3,pow_pos up _,pow_le_one₀ up.le u1,?_⟩
  intro k l hk hl p small
  have lift (T : SupportedColorTest) (hN : T.sites.card≤(12*(l+1))^2)
      (base : v≤(siteLaw critical).real T.event) : u≤(siteLaw p).real T.event := by
    change v^2/2≤_
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ vp.le base 2) (by norm_num)).trans
      (supported_bias_lower T p hN small)
  obtain ⟨root,joins⟩ := both l (by omega)
  exact canonical_mass_of_cylinders p hk hl up u1
    (fun z=>lift _ (ring_card l z) (va.trans (circ z l hl)))
    (lift _ (root_card l) (vq.trans root))
    (fun i hi=>lift _ (bridge_card l i hi) (vq.trans (joins i hi)))
    (fun j _=>lift _ (closed_card k l j) (vq.trans (closed k l (by omega) j)))

#print axioms moving_canonical_shield_mass
end
end KiwiLean.R404.Triangular.RecordCross
