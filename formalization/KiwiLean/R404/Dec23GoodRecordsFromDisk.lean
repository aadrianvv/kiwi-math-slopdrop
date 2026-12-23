import KiwiLean.R404.Dec23CriticalCanonicalMass
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularCanonicalShieldBudget
import KiwiLean.R404.TriangularCanonicalClosedSides
import KiwiLean.R404.Dec23PerpendicularRecords
import KiwiLean.R404.TriangularArmTranslation

/-! Exterior record selection under the literal fair Bernoulli lattice law. The local
input is the already available one-arm asymptotic in a Euclidean disk; there are no
conditional-record, annular-crossing, mask independence or geometry assumptions. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators
noncomputable section

/-- A positive exponential-in-k mass of *disjoint actual exterior records*, not just
a favourable configuration. The conditional score of every selected record is O(k). -/
def CriticalGoodRecordEstimate : Prop :=
  ∃ c t B : ℝ, 0<c ∧ 0<t ∧ t≤1 ∧ 0<B ∧
  ∀ (k l : ℕ) (hk : 0<k) (hl : 2000≤l),
    let hl' : 0<l := by omega
    let hConf : ShieldConfinement k l := shieldConfinement_of_rectangle_intersection recordRectangleCrossingsIntersect hl'
    let R := canonicalShieldPartition critical hk hl' hConf
    ∃ I : Finset (CanonicalShieldCode hk hl' hConf),
      c*t^k*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw critical).real (R.record i) ∧
      ∀ i ∈ I, siteLaw critical (R.record i)≠0 ∧ R.recordMomentScore ((l:ℝ)^volumeExponent) i≤B*k

theorem critical_good_records_from_disk {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) :
    CriticalGoodRecordEstimate := by
  obtain ⟨K,b,hK,hb,arm⟩ := critical_box_arms_from_disk_limit hc lim
  obtain ⟨q,hq,cl,br⟩ := critical_record_crossings
  obtain ⟨d,hd,ringL⟩ := critical_record_rings
  let u := min (min q d) 1
  have up : 0<u := lt_min (lt_min hq hd) zero_lt_one
  have u1 : u≤1 := min_le_right _ _
  have uq : u≤q := (min_le_left _ _).trans (min_le_left _ _)
  have ud : u≤d := (min_le_left _ _).trans (min_le_right _ _)
  let a := b*(2:ℝ)^(-armExponent)
  have ap : 0<a := mul_pos hb (Real.rpow_pos_of_pos (by norm_num) _)
  let B := reservoirMomentBudgetConstant (u^3) (a*u^3) K 368
  have Bp : 0<B := reservoirMomentBudgetConstant_pos (pow_pos up _) (mul_pos ap (pow_pos up _)) hK.le 368
  refine ⟨a*u^3/2,(u^3)^40,2*B,by positivity,by positivity,pow_le_one₀ (pow_nonneg up.le _) (pow_le_one₀ up.le u1),by positivity,?_⟩
  intro k l hk hl
  have hl' : 0<l := by omega
  have h2 : 0<2*l := by omega
  let hConf : ShieldConfinement k l := shieldConfinement_of_rectangle_intersection recordRectangleCrossingsIntersect hl'
  have lo : a*(l:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm 0 (2*l)) := by
    rw [origin_fullPlaneArm_eq_radius h2]
    calc
      _ = b*((2*(l:ℝ))^(-armExponent)) := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg l)]; dsimp [a]; ring
      _ ≤ _ := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (arm (2*l) h2).1
  obtain ⟨rt,op⟩ := br l (by omega)
  obtain ⟨I,mass,budget⟩ := canonicalShield_good_record_mass_of_ordinary_inputs critical hk hl hConf up u1 ap hK.le
    (fun j=>ud.trans (ringL (shieldCenter l j) l (by omega))) (fun i hi=>uq.trans (op i hi))
    (uq.trans rt) (fun j _=>uq.trans (cl k l hl' j)) lo (fun r hr _ => (arm r hr).2)
  exact ⟨I,by convert mass using 1 <;> ring,
    fun i hi => ⟨(budget i hi).1, by simpa only [B,mul_assoc] using (budget i hi).2⟩⟩

#print axioms critical_good_records_from_disk
end
end KiwiLean.R404.Triangular.RecordCross
