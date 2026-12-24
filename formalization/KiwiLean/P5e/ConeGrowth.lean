import KiwiLean.P5e.ConeGrowthSurplus
import KiwiLean.P5e.ConeGrowthScale
import KiwiLean.P5e.ConeGrowthBudget
import KiwiLean.P5e.ConeCertify
import KiwiLean.P5e.ConeExponentUpper

/-! Independent of sharp strict/weak comparison: amplified anchored
growth gives a strict lower certificate and therefore an actual strict
improvement for the closed-cell exponent. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory KiwiLean.P5d KiwiLean.P5e.Squash Filter Real
open KiwiLean.P5e.Bonus (meshMargin meshSteps)
noncomputable section

variable {d : ℕ} {K : Set (VectorD d)} {v : VectorD d} {p ε c : ℝ}
    {B : ProbabilityMeasure (WalkPath d)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem certificate_of_growth (hk : Pointed K) (hv : v ∈ interior K) (h0 : v ≠ 0)
    (hi : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hp : 0 < p) (he : 0 < ε) (hg : GrowthWitness K v B p ε)
    (hc : 0 ≤ c) (hc' : c < (1+ε)*p/2) :
    ∃ z, AdmitsUnit K z ∧ Certificate K z B (traceVariance X (P : Measure Ω)) c := by
  obtain ⟨A,hA,hg⟩ := hg
  obtain ⟨a,ha,hu⟩ := admits_unit_scale hk hv
  obtain ⟨r,hr,hr'⟩ := exists_between hc'
  refine ⟨a • v,hu,certify_surpluses hc hr ?_⟩
  filter_upwards [growth_scale hA ha hp he hr',growth_budget hB,eventually_gt_atTop 1]
    with N hN hD hn
  intro hy
  obtain ⟨j,hfit,hsize⟩ := hN
  let k := (3:ℕ)^j
  let H := (k:ℝ)^(1+ε)
  let R := meshSteps N (H/a)
  have hR : 0 < R := by
    have hh : 0 < 1/128*(R:ℝ)/2 := (rpow_pos_of_pos (by positivity : 0 < (N:ℝ)) r).trans hsize
    exact (Nat.cast_pos (α := ℝ)).mp (by linarith only [hh])
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hm : 0 < meshMargin N := by unfold meshMargin; positivity
  exact ⟨R,meshMargin N,hR,hm,hD.1,
    growth_surplus hk hv h0 hi hB ha hu hn hfit hy hD.1 hD.2 (hg j),hsize⟩

theorem exponent_gt_of_growth (hk : Pointed K) (hv : v ∈ interior K) (h0 : v ≠ 0)
    (hi : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hp : 0 < p) (he : 0 < ε) (hg : GrowthWitness K v B p ε) :
    p/2 < exponent K B := by
  obtain ⟨_,hu,hc⟩ := certificate_of_growth hk hv h0 hi hB hp he hg
    (by positivity : 0 ≤ p/2) (by nlinarith only [mul_pos he hp])
  exact certificate_exponent hk hu hi hB hc

theorem cone_interval_of_growth {S : Matrix (Fin d) (Fin d) ℝ}
    (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K) (hv : v ∈ interior K) (h0 : v ≠ 0)
    (hp : 0 < p) (he : 0 < ε) (hg : GrowthWitness K v (wiener S) p ε) :
    p/2 < exponent K (wiener S) ∧ exponent K (wiener S) < 1/2 :=
  ⟨exponent_gt_of_growth hk hv h0 (stream_iid S) (wiener_spec S) hp he hg,
    exponent_lt_half hd hs hk ⟨v,hv⟩⟩

#print axioms certificate_of_growth
#print axioms cone_interval_of_growth
end
end KiwiLean.P5e.KOrder