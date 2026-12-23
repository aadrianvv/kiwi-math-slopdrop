import KiwiLean.R404.Dec23NarrowStripAnnulus
import KiwiLean.R404.TriangularFixedCircuitEq15
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23CriticalMaxArm

/-! Actual two-regime Fourier damping on the literal strict interior count of
*every* candidate circuit. Gridded open and closed strip events are priced by
the unconditional critical crossing theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory ProbabilityTheory Finset Complex Real RectPivotal KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

theorem critical_canonical_marginal_frequency {K b:ℝ} (K0:0≤K) (bp:0<b)
    (arms:∀r:ℕ,0<r→ b*(r:ℝ)^(-armExponent) ≤ (siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω} ∧
        (siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent)):
    ∃ α>0, ∃ D≥1, ∀ {l:ℕ},24000≤l → ∀ {center:Site} (C:AnnularCandidate center l) {seed:Site},
      seed∈C.recenter.boundary → ∀u:ℝ,|u|≤Real.pi*(l:ℝ)^volumeExponent →
      (let φ:=∫ ω,latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw critical
       ‖φ‖≤1-α*min (u^2) 1 ∧ ‖φ‖≤D*Real.exp (-α*|u|^(1/volumeExponent))) := by
  obtain ⟨q,qp,W⟩:=record_critical_strip_windows
  let v:=q^201
  have vp:0<v:=pow_pos qp _
  have rp:0<v^4:=pow_pos vp _
  obtain ⟨α,αp,D,D1,H⟩:=exists_fixedInterior_eq15 K0 bp rp (by norm_num:(0:ℝ)<1/4) rp rp vp
  refine ⟨α,αp,D,D1,?_⟩
  intro l hl center C seed hs
  let c:=C.recenter
  have l1:1≤l:=by omega
  have black:StripWindow (unitInterval.symm critical) q l:=by
    have sc:unitInterval.symm critical=critical:=by apply Subtype.ext;change 1-(1/2:ℝ)=1/2;norm_num
    rw [sc];exact W l
  have closed (t:ℕ) (ht:20≤t) (htl:t≤l) (z:Site):v^4≤(siteLaw critical).real (closedCircuitRSWEvent z t):=
    black.narrowClosed l1 z ht (by decide:100≤100) (by omega)
  have tests:FixedCircuitEq15Inputs c critical K b (v^4) (v^4) (v^4) v:=by
    refine ⟨⟨fun L hp _=>(arms L hp).2,fun L hp _=>(arms L hp).1,
      fun t ht htl z=>closed t ht (by omega) z,?_⟩,fun z=>closed l (by omega) le_rfl z,
      fun L hp _=>(arms L hp).2,(arms (3*l) (by omega)).1⟩
    intro t ht20 ht big j
    let d:=c.chosenReservoirStrip ht big j
    exact (W l).reservoirTests l1 ht20 (by decide:100≤100) (by omega) (reservoirStripCenter j)
      d.peak d.center d.peakInColumn d.centerClose
  exact H hl c hs critical (by norm_num [critical]) (by norm_num [critical]) tests

#print axioms critical_canonical_marginal_frequency
end KiwiLean.R404.Triangular.RecordCross
end
