import KiwiLean.R404.Dec23GridFloor
import KiwiLean.R404.Dec23PhysicalGridRSW
import KiwiLean.R404.TriangularFixedCircuitLargeGridChoice
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23CriticalMaxArm

/-! No pivotal estimate or near-critical stability is used to pay for this grid.
The mesh is fixed *after* the arbitrarily large desired mark but *before* the
enclosing circuit and its radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Real RectPivotal KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem critical_canonical_marginal_tail {K b:ℝ} (K0:0≤K) (bp:0<b) (A:ℝ)
    (arms:∀r:ℕ,0<r→ b*(r:ℝ)^(-armExponent) ≤ (siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω} ∧
        (siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent)):
    ∃ (lmin:ℕ) (δ:ℝ≥0∞),δ≠0 ∧ ∀ {l:ℕ},lmin≤l→
    ∀ {center:Site} (C:AnnularCandidate center l) {seed:Site},seed∈C.recenter.boundary →
      δ≤siteLaw critical {ω|4*A*(l:ℝ)^volumeExponent≤(C.recenter.fixedInteriorCount seed ω:ℝ)} := by
  obtain ⟨m,Hm⟩:=exists_fixedInterior_large_mass_choose_grid_first K0 bp (4*A)
  obtain ⟨q,qp,W⟩:=record_critical_strip_windows
  let J:=2000*(m+1)
  let a:=q^(2*J+1)
  have ap:0<a:=pow_pos qp _
  obtain ⟨c,cp,H⟩:=Hm (lt_min ap (pow_pos ap 4))
  refine ⟨4000*(m+1),ENNReal.ofReal c,by simp [cp.not_ge],?_⟩
  intro l hl center C seed hs
  have lp:0<l:=by omega
  let z:Site:=((l:ℤ)+1,0)
  have h0:0∉boxAround z l:=by
    rw [boxAround_eq_prod]
    intro HH
    have hh:=HH.1.1
    change (l:ℤ)+1-(l:ℤ)≤0 at hh
    omega
  let t:=⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  obtain ⟨t20,hScale,hRatio⟩:=gridFloorEstimates m hl
  have J20:20≤J:=by dsimp only [J];omega
  have room:2*l≤J*l:=Nat.mul_le_mul_right l ((by decide:2≤20).trans J20)
  have hIn:boxAround z (l/10)⊆C.recenter.translatedInterior z:=by
    intro x hx
    apply C.recenter.box_subset_translatedInterior (by omega)
    exact (show latticeDist z x≤l/10 from hx).trans (by omega)
  have grid:= (W l).gridOrdinary (by omega:l≥1) t20 J20 hScale hRatio room z hIn (C.recenter.translatedInterior_subset_box z)
  have fu (y:Site) (r:ℕ) (hr:0<r): b*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm y r) ∧
      (siteLaw critical).real (fullPlaneArm y r)≤K*(r:ℝ)^(-armExponent):=by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius hr]
    exact arms r hr
  have L:=H l hl C.recenter hs critical z h0 (fun y r hr _=>(fu y r hr).2)
    (fun y=>(fu y (3*t) (by change 0<3*⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊;omega)).1)
    grid.circuit (gridStartSites m z t l) (gridBridgeSites z t) grid.bridgeInside grid.start grid.link
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr L

#print axioms critical_canonical_marginal_tail
end KiwiLean.R404.Triangular.RecordCross
end
