import KiwiLean.R404.Dec23CriticalOrdinaryRows
import KiwiLean.R404.Dec23CriticalGridTail
import KiwiLean.R404.Dec23CriticalMarginalPhase
import KiwiLean.R404.Dec23GoodRecordsFromDisk

/-! Nondegeneracy and high-frequency damping now hold simultaneously on every
candidate circuit with *no* critical pivotal bound. Combine the genuine positive
atom law for the hidden pieces with the actual exterior partition. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory ProbabilityTheory Finset Complex Real RectPivotal KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

theorem critical_positive_record_atoms_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃s a c':ℝ,0<s ∧ 0<a ∧ 0<c' ∧ ∀ᶠ R:ℝ in atTop,
      let l:=⌊R/s⌋₊
      let n:=⌊R^volumeExponent⌋₊
      ∃ (ι:Type) (S:Set Config) (Q:ReservoirPartition (siteLaw critical) S clusterVolume ι) (I:Finset ι),
        a*(l:ℝ)^(-armExponent)≤∑i∈I,(siteLaw critical).real (Q.record i) ∧
        ∀i∈I,siteLaw critical (Q.record i)≠0 ∧ Q.exteriorMass i≤n ∧
          c'/(l:ℝ)^volumeExponent≤reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i) := by
  obtain ⟨K,b,Kp,bp,arms⟩:=critical_box_arms_from_disk_limit hc lim
  obtain ⟨q,qp,cl,br⟩:=critical_record_crossings
  obtain ⟨d,dp,ringL⟩:=critical_record_rings
  let u:=min (min q d) 1
  have up:0<u:=lt_min (lt_min qp dp) zero_lt_one
  have u1:u≤1:=min_le_right _ _
  have uq:u≤q:=(min_le_left _ _).trans (min_le_left _ _)
  have ud:u≤d:=(min_le_left _ _).trans (min_le_right _ _)
  let a:=b*(2:ℝ)^(-armExponent)
  have ap:0<a:=mul_pos bp (Real.rpow_pos_of_pos (by norm_num) _)
  let B:=2*reservoirMomentBudgetConstant (u^3) (a*u^3) K 368
  have B0:0≤B:=mul_nonneg (by norm_num) (reservoirMomentBudgetConstant_pos (pow_pos up _) (mul_pos ap (pow_pos up _)) Kp.le 368).le
  let A:=2*(1+2*B)
  have Ap:0<A:=by dsimp only [A];positivity
  have chooseA:1+2*B≤A/2:=by dsimp only [A];linarith
  obtain ⟨l₁,δ,δp,tail⟩:=critical_canonical_marginal_tail Kp.le bp A arms
  obtain ⟨α,αp,D,D1,freq⟩:=critical_canonical_marginal_frequency Kp.le bp arms
  let lmin:=max 24000 l₁
  have tall:24000≤lmin:=le_max_left _ _
  have ltall:l₁≤lmin:=le_max_right _ _
  have data:CriticalOrdinaryData lmin u a K A α D δ:=by
    intro k l hl
    have hpos:0<l:=by omega
    obtain ⟨root,link⟩:=br l (by omega)
    refine ⟨shieldConfinement_of_rectangle_intersection recordRectangleCrossingsIntersect hpos,
      fun j=>ud.trans (ringL (shieldCenter l j) l (by omega)), fun i hi=>uq.trans (link i hi),
      uq.trans root,fun j _=>uq.trans (cl (k+1) l hpos j),?_,fun L hp _=>(arms L hp).2,
      by intro center Cseed seed hs;exact tail (ltall.trans hl) Cseed.recenter hs,?_⟩
    · have h2:0<2*l:=by omega
      rw [origin_fullPlaneArm_eq_radius h2]
      calc _ = b*((2*(l:ℝ))^(-armExponent)) := by
             rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) (Nat.cast_nonneg l)];dsimp only [a];ring
           _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (arms (2*l) h2).1
    · intro center Cseed seed hs u' hu
      exact freq (tall.trans hl) Cseed.recenter hs u' hu
  obtain ⟨s,a',c',sp,a'p,c'p,H⟩:=positive_records_from_eventual_ordinary B0 αp δp
    (critical_eventual_ordinary_records lmin (by omega) up u1 ap Kp.le Ap αp D1 chooseA data)
  refine ⟨s,a',c',sp,a'p,c'p,?_⟩
  filter_upwards [H] with R HR
  simpa only [nearCritical_zero_eq_critical] using HR

#print axioms critical_positive_record_atoms_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
