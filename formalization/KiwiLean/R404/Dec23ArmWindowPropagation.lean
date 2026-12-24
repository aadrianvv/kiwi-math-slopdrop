import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.TriangularAnnularTrialsHarris
import KiwiLean.R404.TriangularPivotalProducts
import KiwiLean.R398.WiredAttachmentGeometry
/-! An arm lower bound at a small physical fraction extends to a larger
fixed fraction using literal Harris gluing; monotonicity alone gives the
opposite inequality and would not suffice. The open annular circuit
intersects both the origin arm and the left-to-right corridor. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

private theorem extended_arm_subset {t L:ℕ} (ht:20≤t) (hL:t<L):
    (fullPlaneArm 0 (t+1) ∩ openSurroundingCircuit 0 t) ∩ horizontalRect 0 0 L (t/4) ⊆ fullPlaneArm 0 L := by
  rintro ω ⟨⟨⟨z,hz,wz⟩,C,openC⟩,x,y,hx,hy,w⟩
  have iy: L≤latticeDist 0 y:=by
    change L≤siteRadius (y-0)
    rw [sub_zero]
    apply le_trans _ (le_max_left y.1.natAbs y.2.natAbs)
    simp [hy]
  have xB:=w.1.2
  have yb : 0≤x.2 ∧ x.2≤((t/4:ℕ):ℤ) := by simpa [axisRectangle] using xB.2
  have inner : x∈C.inside:=C.inner_box_inside ht (by
    apply mem_boxAround_zero.mpr
    change max x.1.natAbs x.2.natAbs ≤ t/4
    exact max_le (by simp [hx]) (by omega))
  have zout:z∉C.inside:=by intro he; have f:latticeDist 0 z≤t:=C.inside_subset_box he; omega
  have yout:y∉C.inside:=by intro he; have f:latticeDist 0 y≤t:=C.inside_subset_box he; omega
  obtain ⟨a,ha,wa⟩:=walk_hits_circuit wz (C.val.center_mem_inside C.property.1.1) zout
  obtain ⟨b,hb,wb⟩:=walk_hits_circuit (w.mono inter_subset_left) inner yout
  exact ⟨y,iy,(((wa.trans ((C.val.walk_vertices ha hb).mono openC)).trans (walk_reverse wb)).trans (w.mono inter_subset_left))⟩

/-- A one-arm lower estimate at t+1 costs just five RSW occurrences to
reach L, uniformly in the microscopic and macroscopic scales and in p. -/
theorem StripWindow.propagate_origin_arm {p:Icc (0:ℝ) 1} {q:ℝ} {m t L J:ℕ}
    (S:StripWindow p q m) (hm:1≤m) (ht:20≤t) (hJ:20≤J) (long:t<L)
    (shape:L≤J*(t/4)) (width:L≤J*m) (circ:2*t≤J*m) :
    (siteLaw p).real (fullPlaneArm 0 (t+1))*(q^(2*J+1))^5 ≤
      (siteLaw p).real (fullPlaneArm 0 L) := by
  let a:=q^(2*J+1)
  have ap:0≤a:=pow_nonneg S.pos.le _
  have one: a^4 ≤ (siteLaw p).real (openSurroundingCircuit 0 t):=S.open_circuit hm _ ht hJ circ
  have two: a ≤ (siteLaw p).real (horizontalRect 0 0 L (t/4)):=S.horizontal hm _ _ (by omega) (by omega) shape width
  have hA:IncreasingColors (fullPlaneArm 0 (t+1)):=by
    rintro ω ν ⟨z,hz,w⟩ inc
    exact ⟨z,hz,w.mono (fun i hi=>inc i hi)⟩
  have fA:=finite_boxAround 0 (t+1)
  have fB:=finite_circuitTestBand 0 t
  have fC:=axisRectangle_finite 0 0 L (t/4)
  have lA:ReadsColors (boxAround 0 (t+1)) (fullPlaneArm 0 (t+1)):=by
    intro ω ν he
    exact reads_fullPlaneArm 0 (t+1) ω ν (fun _ hz=>he hz)
  have lB:=readsColors_openSurroundingCircuit 0 t
  have lC:=local_reads (local_horizontalRect 0 0 L (t/4))
  have hB:=openSurroundingCircuit_increasing 0 t
  have hC:=upper_increasing (upper_horizontalRect 0 0 L (t/4))
  have AB:=siteLaw_finite_harris p fA fB lA lB hA hB
  have join:ReadsColors (boxAround 0 (t+1)∪circuitTestBand 0 t) (fullPlaneArm 0 (t+1)∩openSurroundingCircuit 0 t):=by
    intro ω ν he
    exact and_congr (lA (show Set.EqOn ω ν (boxAround 0 (t+1)) from fun _ h=>he (Or.inl h)))
      (lB (show Set.EqOn ω ν (circuitTestBand 0 t) from fun _ h=>he (Or.inr h)))
  have ABC:=siteLaw_finite_harris p (fA.union fB) fC join lC (hA.inter hB) hC
  change _*a^5≤_
  rw [pow_succ,←mul_assoc]
  exact ((mul_le_mul ((mul_le_mul_of_nonneg_left one measureReal_nonneg).trans AB) two ap measureReal_nonneg).trans ABC).trans
    (measureReal_mono (extended_arm_subset ht long))

#print axioms StripWindow.propagate_origin_arm
end KiwiLean.R404.Triangular
