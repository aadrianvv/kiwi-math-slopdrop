import KiwiLean.R404.Dec23HeavyRimGeometry
import KiwiLean.R404.TriangularReservoirGridArmProbability
import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.Dec23CriticalMaxArm
/-! Honest annular independence and uniform increasing heavy-rim mass:
only the critical one-arm envelope and true fair site RSW enter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory Pivotal RectPivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical
def band (t:ℕ):Set Site:=(boxAround 0 (32*t))ᶜ ∩ boxAround 0 (640*t)
theorem finite_band (t:ℕ):(band t).Finite:=(finite_boxAround 0 _).subset inter_subset_right

theorem pocket_band {t:ℕ}(tp:0<t){z:Site}(h:latticeDist (pocket t) z≤32*t):z∈band t:=by
  have E:latticeDist 0 (pocket t)=96*t:=by simp [pocket,latticeDist,siteRadius,Int.natAbs_mul]
  have a:=latticeDist_triangle 0 z (pocket t)
  rw [E,latticeDist_comm z (pocket t)] at a
  have b:=latticeDist_triangle 0 (pocket t) z
  rw [E] at b
  change ¬latticeDist 0 z≤32*t ∧ latticeDist 0 z≤640*t
  omega

theorem a_bridge_reads {t:ℕ}(tp:0<t):ReadsColors (band t) (bridge t):=by
  apply (local_reads (local_horizontalRect ..)).mono
  intro z hz
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩:=hz
  change 96*(t:ℤ)≤z.1 at xl
  change z.1≤96*(t:ℤ)+((512*t:ℕ):ℤ) at xh
  change 0≤z.2 at yl
  change z.2≤0+(t:ℤ) at yh
  unfold band
  simp only [mem_inter_iff,mem_compl_iff,boxAround_eq_prod,mem_prod,mem_Icc]
  change ¬((0-_≤z.1 ∧ z.1≤0+_)∧(0-_≤z.2 ∧ z.2≤0+_)) ∧ (0-_≤z.1 ∧ z.1≤0+_) ∧ (0-_≤z.2 ∧ z.2≤0+_)
  omega

theorem trial_reads_and_increases {t:ℕ}(tp:0<t)(u:ℕ):
    ReadsColors (band t) (trial t u) ∧ IncreasingColors (trial t u):=by
  let A:=reservoirCore (pocket t) (8*t)
  let H:=SupportedColorTest.armCountTest A (3*(8*t)) u
  have rc:ReadsColors (band t) (openSurroundingCircuit 0 (512*t)):=by
    apply (readsColors_openSurroundingCircuit ..).mono
    intro z h
    obtain ⟨lo,hi⟩:=h
    change (512*t)/2≤latticeDist 0 z at lo
    change latticeDist 0 z≤512*t at hi
    change ¬latticeDist 0 z≤32*t ∧ latticeDist 0 z≤640*t
    omega
  have rd:ReadsColors (band t) (openSurroundingCircuit (pocket t) (8*t)):=by
    apply (readsColors_openSurroundingCircuit ..).mono
    exact fun _ h=>pocket_band tp ((show latticeDist _ _≤8*t from h.2).trans (by omega))
  have rh:ReadsColors (band t) H.event:=by
    intro w v eq
    apply Iff.of_eq
    apply H.reads
    intro z hz
    obtain ⟨y,hy,close⟩:=Finset.mem_biUnion.mp (show z∈A.biUnion (fun x=>(finite_boxAround x (3*(8*t))).toFinset) from hz)
    have core:=mem_reservoirCore.mp hy
    have d:latticeDist y z≤3*(8*t):=by simpa only [Set.Finite.mem_toFinset] using close
    apply eq
    exact pocket_band tp ((latticeDist_triangle _ y _).trans (by omega))
  constructor
  · intro w v eq
    exact and_congr (rc eq) (and_congr (rd eq) (and_congr (a_bridge_reads tp eq) (rh eq)))
  · intro w v h le
    exact ⟨openSurroundingCircuit_increasing _ _ h.1 le,openSurroundingCircuit_increasing _ _ h.2.1 le,
      upper_increasing (upper_horizontalRect ..) h.2.2.1 le,SupportedColorTest.armCountTest_increasing _ _ _ h.2.2.2 le⟩

theorem critical_pieces {t:ℕ}(wide:20≤t) {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∀{a g:ℝ},0<a→0<g→a≤(siteLaw critical).real (openSurroundingCircuit 0 (512*t))→
    a≤(siteLaw critical).real (openSurroundingCircuit (pocket t) (8*t))→g≤(siteLaw critical).real (bridge t)→
    a*(a*(g*((coreFirstConstant k)^2/(4*coreSecondConstant K))))≤
      (siteLaw critical).real (trial t (reservoirCoreThreshold k (8*t))):=by
  intro a g ap gp pC pD pB
  let q:=(coreFirstConstant k)^2/(4*coreSecondConstant K)
  let A:=reservoirCore (pocket t) (8*t)
  let H:=SupportedColorTest.armCountTest A (3*(8*t)) (reservoirCoreThreshold k (8*t))
  have count:q≤(siteLaw critical).real H.event:=reservoirCore_test_probability critical (pocket t) (by omega:0<8*t) K0 kp
    (fun x r hr _=>(arms x r hr).2) (fun x _=>(arms x _ (by omega)).1)
  have cq:0≤q:=div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (coreSecondConstant_pos _).le)
  let C:=openSurroundingCircuit 0 (512*t)
  let D:=openSurroundingCircuit (pocket t) (8*t)
  let E:=bridge t
  have rC:=readsColors_openSurroundingCircuit 0 (512*t)
  have rD:=readsColors_openSurroundingCircuit (pocket t) (8*t)
  have rE:=local_reads (local_horizontalRect (pocket t).1 0 (512*t) t)
  have rH:ReadsColors (H.sites:Set Site) H.event:=fun _ _ he=>Iff.of_eq (H.reads he)
  have iC:=openSurroundingCircuit_increasing 0 (512*t)
  have iD:=openSurroundingCircuit_increasing (pocket t) (8*t)
  have iE:=upper_increasing (upper_horizontalRect (pocket t).1 0 (512*t) t)
  have iH:=SupportedColorTest.armCountTest_increasing A (3*(8*t)) (reservoirCoreThreshold k (8*t))
  have andRead {U V:Set Site}{X Y:Set Config}(p:ReadsColors U X)(v:ReadsColors V Y):ReadsColors (U∪V) (X∩Y):=
    fun _ _ he=>and_congr (p (fun _ hx=>he (Or.inl hx))) (v (fun _ hx=>he (Or.inr hx)))
  have andInc {X Y:Set Config}(p:IncreasingColors X)(v:IncreasingColors Y):IncreasingColors (X∩Y):=
    fun _ _ h le=>⟨p h.1 le,v h.2 le⟩
  have fC:=finite_circuitTestBand 0 (512*t)
  have fD:=finite_circuitTestBand (pocket t) (8*t)
  have fE:=axisRectangle_finite (pocket t).1 0 (512*t) t
  have fH:=H.sites.finite_toSet
  have eh:=siteLaw_finite_harris critical fE fH rE rH iE iH
  have deh:=siteLaw_finite_harris critical fD (fE.union fH) rD (andRead rE rH) iD (andInc iE iH)
  have cdeh:=siteLaw_finite_harris critical fC (fD.union (fE.union fH)) rC (andRead rD (andRead rE rH)) iC (andInc iD (andInc iE iH))
  exact (mul_le_mul pC (mul_le_mul pD (mul_le_mul pB count cq measureReal_nonneg) (mul_nonneg gp.le cq) measureReal_nonneg)
    (mul_nonneg ap.le (mul_nonneg gp.le cq)) measureReal_nonneg).trans
    ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left eh measureReal_nonneg).trans deh) measureReal_nonneg).trans cdeh)

theorem true_majority_heavy_ring {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ ∀ t:ℕ,20≤t→∀p:Icc (0:ℝ) 1,(critical:ℝ)≤p→
       q≤(siteLaw p).real (trial t (reservoirCoreThreshold k (8*t))):=by
  obtain ⟨a,ap,ring⟩:=critical_record_rings
  obtain ⟨g,gp,rect⟩:=record_full_strip_bound
  have cq:0<(coreFirstConstant k)^2/(4*coreSecondConstant K):=div_pos (sq_pos_of_pos (coreFirstConstant_pos kp)) (mul_pos (by norm_num) (coreSecondConstant_pos _))
  refine ⟨_,mul_pos ap (mul_pos ap (mul_pos gp cq)),?_⟩
  intro t wide p cp
  have bridgeCap:g≤(siteLaw critical).real (bridge t):=(rect t (by omega)).trans
    ((move_horizontal critical (pocket t).1 0 (803*t) t).trans
      (measureReal_mono (crop_horizontal (by omega:0<512*t) (by omega:512*t≤803*t) le_rfl) (measure_ne_top _ _)))
  have starting:=critical_pieces wide K0 kp arms ap gp (ring _ _ (by omega)) (ring _ _ (by omega)) bridgeCap
  have localPair:=trial_reads_and_increases (by omega:0<t) (reservoirCoreThreshold k (8*t))
  have rr:Pivotal.ReadsSites (band t) (trial t (reservoirCoreThreshold k (8*t))):=fun _ _ h=>localPair.1 (fun z hz=>h z hz)
  exact starting.trans (rr.mono_prob (finite_band _) localPair.2 cp)

#print axioms true_majority_heavy_ring
end KiwiLean.R404.Triangular.HeavyRim
