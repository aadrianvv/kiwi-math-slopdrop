import KiwiLean.R404.Dec23DyadicVolumeEvent
import KiwiLean.R404.Dec23MovingRadiusArms
import KiwiLean.R404.TriangularVolumeFactorialMoment

/-! A genuinely finite-coordinate, sealed mass test. At any p its error
costs only a *finite* escaping cluster, never the infinite supercritical
component. The critical error after scaling is O(A^-5/48) for a box
of radius ceil(A n^(48/91)). -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical

def sealedDyadicMassBand (n m:ℕ):Set Config:=dyadicFiniteVolumeBand n∩(fullPlaneArm 0 m)ᶜ

theorem sealed_band_reads (n:ℕ) {m:ℕ} (mp:0<m):
    EventReads (finite_boxAround 0 m).toFinset (sealedDyadicMassBand n m):=by
  intro ω ν he
  apply propext
  have arm:=Iff.of_eq (reads_arm_ball 0 m he)
  change ω∈dyadicFiniteVolumeBand n ∧ ω∉fullPlaneArm 0 m ↔ ν∈dyadicFiniteVolumeBand n ∧ ν∉fullPlaneArm 0 m
  by_cases h:ω∈fullPlaneArm 0 m
  · simp only [h,arm.mp h,not_true_eq_false,and_false]
  · have hn:ν∉fullPlaneArm 0 m:=fun hh=>h (arm.mpr hh)
    have small (ξ:Config) (hh:ξ∉fullPlaneArm 0 m):originCluster ξ⊆boxAround 0 m:=by
      rw [origin_fullPlaneArm_eq_radius mp] at hh
      have sub:=originCluster_subset_box_of_radius_le (Nat.cast_nonneg m) (show clusterRadius ξ≤ENNReal.ofReal (m:ℝ) by
        simpa only [ENNReal.ofReal_natCast] using (lt_of_not_ge hh).le)
      simpa only [latticeBox_nat_eq_boxAround] using sub
    have same:Set.EqOn ω ν (boxAround 0 m):=by simpa only [Set.Finite.coe_toFinset] using he
    have E:openSites ω∩boxAround 0 m=openSites ν∩boxAround 0 m:=by
      ext z
      exact ⟨fun ⟨op,inside⟩=>⟨(same inside).symm.trans op,inside⟩,
             fun ⟨op,inside⟩=>⟨(same inside).trans op,inside⟩⟩
    have loc (ξ:Config) (hh:ξ∉fullPlaneArm 0 m) (x:Site):x∈originCluster ξ↔Walk (openSites ξ∩boxAround 0 m) 0 x:=
      ⟨fun hx=>(mem_originCluster_iff_walk.mp hx).restrict_of_component
            (fun _ hw=>small ξ hh (mem_originCluster_iff_walk.mpr hw)),
       fun hw=>mem_originCluster_iff_walk.mpr (hw.mono inter_subset_left)⟩
    have ox:originCluster ω=originCluster ν:=by ext x;rw [loc ω h x,loc ν hn x,E]
    have vol:clusterVolume ω=clusterVolume ν:=congrArg Set.encard ox
    simp only [dyadicFiniteVolumeBand,mem_ofPred_eq,vol,h,hn,not_false_eq_true,and_true]

/-- Every bad configuration has a finite full volume. Thus this bound remains
valid even at a supercritical p with a macroscopic infinite component. -/
theorem finite_band_minus_sealed_le (p:Icc (0:ℝ) 1) (n:ℕ) {m:ℕ} (mp:0<m):
    0≤(siteLaw p).real (dyadicFiniteVolumeBand n)-(siteLaw p).real (sealedDyadicMassBand n m) ∧
    (siteLaw p).real (dyadicFiniteVolumeBand n)-(siteLaw p).real (sealedDyadicMassBand n m)≤
      (siteLaw p).real (terminalShell clusterRadius (m:ℝ)):=by
  constructor
  · exact sub_nonneg.mpr (measureReal_mono inter_subset_left (measure_ne_top _ _))
  · have sub:dyadicFiniteVolumeBand n⊆sealedDyadicMassBand n m∪terminalShell clusterRadius (m:ℝ):=by
      intro ω hw
      by_cases arm:ω∈fullPlaneArm 0 m
      · right
        rw [origin_fullPlaneArm_eq_radius mp] at arm
        change (m:ℝ≥0∞)≤clusterRadius ω at arm
        refine ⟨by simpa only [ENNReal.ofReal_natCast] using arm,?_⟩
        exact (finite_radius_iff_finite_volume ω).mpr (ne_top_of_lt (hw.2.trans_le le_top))
      · exact Or.inl ⟨hw,arm⟩
    exact sub_le_iff_le_add'.mpr ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le ..))

theorem critical_sealed_band_cutoff_from_disk {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ K:ℝ,0<K ∧ ∀ {A:ℝ},0<A→∀ {n:ℕ},0<n→
      let m:=⌈A*(n:ℝ)^(1/volumeExponent)⌉₊
      (n:ℝ)^(5/91:ℝ)*|(siteLaw critical).real (dyadicFiniteVolumeBand n)-(siteLaw critical).real (sealedDyadicMassBand n m)|≤
        K*A^(-armExponent):=by
  obtain ⟨K,b,Kp,_bp,arms⟩:=critical_box_arms_from_disk_limit hc disk
  refine ⟨K,Kp,?_⟩
  intro A Ap n np m
  let R:=(n:ℝ)^(1/volumeExponent)
  have rp:0<R:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have low:A*R≤(m:ℝ):=Nat.le_ceil _
  have mp:0<m:=by exact_mod_cast ((mul_pos Ap rp).trans_le low)
  obtain ⟨non,prob⟩:=finite_band_minus_sealed_le critical n mp
  have esc:(siteLaw critical).real (terminalShell clusterRadius (m:ℝ)) ≤ K*(m:ℝ)^(-armExponent):=
    (measureReal_mono (fun ω h=>by change (m:ℝ≥0∞)≤clusterRadius ω;simpa only [ENNReal.ofReal_natCast] using h.1) (measure_ne_top _ _)).trans (arms m mp).2
  have w: R^(-armExponent)=(n:ℝ)^(-(5/91:ℝ)):=by
    dsimp only [R];rw [←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num [armExponent,volumeExponent]
  have scale: (n:ℝ)^(5/91:ℝ)*R^(-armExponent)=1:=by
    rw [w,←Real.rpow_add (Nat.cast_pos.mpr np),add_neg_cancel,Real.rpow_zero]
  rw [abs_of_nonneg non]
  calc _ ≤ (n:ℝ)^(5/91:ℝ)*(K*(A*R)^(-armExponent)):=mul_le_mul_of_nonneg_left
          ((prob.trans esc).trans (mul_le_mul_of_nonneg_left
             (Real.rpow_le_rpow_of_nonpos (mul_pos Ap rp) low (by norm_num [armExponent])) Kp.le)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
       _ = (K*A^(-armExponent))*((n:ℝ)^(5/91:ℝ)*R^(-armExponent)):=by rw [Real.mul_rpow Ap.le rp.le];ring
       _ = _:=by rw [scale,mul_one]

#print axioms sealed_band_reads
#print axioms finite_band_minus_sealed_le
#print axioms critical_sealed_band_cutoff_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
