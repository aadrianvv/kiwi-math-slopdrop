import KiwiLean.R404.Dec23GPSDyadicZones

/-! A true finite-volume three-zone nonlinear estimate, including the
microscopic shells. Its left-hand side is the difference of the *actual*
developing four-arm event and the unmarked static middle-annulus
event. Its right-hand side consists solely of probability products of
smaller literal developing four-arm events at disjoint supports. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def middleSites (S T : ℕ) := (finite_band 0 S T).toFinset
def shellFee (p q : Bias) (j : Site) (d s t : ℕ) : ℝ :=
  let P := ((siteLaw p).prod (siteLaw q)).real
  if 16≤d then q.val * P (armZone 0 s (d/8)) * P (armZone j 0 (d/8)) * P (armZone 0 (4*d) t)
  else q.val * P (armZone 0 (4*d) t)

theorem site_firing (p q : Bias) (j : Site) : ((siteLaw p).prod (siteLaw q)).real (firing j)=q.val := by
  have meas : MeasurableSet {w:Config|w j=true} := (measurable_pi_apply j) (measurableSet_singleton true)
  change ((siteLaw p).prod (siteLaw q)).real (Prod.snd ⁻¹' {w:Config|w j=true})=_
  rw [←map_measureReal_apply measurable_snd meas,Measure.map_snd_prod,measure_univ,one_smul]
  change (siteLaw q).real ((fun w=>w j) ⁻¹' ({true}:Set Bool))=_
  rw [←map_measureReal_apply (measurable_pi_apply j) (measurableSet_singleton true),siteLaw,Measure.infinitePi_map_eval,
    bernoulliMeasure_real_apply q (measurableSet_singleton true)]
  simp

theorem finite_three_zone_recurrence {s S t T : ℕ} (st : 4*s≤S) (op : 1≤T) (out : 4*T<t)
    (level : middleSites S T→ℕ)
    (scale : ∀j:middleSites S T,level j≤latticeDist 0 j ∧ latticeDist 0 j≤2*level j)
    (p q : Bias) :
    ((siteLaw p).prod (siteLaw q)).real {b : Config×Config |
      wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)} ≤
      ∑j : middleSites S T,shellFee p q j (level j) s t := by
  let μ:=(siteLaw p).prod (siteLaw q)
  let A (j:middleSites S T) : PairEvent :=
    if 16≤level j then ((firing j ∩ armZone 0 s (level j/8))∩armZone j 0 (level j/8))∩armZone 0 (4*level j) t
    else firing j ∩ armZone 0 (4*level j) t
  have pos : 1≤t := by omega
  have shell (j:middleSites S T) : S<latticeDist 0 j ∧ latticeDist 0 j≤T := by
    have mem : j.val∈band 0 S T := (finite_band 0 S T).mem_toFinset.mp j.prop
    exact ⟨lt_of_not_ge mem.2,mem.1⟩
  have cover : {b : Config×Config | wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)} ⊆ ⋃j,A j := by
    rintro ⟨w,act⟩ ⟨arms,none⟩
    obtain ⟨z,zs,enabled,v,v',diff,off,pv,pv',hit,fail⟩:=expose_annulus (by omega : s≤S) op (by omega : T≤t) arms none
    let j : middleSites S T:=⟨z,(finite_band 0 S T).mem_toFinset.mpr zs⟩
    have info:=scale j;have place:=shell j
    refine mem_iUnion.mpr ⟨j,?_⟩
    by_cases b : 16≤level j
    · obtain ⟨room,safe,away⟩:=mesh_halo (j:=j) b info.1 info.2 (by omega : 2*s≤level j) (by omega : 4*level j<t)
      obtain ⟨one,two,three⟩:=exposed_three_tests (j:=j) (l:=level j/8) (H:=4*level j) (by omega : 2≤level j/8)
        (by omega) (by omega) (by omega) room safe away diff off pv pv' hit fail
      rw [A,ite_eq_left b]
      exact (show (w,act)∈((firing j ∩ armZone 0 s (level j/8))∩armZone j 0 (level j/8))∩armZone 0 (4*level j) t from ⟨⟨⟨enabled,one⟩,two⟩,three⟩)
    · rw [A,ite_eq_right b]
      exact ⟨enabled,wildcard_crop (by omega : s≤4*level j) pos le_rfl arms⟩
  refine ((measureReal_mono (μ:=μ) cover).trans (measureReal_iUnion_fintype_le A)).trans_eq (Finset.sum_congr rfl fun j _=>?_)
  have info:=scale j
  by_cases b : 16≤level j
  · rw [A,shellFee,ite_eq_left b,ite_eq_left b]
    exact four_zones b info.1 info.2 p q
  · rw [A,shellFee,ite_eq_right b,ite_eq_right b]
    have dis : Disjoint {j.val} (band 0 (4*level j) t) := disjoint_left.mpr fun z h hz=> by
      have e : z=j.val := h
      exact hz.2 (show latticeDist 0 z≤4*level j by rw [e];omega)
    rw [disjoint_pair_price p q (finite_singleton _) (finite_band _ _ _) dis (read_firing j) (read_band _ _ _),site_firing]
#print axioms finite_three_zone_recurrence
end KiwiLean.R404.Triangular.GPSLocal
