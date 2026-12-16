import KiwiLean.R398.ArmDisk

/-!
# Measurability, positivity and boundary comparison for the actual site law
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

theorem boundary_local {U : Set Site} {ω ν : Config} (same : ∀ x ∈ U, ω x = ν x) :
    BoundaryArm U ω ↔ BoundaryArm U ν := by
  have eq : openSites ω ∩ U = openSites ν ∩ U := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  unfold BoundaryArm
  rw [eq]

theorem boundary_measurable (U : Set Site) : MeasurableSet {ω | BoundaryArm U ω} := by
  classical
  let cut : Config → Config := fun ω s => if s ∈ U then ω s else false
  have hc : Measurable cut := by
    apply Measurable.of_eval
    intro x
    by_cases h : x ∈ U
    · simpa only [cut,ite_eq_left h] using (measurable_pi_apply x : Measurable (fun ω : Config => ω x))
    · simp only [cut,ite_eq_right h];exact measurable_const
  have eq (ω : Config) : openSites (cut ω) = openSites ω ∩ U := by
    ext x
    by_cases h : x ∈ U <;> simp [openSites,cut,h]
  let B := {x | x ∈ U ∧ ∃ y ∉ U, adjacent x y}
  have pull : {ω | BoundaryArm U ω} = ⋃ x : B, cut ⁻¹' {ν | x.val ∈ originCluster ν} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_preimage,mem_originCluster_iff_walk,eq]
    constructor
    · rintro ⟨x,hx,w,e⟩
      exact ⟨⟨x,hx,e⟩,w⟩
    · rintro ⟨x,w⟩
      exact ⟨x,x.property.1,w,x.property.2⟩
  rw [pull]
  exact MeasurableSet.iUnion fun x => (measurableSet_mem_originCluster x.val).preimage hc

theorem all_open (S : Finset Site) :
    (siteLaw critical).real ((S : Set Site).pi (fun _ => ({true} : Set Bool))) =
      (1/2:ℝ)^S.card := by
  rw [measureReal_def,siteLaw,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true),
    ENNReal.toReal_prod]
  have p := bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) critical
    (measurableSet_singleton true) (mem_singleton true) (by simp)
  have e : (bernoulliMeasure true false critical {true}).toReal = 1/2 := p
  simp only [e,Finset.prod_const]

theorem arm_pos {U : Set Site} (dom : Domain U) : 0 < armProb U := by
  classical
  obtain ⟨finite,zero,walks,_⟩ := dom
  let S := finite.toFinset
  have mem (x : Site) : x ∈ S ↔ x ∈ U := by simp [S]
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image S euclideanRadius ⟨0,(mem 0).mpr zero⟩
  obtain ⟨y,e,lt⟩ := outward x
  have xU := (mem x).mp hx
  have outside : y ∉ U := fun h => lt.not_ge (maximal y ((mem y).mpr h))
  have sub : (S : Set Site).pi (fun _ => ({true} : Set Bool)) ⊆ {ω | BoundaryArm U ω} := by
    intro ω h
    refine ⟨x,xU,(walks x xU).mono ?_,y,outside,e⟩
    exact fun s hs => ⟨h s ((mem s).mpr hs),hs⟩
  have p : 0 < (siteLaw critical).real ((S : Set Site).pi (fun _ => ({true} : Set Bool))) := by
    rw [all_open];positivity
  exact p.trans_le (measureReal_mono sub)

theorem disk_lower {r : ℝ} : armProb (disk (r+1)) ≤ diskProb r := by
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨x,hx,_,y,hy,e⟩ := boundary_mem h
  have ge : r+1 < euclideanRadius y := lt_of_not_ge hy
  exact ⟨x,hx,by linarith [adjacent_euclideanRadius_le e]⟩

theorem disk_upper {r : ℝ} (rp : 1 ≤ r) : diskProb r ≤ armProb (disk (r-1)) := by
  refine measureReal_mono ?_
  rintro ω ⟨x,hx,le⟩
  apply boundary_of_exit (disk_zero (sub_nonneg.mpr rp)) hx
  exact fun h => (show r ≤ r-1 from le.trans h).not_gt (by linarith)

end
end KiwiLean.R398.Arm
