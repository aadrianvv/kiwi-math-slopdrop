import KiwiLean.R404.Dec23MicroscopicArmFlags

/-! No continuum cluster-matching premise: in an actually selected lattice component spanning distance twice the microscopic radius, every occupied site passes its own arm flag. The only possible error on replacing those microscopic flags by the common critical ones lies in the globally counted disagreement set. This holds pointwise even when the frame, component and anchors were chosen by inspecting every label. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Metric Real KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem flag_of_path_to_distance {v:ArmLabels} {p:Icc (0:ℝ) 1} {x y:Site} {r:ℝ}
    (path:Walk (openSites (shortcutThresholdConfig p v)) x y)
    (far:r≤dist (equilateral x) (equilateral y)):v∈siteArmFlag p r x:=by
  let ω:=shortcutThresholdConfig p v
  have P:Walk (openSites (shiftConfig x ω)) 0 (-x+y):=by
    have H:=path.add_left (-x) (V:=openSites (shiftConfig x ω)) (fun z hz=>by
      change ω (x+(-x+z))=true
      simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω z=true from hz))
    simpa only [neg_add_cancel] using H
  refine ⟨-x+y,mem_originCluster_iff_walk.mpr P,?_⟩
  have e:equilateral (-x+y)+equilateral x=equilateral y:=by rw [←equilateral_add];congr 1;abel
  simpa only [euclideanRadius,eq_sub_of_add_eq e,←dist_eq_norm,dist_comm (equilateral y)] using far

theorem component_passes_local_arm {v:ArmLabels} {p:Icc (0:ℝ) 1} {U:Set Site}
    (op:U⊆openSites (shortcutThresholdConfig p v)) {a b x z:Site} {r:ℝ}
    (A:Walk U x a) (B:Walk U x b) (Z:Walk U x z) (diam:2*r≤dist (equilateral a) (equilateral b)):
    v∈siteArmFlag p r z:=by
  by_cases far:r≤dist (equilateral z) (equilateral a)
  · exact flag_of_path_to_distance ((Z.symm.trans A).mono op) far
  · apply flag_of_path_to_distance ((Z.symm.trans B).mono op)
    have T:=dist_triangle (equilateral a) (equilateral z) (equilateral b)
    rw [dist_comm (equilateral a) (equilateral z)] at T
    linarith only [T,diam,lt_of_not_ge far]

theorem component_count_via_critical_flags (W:Finset Site) {v:ArmLabels} {p:Icc (0:ℝ) 1} {U:Set Site}
    (op:U⊆openSites (shortcutThresholdConfig p v)) {a b x:Site} {r:ℝ}
    (A:Walk U x a) (B:Walk U x b) (diam:2*r≤dist (equilateral a) (equilateral b)):
    |((W.filter (fun z=>Walk U x z)).card:ℝ)-
       maskedArmCount W (fun _=>{z|Walk U x z}) critical r v|≤flippedSiteCount W p critical r v:=by
  have eq:maskedArmCount W (fun _=>{z|Walk U x z}) p r v=((W.filter (fun z=>Walk U x z)).card:ℝ):=by
    unfold maskedArmCount
    calc _ = ∑ z∈W,if Walk U x z then (1:ℝ) else 0:=by
              apply Finset.sum_congr rfl
              intro z _
              by_cases Z:Walk U x z
              · simp only [Set.mem_ofPred_eq,Z,ite_true,Set.indicator_of_mem (component_passes_local_arm op A B Z diam)]
              · simp only [Set.mem_ofPred_eq,Z,ite_false]
         _ = ∑ _z∈W.filter (fun z=>Walk U x z),(1:ℝ):=by rw [Finset.sum_filter]
         _ = _:=by simp
  rw [←eq]
  exact masked_arm_area_difference W _ p critical r v

#print axioms component_passes_local_arm
#print axioms component_count_via_critical_flags
end KiwiLean.R404.Triangular.RecordCross
end

