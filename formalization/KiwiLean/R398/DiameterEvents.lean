import KiwiLean.R398.PlanarProjection

/-! Literal diameter and polygon exit events for the shared triangular site
model. Using the extended diameter makes sense before proving almost sure
finiteness. Thresholds below use strict inequalities throughout. -/

namespace KiwiLean.R398

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def critical : Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
abbrev criticalLaw : Measure Config := siteLaw critical

def oneArmExponent : ℝ := 5/48

theorem oneArmExponent_pos : 0 < oneArmExponent := by norm_num [oneArmExponent]
theorem oneArmExponent_le_one : oneArmExponent ≤ 1 := by norm_num [oneArmExponent]

/-- At a closed origin the convention is the singleton, not the empty cluster. -/
def centeredCluster (ω : Config) : Set Site := insert 0 (originCluster ω)

theorem centeredCluster_of_closed {ω : Config} (h : ω 0 = false) :
    centeredCluster ω = {0} := by simp [centeredCluster,originCluster_empty_of_closed h]

theorem centeredCluster_of_open {ω : Config} (h : ω 0 = true) :
    centeredCluster ω = originCluster ω := by
  exact insert_eq_of_mem ((origin_mem_iff ω).mpr h)

@[simp] theorem zero_mem_centeredCluster (ω : Config) : 0 ∈ centeredCluster ω :=
  mem_insert _ _

theorem measurableSet_mem_centeredCluster (x : Site) :
    MeasurableSet {ω | x ∈ centeredCluster ω} := by
  by_cases h : x=0
  · have he : {ω | x ∈ centeredCluster ω} = univ := by ext ω; simp [h]
    rw [he]
    exact MeasurableSet.univ
  · simpa only [centeredCluster,mem_insert_iff,h,false_or] using
      measurableSet_mem_originCluster x

@[simp] theorem equilateral_zero : equilateral 0 = (0:Plane) := by
  apply norm_eq_zero.mp
  exact euclideanRadius_zero

def euclideanCluster (ω : Config) : Set Plane := equilateral '' centeredCluster ω

def euclideanDiameter (ω : Config) : ℝ≥0∞ := Metric.ediam (euclideanCluster ω)

def diameterEvent (r : ℝ) : Set Config :=
  {ω | ∃ x ∈ centeredCluster ω, ∃ y ∈ centeredCluster ω,
    r < ‖equilateral x - equilateral y‖}

theorem mem_diameterEvent {ω : Config} {r : ℝ} (hr : 0 ≤ r) :
    ω ∈ diameterEvent r ↔ ENNReal.ofReal r < euclideanDiameter ω := by
  rw [← not_le,euclideanDiameter,Metric.ediam_le_iff]
  push Not
  constructor
  · rintro ⟨x,hx,y,hy,hd⟩
    exact ⟨equilateral x,mem_image_of_mem _ hx,equilateral y,mem_image_of_mem _ hy,by
      rwa [edist_dist,dist_eq_norm,ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hd)]⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hd⟩
    refine ⟨x,hx,y,hy,lt_of_not_ge ?_⟩
    intro hl
    apply hd.not_ge
    rw [edist_dist,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hl

theorem measurableSet_diameterEvent (r : ℝ) : MeasurableSet (diameterEvent r) := by
  have he : diameterEvent r =
      ⋃ p : {p : Site × Site // r < ‖equilateral p.1-equilateral p.2‖},
        {ω | p.val.1 ∈ centeredCluster ω} ∩ {ω | p.val.2 ∈ centeredCluster ω} := by
    ext ω
    constructor
    · rintro ⟨x,hx,y,hy,hxy⟩
      exact mem_iUnion.mpr ⟨⟨(x,y),hxy⟩,hx,hy⟩
    · intro h
      rcases mem_iUnion.mp h with ⟨⟨⟨x,y⟩,hxy⟩,hx,hy⟩
      exact ⟨x,hx,y,hy,hxy⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => (measurableSet_mem_centeredCluster p.val.1).inter
    (measurableSet_mem_centeredCluster p.val.2)

def projectHit (n : ℕ) (i : Dir n) (r : ℝ) : Set Config :=
  {ω | ∃ x ∈ centeredCluster ω, r < project (angle n i) (equilateral x)}

def netPolygon (n : ℕ) (t : Dir n → ℝ) : Set Plane :=
  {x | ∀ i, project (angle n i) x < t i}

def polygonHit (n : ℕ) (u : Dir n → ℝ) : Set Config := ⋃ i, projectHit n i (u i)

theorem measurableSet_projectHit (n : ℕ) (i : Dir n) (r : ℝ) :
    MeasurableSet (projectHit n i r) := by
  have he : projectHit n i r =
      ⋃ x : {x : Site // r < project (angle n i) (equilateral x)},
        {ω | x.val ∈ centeredCluster ω} := by
    ext ω
    simp [projectHit,and_comm]
  rw [he]
  exact MeasurableSet.iUnion fun x => measurableSet_mem_centeredCluster x

theorem measurableSet_polygonHit (n : ℕ) (u : Dir n → ℝ) : MeasurableSet (polygonHit n u) :=
  MeasurableSet.iUnion fun i => measurableSet_projectHit n i (u i)

theorem projectHit_antitone (n : ℕ) (i : Dir n) : Antitone (projectHit n i) :=
  fun _ _ hab _ ⟨x,hx,ht⟩ => ⟨x,hx,hab.trans_lt ht⟩

theorem projectHit_subset_diameterEvent (n : ℕ) (i : Dir n) (r : ℝ) :
    projectHit n i r ⊆ diameterEvent r := by
  rintro ω ⟨x,hx,hlt⟩
  refine ⟨x,hx,0,zero_mem_centeredCluster ω,?_⟩
  simpa only [equilateral_zero,sub_zero] using hlt.trans_le (project_le_norm _ _)

theorem polygonHit_subset_diameterEvent (n : ℕ) (r : ℝ) :
    polygonHit n (fun _ => r) ⊆ diameterEvent r := by
  intro ω h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact projectHit_subset_diameterEvent n i r hi

theorem diameterEvent_subset_polygonHit {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    diameterEvent ((2 / shrink n)*r) ⊆ polygonHit n (fun _ => r) := by
  rintro ω ⟨x,hx,y,hy,hr⟩
  obtain ⟨i,hi⟩ := exists_project_ge (n := n) (by omega) (equilateral x-equilateral y)
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have hh : 2*r < project (angle n i) (equilateral x) +
      project (angle n (opposite n i)) (equilateral y) := by
    rw [project_opposite,← sub_eq_add_neg,← project_sub]
    apply lt_of_lt_of_le _ hi
    calc
      _ = shrink n * ((2 / shrink n)*r) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hr hc
  by_cases hix : r < project (angle n i) (equilateral x)
  · exact mem_iUnion.mpr ⟨i,x,hx,hix⟩
  · exact mem_iUnion.mpr ⟨opposite n i,y,hy,by linarith⟩

/-- The non-strict Euclidean arm used in the lattice proof can be compared
without losing the strict endpoint convention for diameter. -/
theorem euclideanArm_add_one_subset_diameterEvent (r : ℝ) :
    {ω | EuclideanArm (r+1) ω} ⊆ diameterEvent r := by
  rintro ω ⟨x,hx,h⟩
  exact ⟨x,Or.inr hx,0,zero_mem_centeredCluster ω,by
    simp only [equilateral_zero,sub_zero]
    exact (by linarith : r < r+1).trans_le h⟩

theorem diameterEvent_subset_euclideanArm {r : ℝ} (hr : 0 ≤ r) :
    diameterEvent r ⊆ {ω | EuclideanArm (r/2) ω} := by
  rintro ω ⟨x,hx,y,hy,hd⟩
  have h := hd.trans_le (norm_sub_le (equilateral x) (equilateral y))
  have hg (z : Site) (hz : z ∈ centeredCluster ω) (hgt : r/2 < euclideanRadius z) :
      EuclideanArm (r/2) ω := by
    refine ⟨z,?_,hgt.le⟩
    rcases hz with hz | hz
    · subst z
      rw [euclideanRadius_zero] at hgt
      linarith
    · exact hz
  by_cases hx' : r/2 < euclideanRadius x
  · exact hg x hx hx'
  · apply hg y hy
    change r/2 < ‖equilateral y‖
    change ¬r/2 < ‖equilateral x‖ at hx'
    linarith

end
end KiwiLean.R398
