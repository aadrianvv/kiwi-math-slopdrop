import KiwiLean.R404.TriangularGridOrient
import KiwiLean.R404.TriangularClosedCrossingBlocks
import KiwiLean.R404.TriangularSimpleCrossings

/-! R404 PROOF §4 (8), subcritical geometry: a large origin arm
forces, in one of four orientations, an exterior rectangle
crossing. The rectangle event is supported in its literal finite
box, disjoint from the initial arm test, so the two probabilities
multiply under actual triangular Bernoulli site percolation. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def localHorizontalCrossing (s : ℕ) : Set (attachmentRectangle s → Bool) :=
  {b | ∃ r : RectangleCrossing s, ∀ i, b ⟨r.path i,r.inside i⟩ = true}

theorem measurableSet_localHorizontalCrossing (s : ℕ) :
    MeasurableSet (localHorizontalCrossing s) := by
  let _ : Finite (attachmentRectangle s) := (finite_attachmentRectangle s).to_subtype
  exact (Set.to_countable _).measurableSet

theorem openHorizontalCrossing_eq_preimage_box (s : ℕ) :
    openHorizontalCrossing s = readColors (attachmentRectangle s) ⁻¹' localHorizontalCrossing s := by
  ext ω
  simp only [openHorizontalCrossing,localHorizontalCrossing,mem_preimage,mem_ofPred_eq,readColors]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,fun i => hr ⟨i,rfl⟩⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,fun x ⟨i,hx⟩ => hx ▸ hr i⟩

theorem innerBox_disjoint_attachmentRectangle {s L : ℕ} (h : L < s) :
    Disjoint (boxAround 0 L) (attachmentRectangle s) := by
  apply Set.disjoint_left.mpr
  intro x hx hQ
  change siteRadius (x-0) ≤ L at hx
  rw [sub_zero] at hx
  have hx' : x.1.natAbs ≤ L := (max_le_iff.mp hx).1
  have hQ' : (s : ℤ) ≤ x.1 := hQ.1.1
  omega

theorem measureReal_innerArm_inter_openHorizontalCrossing_eq {s L : ℕ} (h : L < s)
    (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real (fullPlaneArm 0 L ∩ openHorizontalCrossing s) =
      (siteLaw p).real (fullPlaneArm 0 L) * (siteLaw p).real (openHorizontalCrossing s) := by
  have hInd := iIndepFun.indepFun_set (boxAround 0 L) (attachmentRectangle s)
    (innerBox_disjoint_attachmentRectangle h) (independent_site_bits p) (fun z => measurable_pi_apply z)
  rw [fullPlaneArm_eq_preimage_box,openHorizontalCrossing_eq_preimage_box]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact hInd.meas_inter ⟨_,measurableSet_localBoxArm 0 L,rfl⟩
    ⟨_,measurableSet_localHorizontalCrossing s,rfl⟩

theorem largeRadius_subset_oriented_innerArm_openCrossing {s L : ℕ}
    (hs : 0 < s) (hL : 0 < L) (hLs : L ≤ 4*s) :
    {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} ⊆ ⋃ swap : Bool, ⋃ turn : Bool,
      orientConfig swap turn ⁻¹' (fullPlaneArm 0 L ∩ openHorizontalCrossing s) := by
  intro ω hω
  obtain ⟨swap,turn,r,hr⟩ := radius_arm_contains_rectangleCrossing hs hω
  refine mem_iUnion.mpr ⟨swap,mem_iUnion.mpr ⟨turn,?_,r,?_⟩⟩
  · rw [origin_fullPlaneArm_eq_radius hL]
    change (L : ℝ≥0∞) ≤ clusterRadius (orientConfig swap turn ω)
    rw [clusterRadius_orientConfig]
    exact (by exact_mod_cast hLs : (L : ℝ≥0∞) ≤ (4*s : ℕ)).trans hω
  · intro x hx
    have hc := (originCluster_orientConfig_iff swap turn).mpr (hr x hx)
    exact (mem_originCluster_iff_walk.mp hc).target_mem

theorem measureReal_largeRadius_le_four_arm_mul_crossing {s L : ℕ}
    (hL : 0 < L) (hLs : L < s) (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} ≤
      4 * (siteLaw p).real (fullPlaneArm 0 L) * (siteLaw p).real (openHorizontalCrossing s) := by
  let A := fullPlaneArm 0 L ∩ openHorizontalCrossing s
  have hA : MeasurableSet A := (measurableSet_fullPlaneArm 0 L).inter (measurableSet_openHorizontalCrossing s)
  have hMp (swap turn : Bool) : (siteLaw p).real (orientConfig swap turn ⁻¹' A) = (siteLaw p).real A := by
    have hm := measurePreserving_orientConfig swap turn p
    rw [← map_measureReal_apply hm.measurable hA,hm.map_eq]
  have hs : 0 < s := by omega
  calc
    _ ≤ (siteLaw p).real (⋃ swap : Bool, ⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_mono (largeRadius_subset_oriented_innerArm_openCrossing hs hL (by omega))
    _ ≤ ∑ swap : Bool, (siteLaw p).real (⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ swap : Bool, ∑ turn : Bool, (siteLaw p).real (orientConfig swap turn ⁻¹' A) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ = 4 * (siteLaw p).real A := by simp [hMp]; ring
    _ = _ := by
      rw [show (siteLaw p).real A = _ from measureReal_innerArm_inter_openHorizontalCrossing_eq hLs p]
      ring

theorem measureReal_terminalShell_le_four_arm_mul_crossing {s L : ℕ} {u : ℝ}
    (hu : ((4*s : ℕ) : ℝ) ≤ u) (hL : 0 < L) (hLs : L < s) (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real (terminalShell clusterRadius u) ≤
      4 * (siteLaw p).real (fullPlaneArm 0 L) * (siteLaw p).real (openHorizontalCrossing s) := by
  refine (measureReal_mono ?_).trans (measureReal_largeRadius_le_four_arm_mul_crossing hL hLs p)
  intro ω hω
  have hh := (ENNReal.ofReal_le_ofReal hu).trans hω.1
  simpa only [mem_ofPred_eq,ENNReal.ofReal_natCast] using hh

#print axioms measureReal_innerArm_inter_openHorizontalCrossing_eq
#print axioms measureReal_largeRadius_le_four_arm_mul_crossing
#print axioms measureReal_terminalShell_le_four_arm_mul_crossing

end KiwiLean.R404.Triangular
