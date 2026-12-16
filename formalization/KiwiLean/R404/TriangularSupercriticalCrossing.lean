import KiwiLean.R404.TriangularClosedExteriorWalk
import KiwiLean.R404.TriangularLargeArmCrossing

/-! R404 PROOF §4 (8): a finite shell forces, after one of four
lattice symmetries, a closed short-direction crossing of an exterior
rectangle of fixed aspect ratio. Its colors are genuinely disjoint
from the actual initial open arm test. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def wideClosedRectangle (s : ℕ) : Set Site :=
  Icc (s : ℤ) (2*(s : ℤ)) ×ˢ Icc (-(8*(s : ℤ))) (8*(s : ℤ))

def wideClosedCrossing (s : ℕ) : Set Config :=
  {ω | ∃ u v : Site, u.1 = (s : ℤ) ∧ v.1 = 2*(s : ℤ) ∧
    Walk ({z | ω z = false} ∩ wideClosedRectangle s) u v}

private def localWideClosedCrossing (s : ℕ) : Set (wideClosedRectangle s → Bool) :=
  {a | ∃ u v : Site, u.1 = (s : ℤ) ∧ v.1 = 2*(s : ℤ) ∧
    Walk {z | ∃ hz : z ∈ wideClosedRectangle s, a ⟨z,hz⟩ = false} u v}

private theorem finite_wideClosedRectangle (s : ℕ) : (wideClosedRectangle s).Finite :=
  (finite_Icc _ _).prod (finite_Icc _ _)

private theorem measurableSet_localWideClosedCrossing (s : ℕ) :
    MeasurableSet (localWideClosedCrossing s) := by
  let _ : Finite (wideClosedRectangle s) := (finite_wideClosedRectangle s).to_subtype
  exact (Set.to_countable _).measurableSet

private theorem wideClosedCrossing_eq_preimage_box (s : ℕ) :
    wideClosedCrossing s = readColors (wideClosedRectangle s) ⁻¹' localWideClosedCrossing s := by
  have he (ω : Config) : ({z | ω z = false} ∩ wideClosedRectangle s) =
      {z | ∃ hz : z ∈ wideClosedRectangle s, readColors (wideClosedRectangle s) ω ⟨z,hz⟩ = false} := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,readColors,exists_prop]
    exact and_comm
  ext ω
  rw [mem_preimage,wideClosedCrossing,mem_ofPred_eq,localWideClosedCrossing,mem_ofPred_eq]
  rw [he]

theorem measurableSet_wideClosedCrossing (s : ℕ) : MeasurableSet (wideClosedCrossing s) := by
  rw [wideClosedCrossing_eq_preimage_box]
  exact (measurableSet_localWideClosedCrossing s).preimage
    (Measurable.of_eval (fun z => measurable_pi_apply z.1))

private theorem innerBox_disjoint_wideClosedRectangle {s L : ℕ} (h : L < s) :
    Disjoint (boxAround 0 L) (wideClosedRectangle s) := by
  apply Set.disjoint_left.mpr
  intro x hx hQ
  change siteRadius (x-0) ≤ L at hx
  rw [sub_zero] at hx
  have hx' : x.1.natAbs ≤ L := (max_le_iff.mp hx).1
  have hQ' : (s : ℤ) ≤ x.1 := hQ.1.1
  omega

theorem measureReal_innerArm_inter_wideClosedCrossing_eq {s L : ℕ} (h : L < s)
    (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real (fullPlaneArm 0 L ∩ wideClosedCrossing s) =
      (siteLaw p).real (fullPlaneArm 0 L) * (siteLaw p).real (wideClosedCrossing s) := by
  have hInd := iIndepFun.indepFun_set (boxAround 0 L) (wideClosedRectangle s)
    (innerBox_disjoint_wideClosedRectangle h) (independent_site_bits p) (fun z => measurable_pi_apply z)
  rw [fullPlaneArm_eq_preimage_box,wideClosedCrossing_eq_preimage_box]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact hInd.meas_inter ⟨_,measurableSet_localBoxArm 0 L,rfl⟩
    ⟨_,measurableSet_localWideClosedCrossing s,rfl⟩

theorem exists_siteRadius_eq_finite_clusterRadius {ω : Config}
    (hρ : clusterRadius ω ≠ ⊤) (hN : (originCluster ω).Nonempty) :
    ∃ a ∈ originCluster ω, clusterRadius ω = (siteRadius a : ℝ≥0∞) := by
  let F := Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp hρ)
  have hF : F.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := hN
    exact ⟨x,F.mem_toFinset.mpr hx⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image F.toFinset siteRadius hF
  have ha' := F.mem_toFinset.mp ha
  refine ⟨a,ha',le_antisymm ?_ (siteRadius_le_clusterRadius ha')⟩
  unfold clusterRadius
  apply iSup_le
  intro x
  by_cases hx : x ∈ originCluster ω
  · rw [ite_eq_left hx]
    exact_mod_cast hm x (F.mem_toFinset.mpr hx)
  · simp [hx]

theorem radialShell_four_mul_cast {s : ℕ} :
    radialShell clusterRadius ((4*s : ℕ) : ℝ) =
      {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω ∧ clusterRadius ω < ((8*s : ℕ) : ℝ≥0∞)} := by
  unfold radialShell
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    show 2*(4*s) = 8*s by omega]

/-- Every actual finite shell has this short-direction crossing in
an exterior box. This uses the checked cut-component separator, not
an input about circuits or boundaries. -/
theorem finiteShell_contains_wideClosedCrossing {s : ℕ} (hs : 0 < s) {ω : Config}
    (hω : ω ∈ radialShell clusterRadius ((4*s : ℕ) : ℝ)) :
    ∃ swap turn : Bool, orientConfig swap turn ω ∈ wideClosedCrossing s := by
  rw [radialShell_four_mul_cast] at hω
  have hρ : clusterRadius ω ≠ ⊤ := ne_top_of_lt hω.2
  obtain ⟨b,_,hB⟩ := (le_clusterRadius_iff_hitsLayer (by omega : 0 < 4*s)).mp hω.1
  have hN : (originCluster ω).Nonempty :=
    ⟨b,mem_originCluster_iff_walk.mpr (hB.mono Set.inter_subset_left)⟩
  obtain ⟨a,ha,hRad⟩ := exists_siteRadius_eq_finite_clusterRadius hρ hN
  let r := siteRadius a
  change clusterRadius ω = (r : ℝ≥0∞) at hRad
  have hrL : 4*s ≤ r := by
    have H := hω.1
    change ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω at H
    rw [hRad] at H
    exact_mod_cast H
  have hrU : r < 8*s := by
    have H := hω.2
    change clusterRadius ω < ((8*s : ℕ) : ℝ≥0∞) at H
    rw [hRad] at H
    exact_mod_cast H
  obtain ⟨swap,turn,hax⟩ := exists_orientSite_first (rfl : siteRadius a = r)
  let a' := orientSite swap turn a
  let ω' := orientConfig swap turn ω
  have ha' : a' ∈ originCluster ω' := by
    apply (originCluster_orientConfig_iff swap turn).mpr
    change orientSite swap turn (orientSite swap turn a) ∈ originCluster ω
    rwa [orientSite_involutive]
  have hBox : originCluster ω' ⊆ boxAround 0 r := by
    intro x hx
    have h := siteRadius_le_clusterRadius hx
    change (siteRadius x : ℝ≥0∞) ≤ clusterRadius (orientConfig swap turn ω) at h
    rw [clusterRadius_orientConfig,hRad] at h
    change siteRadius (x-0) ≤ r
    rw [sub_zero]
    exact_mod_cast h
  obtain ⟨z,hz,hW⟩ := originCluster_rightmost_closed_exterior_walk hBox ha' hax
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hrLZ : 4*(s : ℤ) ≤ r := by exact_mod_cast hrL
  have hrUZ : (r : ℤ) < 8*(s : ℤ) := by exact_mod_cast hrU
  change a'.1 = (r : ℤ) at hax
  obtain ⟨u,v,hu,hv,hw⟩ := hW.symm.crosses_coordinate_slab
    (a := (s : ℤ)) (b := 2*(s : ℤ)) (by omega) (by omega)
    (by change 2*(s : ℤ) ≤ a'.1+1; omega)
  refine ⟨swap,turn,u,v,hu,hv,hw.mono ?_⟩
  intro x hx
  have hbox := hx.1.2
  change siteRadius (x-0) ≤ r+1 at hbox
  rw [sub_zero] at hbox
  have hy : x.2.natAbs ≤ r+1 := (max_le_iff.mp hbox).2
  refine ⟨hx.1.1, hx.2, ?_⟩
  change -(8*(s : ℤ)) ≤ x.2 ∧ x.2 ≤ 8*(s : ℤ)
  omega

theorem measureReal_finiteShell_le_four_arm_mul_closedCrossing {s L : ℕ}
    (hL : 0 < L) (hLs : L < s) (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real (radialShell clusterRadius ((4*s : ℕ) : ℝ)) ≤
      4 * (siteLaw p).real (fullPlaneArm 0 L) * (siteLaw p).real (wideClosedCrossing s) := by
  let A := fullPlaneArm 0 L ∩ wideClosedCrossing s
  have hA : MeasurableSet A := (measurableSet_fullPlaneArm 0 L).inter (measurableSet_wideClosedCrossing s)
  have hMp (swap turn : Bool) : (siteLaw p).real (orientConfig swap turn ⁻¹' A) = (siteLaw p).real A := by
    have hm := measurePreserving_orientConfig swap turn p
    rw [← map_measureReal_apply hm.measurable hA,hm.map_eq]
  have hSub : radialShell clusterRadius ((4*s : ℕ) : ℝ) ⊆ ⋃ swap : Bool, ⋃ turn : Bool,
      orientConfig swap turn ⁻¹' A := by
    intro ω hω
    obtain ⟨swap,turn,hw⟩ := finiteShell_contains_wideClosedCrossing (by omega) hω
    refine mem_iUnion.mpr ⟨swap,mem_iUnion.mpr ⟨turn,?_,hw⟩⟩
    rw [origin_fullPlaneArm_eq_radius hL]
    change (L : ℝ≥0∞) ≤ clusterRadius (orientConfig swap turn ω)
    rw [clusterRadius_orientConfig]
    rw [radialShell_four_mul_cast] at hω
    exact (by exact_mod_cast (show L ≤ 4*s by omega) : (L : ℝ≥0∞) ≤ ((4*s : ℕ) : ℝ≥0∞)).trans hω.1
  calc
    _ ≤ (siteLaw p).real (⋃ swap : Bool, ⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_mono hSub
    _ ≤ ∑ swap : Bool, (siteLaw p).real (⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ swap : Bool, ∑ turn : Bool, (siteLaw p).real (orientConfig swap turn ⁻¹' A) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ = 4 * (siteLaw p).real A := by simp [hMp]; ring
    _ = _ := by
      rw [show (siteLaw p).real A = _ from measureReal_innerArm_inter_wideClosedCrossing_eq hLs p]
      ring

#print axioms finiteShell_contains_wideClosedCrossing
#print axioms measureReal_finiteShell_le_four_arm_mul_closedCrossing

end KiwiLean.R404.Triangular
