import KiwiLean.R404.Dec23AllDiskObservables
import KiwiLean.R404.Dec23CriticalVolumeTailUpper
/-! An arbitrary (possibly mesh-dependent) collection of finite cluster
sizes is read exactly on no escape from a disk. Both inequalities compare
the original infinite-volume event, not an independent truncated model. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def trueSizes (J:Set ℕ):Set Config:={w|∃m∈J,clusterVolume w=(m:ℕ∞)}
def recorded (R:ℝ)(J:Set ℕ):Finset (Leaf (diskBoard R) {0}):=Finset.univ.filter (fun a=>a.val.card∈J)

theorem stopped_exact_of_no_arm {R:ℝ}{w:Config}(no:¬EuclideanArm R w):
    (reached (diskBoard R) {0} w:Set Site)=originCluster w:=by
  ext x
  constructor
  · intro hx
    obtain ⟨r,rr,v⟩:=mem_reached.mp hx
    have eq:r=0:=Finset.mem_singleton.mp rr;subst r
    exact mem_originCluster_iff_walk.mpr (v.mono inter_subset_left)
  · intro hx
    refine mem_reached.mpr ⟨0,Finset.mem_singleton_self _,?_⟩
    apply (mem_originCluster_iff_walk.mp hx).restrict_of_component
    intro z path
    rw [diskBoard_eq]
    change euclideanRadius z<R+1
    have lt:euclideanRadius z<R:=lt_of_not_ge (fun far=>no ⟨z,mem_originCluster_iff_walk.mpr path,far⟩)
    linarith

theorem read_sizes_no_escape (J:Set ℕ){R:ℝ}{w:Config}(no:¬EuclideanArm R w):
    w∈eventOf (recorded R J) ↔ w∈trueSizes J:=by
  have eq:=stopped_exact_of_no_arm no
  let A:=reached (diskBoard R) {0} w
  have size:clusterVolume w=(A.card:ℕ∞):=by
    change (originCluster w).encard=(A.card:ℕ∞)
    rw [←eq];exact Set.encard_coe_eq_coe_finsetCard _
  change reading (diskBoard R) {0} w∈recorded R J ↔ ∃m∈J,clusterVolume w=(m:ℕ∞)
  simp only [recorded,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro yes;exact ⟨A.card,yes,size⟩
  · rintro ⟨m,hm,hit⟩
    have count:A.card=m:=by exact_mod_cast size.symm.trans hit
    change A.card∈J
    rwa [count]

theorem localization_cost (p:Icc (0:ℝ) 1)(R:ℝ)(J:Set ℕ):
    |(siteLaw p).real (trueSizes J)-(siteLaw p).real (eventOf (recorded R J))|≤euclideanArmProb p R:=by
  let E:={w|EuclideanArm R w}
  let W:=eventOf (recorded R J)
  let F:=trueSizes J
  have a:F⊆W∪E:=by
    intro w h;by_cases arm:EuclideanArm R w
    · exact Or.inr arm
    · exact Or.inl ((read_sizes_no_escape J arm).mpr h)
  have b:W⊆F∪E:=by
    intro w h;by_cases arm:EuclideanArm R w
    · exact Or.inr arm
    · exact Or.inl ((read_sizes_no_escape J arm).mp h)
  have h₁: (siteLaw p).real F≤(siteLaw p).real W+(siteLaw p).real E:=(measureReal_mono a (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h₂: (siteLaw p).real W≤(siteLaw p).real F+(siteLaw p).real E:=(measureReal_mono b (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  change |(siteLaw p).real F-(siteLaw p).real W|≤(siteLaw p).real E
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rare_critical_size {J:Set ℕ}{n:ℕ}(rare:J⊆Ici n):
    (siteLaw critical).real (trueSizes J)≤finiteClusterVolumeTail critical n:=by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨m,hm,hit⟩
  constructor
  · rw [hit];exact_mod_cast (show n≤m from rare hm)
  · rw [hit];exact ENat.natCast_ne_top _

#print axioms stopped_exact_of_no_arm
#print axioms localization_cost
#print axioms rare_critical_size
end KiwiLean.R404.Triangular.BoardExposure