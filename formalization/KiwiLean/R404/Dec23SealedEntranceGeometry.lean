import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R398.RSWStripGeometry
import KiwiLean.R404.TriangularAnnularCandidate
import KiwiLean.R404.TriangularCylinderHarris
/-! Critical square/strip crossings imply a baseline one-arm probability
by summing over genuine entrance sites. A closed closedSeal then creates a
finite volume between r and O(r²), with only a polynomial loss. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.CoarseEntropy
open KiwiLean.R398.Arm

theorem crossing_le_entrance_arms (p:Icc (0:ℝ) 1) {L W:ℕ} (width:L ≤ W) :
    (siteLaw p).real (horizontalRect 0 0 W L)  ≤ 
      ((L:ℝ)+1)*(siteLaw p).real (fullPlaneArm 0 L) := by
  let z(i:Fin (L+1)):Site:=(0,(i.val:ℤ))
  have sub:horizontalRect 0 0 W L ⊆ ⋃i:Fin (L+1),fullPlaneArm (z i) L := by
    rintro ω ⟨x,y,x0,yW,w⟩
    have yl:0 ≤ x.2:=w.1.2.2.1
    have yu:x.2 ≤ (L:ℤ):=by simpa only [zero_add] using w.1.2.2.2
    let i:Fin (L+1):=⟨x.2.toNat,by omega⟩
    have xx:z i=x := Prod.ext x0.symm (by change (x.2.toNat:ℤ)=x.2;omega)
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [xx]
    refine ⟨y,?_,w.mono inter_subset_left⟩
    have d:(y.1-x.1).natAbs=W:=by rw [x0,yW];simp
    change L ≤ max (y.1-x.1).natAbs (y.2-x.2).natAbs
    rw [d];exact width.trans (le_max_left _ _)
  calc _  ≤  (siteLaw p).real (⋃i:Fin (L+1),fullPlaneArm (z i) L) := measureReal_mono sub (measure_ne_top _ _)
       _  ≤  ∑i:Fin (L+1),(siteLaw p).real (fullPlaneArm (z i) L) := measureReal_iUnion_fintype_le _
       _ = _ := by simp only [fullPlaneArm_measureReal_eq_origin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

def closedSeal (t:ℕ) : Set Config :=
  {ω|∃C:AnnularCandidate 0 t,∀z∈C.boundary,ω z=false}

theorem sealed_bounded {t:ℕ} {ω:Config} (black:ω∈closedSeal t) :
    originCluster ω ⊆ boxAround 0 t := by
  obtain ⟨C,col⟩:=black
  intro x hx
  apply C.inside_subset_box
  obtain ⟨src,r⟩:=mem_originCluster_iff_walk.mp hx
  have w:Walk (openSites ω) 0 x:=⟨src,r⟩
  rcases w.stay_or_first_exit (C.val.center_mem_inside C.property.1.1) with stay|⟨u,v,cut,edge,hv,out⟩
  · exact stay.target_mem.2
  · have vb:=C.val.adjacent_leave_inside cut.target_mem.2 edge out
    have red:ω v=true:=hv
    simp [col v vb] at red

theorem arm_gives_sites {L:ℕ} {ω:Config} (arm:ω∈fullPlaneArm 0 L) :
    (L:ℕ∞) ≤ clusterVolume ω := by
  obtain ⟨y,far,w⟩:=arm
  have witness(i:Fin L):∃x:Site,x∈originCluster ω ∧ latticeDist 0 x=i.val := by
    by_cases zero:i.val=0
    · exact ⟨0,mem_originCluster_iff_walk.mpr (Walk.refl w.1),by rw [zero,latticeDist_self]⟩
    · rcases w.prefix_latticeDist (Nat.pos_of_ne_zero zero) with a|⟨x,xe,v⟩
      · exact (a.1.not_ge (i.isLt.le.trans far)).elim
      · exact ⟨x,mem_originCluster_iff_walk.mpr (v.mono inter_subset_left),xe⟩
  choose x hit idx using witness
  have inj:Injective x:=fun i j e=>Fin.ext ((idx i).symm.trans ((congrArg (latticeDist 0) e).trans (idx j)))
  exact (Set.le_encard_iff_exists_fin_injective _ _).mpr ⟨x,hit,inj⟩

theorem sealed_arm_cardinality {L t:ℕ} {ω:Config} (arm:ω∈fullPlaneArm 0 L) (black:ω∈closedSeal t) :
    ∃a:ℕ,L ≤ a ∧ a ≤ (2*t+1)^2 ∧ clusterVolume ω=(a:ℕ∞) := by
  have small:=sealed_bounded black
  have fin: (originCluster ω).Finite:=(finite_boxAround 0 t).subset small
  let a:=(originCluster ω).ncard
  have card : clusterVolume ω = (a:ℕ∞):=fin.cast_ncard_eq.symm
  have lower:=arm_gives_sites arm
  rw [card] at lower
  have upper:=Set.ncard_le_ncard small (finite_boxAround 0 t)
  rw [ncard_boxAround] at upper
  exact ⟨a,by exact_mod_cast lower,by simpa only [a,pow_two] using upper,card⟩

#print axioms crossing_le_entrance_arms
#print axioms arm_gives_sites
#print axioms sealed_arm_cardinality
end KiwiLean.R404.Triangular.CoarseEntropy
