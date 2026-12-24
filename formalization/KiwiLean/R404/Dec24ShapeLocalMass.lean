import KiwiLean.R404.Dec24ShapeHeavyRepresentatives
import KiwiLean.R404.TriangularGridOrient
/-! A genuinely local, all-components version of FISHER. Fill only the
small inner box artificially to obtain an origin arm; every rectangle
crossing lies outside this filler and hence in the original component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open RectangleCrossing Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
def annularLight (s k:ℕ) : Set Config :=
 {ω | ∃ x∈boxAround 0 (4*s/10), ∃ y:Site, siteRadius y=4*s ∧
  Walk (openSites ω∩boxAround 0 (8*s)) x y ∧ (reachedIn (boxAround 0 (8*s)) x ω).ncard<k}
theorem light_reads (s k:ℕ) : ReadsColors (boxAround 0 (8*s)) (annularLight s k) := by
  intro ω ν he
  have E:openSites ω∩boxAround 0 (8*s)=openSites ν∩boxAround 0 (8*s):=by
    ext x; exact ⟨fun ⟨a,b⟩=>⟨(he b).symm.trans a,b⟩,fun ⟨a,b⟩=>⟨(he b).trans a,b⟩⟩
  simp only [annularLight,mem_ofPred_eq,reachedIn,E]
def repLight (s k:ℕ):Set Config:=
  ⋃T:CrossingTrace s, (canonicalCrossing T).representativeEvent∩
    {ω | (reachedIn (boxAround 0 (8*s)) ((canonicalCrossing T).path 0) ω).ncard<k}
theorem repLight_meas (s k:ℕ): MeasurableSet (repLight s k) :=
  MeasurableSet.iUnion fun T=>(canonicalCrossing T).measurableSet_representativeEvent.inter
    ((smallComponent_reads _ _ _).measurableSet (finite_boxAround _ _))
lemma boxZero_iff {x:Site} {a:ℕ}: x∈boxAround 0 a ↔ siteRadius x≤a:=by
  change siteRadius (x-0)≤a↔_;rw [sub_zero]
theorem oriented_of_light {s k:ℕ} (hs:0<s) (sides:CrosscutTwoSides s):
    annularLight s k⊆⋃sw:Bool,⋃turn:Bool,orientConfig sw turn ⁻¹' repLight s k := by
  rintro ω ⟨x,hx,y,hy,hw,light⟩
  let W:=boxAround (0:Site) (8*s)
  let A:=reachedIn W x ω
  let I:=boxAround (0:Site) (4*s/10)
  let fill:Config:=fun q=>decide (q∈I∪A)
  have fOpen:openSites fill=I∪A:=by ext q;simp [openSites,fill]
  have zI:(0:Site)∈I:=boxZero_iff.mpr (by rw [siteRadius_zero];omega)
  have join: Walk (openSites fill) 0 y:=by
    rw [fOpen]
    have wA:Walk A x y:=(hw.restrict_of_component (V:=A) fun _ q=>q).mono inter_subset_right
    exact ((walk_boxAround zI hx).mono (show I⊆I∪A from subset_union_left)).trans (wA.mono subset_union_right)
  have rad:(4*s:ℕ)≤clusterRadius fill:=by
    rw [←hy];exact siteRadius_le_clusterRadius (mem_originCluster_iff_walk.mpr join)
  obtain ⟨sw,turn,r,hr⟩:=radius_arm_contains_rectangleCrossing hs rad
  let O:=orientSite sw turn
  let ν:=orientConfig sw turn ω
  have inside (q:Site) (hq:q∈r.vertices): O q∈A := by
    have e:O q∈I∪A:= fOpen▸(mem_originCluster_iff_walk.mp (hr q hq)).target_mem
    apply e.resolve_left
    intro inI
    have sm:siteRadius (O q)≤4*s/10:=boxZero_iff.mp inI
    rw [show siteRadius (O q)=siteRadius q from siteRadius_orientSite sw turn q] at sm
    have rect:q∈attachmentRectangle s:=by obtain ⟨i,rfl⟩:=hq;exact r.inside i
    have lo:(s:ℤ)≤q.1:=rect.1.1
    change max q.1.natAbs q.2.natAbs ≤4*s/10 at sm
    omega
  have rOpen:r.allOpen ν:=fun q h=>(inside q h).target_mem.1
  obtain ⟨v,hv,connect⟩:=r.exists_representative_in_same_crossing_cluster sides.accessible rOpen
  let T:CrossingTrace s:=⟨v.trace,⟨v,rfl⟩⟩
  let c:=canonicalCrossing T
  have eq:c.trace=v.trace:=trace_canonicalCrossing T
  have cv:c.vertices=v.vertices:=c.vertices_eq_of_trace_eq eq
  have hc:ν∈c.representativeEvent:= (c.representativeEvent_eq_of_trace_eq eq).symm▸hv
  have rW:MapsTo O (openSites ν∩W) (openSites ω∩W):=by
    intro q h;refine ⟨h.1,boxZero_iff.mpr ?_⟩;dsimp [O];rw [siteRadius_orientSite];exact boxZero_iff.mp h.2
  have vc:c.path 0∈v.vertices:=cv▸(show c.path 0∈c.vertices from ⟨0,rfl⟩)
  have link:Walk (openSites ω∩W) x (O (c.path 0)):=by
    have t:= (connect _ vc).mono (show openSites ν∩attachmentRectangle s⊆openSites ν∩W from
      fun _ h=>⟨h.1,rectangle_in_big s h.2⟩)
    exact (inside (r.path 0) ⟨0,rfl⟩).trans (t.orient_of_mapsTo sw turn rW)
  have small : (reachedIn W (c.path 0) ν).ncard≤A.ncard:=
    ncard_le_ncard_of_injOn O (fun _ q=>link.trans (q.orient_of_mapsTo sw turn rW))
      (orientSite_involutive sw turn).injective.injOn ((finite_boxAround 0 (8*s)).subset (reached_sub ..))
  exact mem_iUnion.mpr ⟨sw,mem_iUnion.mpr ⟨turn,mem_iUnion.mpr ⟨T,hc,small.trans_lt light⟩⟩⟩
theorem local_all_components_price {s t:ℕ} (hs:0<s) (ht:20≤t) (large:480*t≤s) (C:StripColumns s t)
    (sides:CrosscutTwoSides s) (p:Set.Icc (0:ℝ) 1) (bk:HorizontalCrossingBK s p)
    {a b c K k q:ℝ} (ap:0≤a) (bp:0≤b) (cp:0≤c) (Kp:0≤K) (kp:0<k)
    (qp:0<q) (q1:q≤1) (block:q≤(siteLaw p).real (closedVerticalCrossing s))
    (rs:∀T:CrossingTrace s,(canonicalCrossing T).PreparedRSW (by omega) large C p a b c)
    (upper:∀(x:Site)(L:ℕ),0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (lower:∀x:Site,k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t))) :
    (siteLaw p).real (annularLight s (reservoirCoreThreshold k t))≤
      4*q⁻¹*Real.exp (-(attachmentRate*heavyChance a b c K k*(C.size:ℝ))) := by
  let A:=repLight s (reservoirCoreThreshold k t)
  let w:=Real.exp (-(attachmentRate*heavyChance a b c K k*(C.size:ℝ)))
  have cap:(siteLaw p).real A≤q⁻¹*w:=by
    calc
      _ ≤ ∑ T:CrossingTrace s,(siteLaw p).real ((canonicalCrossing T).representativeEvent∩
        {ω | (reachedIn (boxAround 0 (8*s)) ((canonicalCrossing T).path 0) ω).ncard<reservoirCoreThreshold k t}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ T:CrossingTrace s,(siteLaw p).real (canonicalCrossing T).representativeEvent*w :=
        Finset.sum_le_sum fun T _=>weighted_light _ ht large C p ap bp cp Kp kp (rs T) upper lower
      _ ≤ q⁻¹*w:=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (total_representative_mass_le_inv_closed hs sides p bk qp q1 block) (Real.exp_pos _).le
  have mp (sw turn:Bool):(siteLaw p).real (orientConfig sw turn ⁻¹' A)=(siteLaw p).real A:=
    (measurePreserving_orientConfig sw turn p).measureReal_preimage (repLight_meas ..).nullMeasurableSet
  calc
    _ ≤ (siteLaw p).real (⋃sw:Bool,⋃turn:Bool,orientConfig sw turn ⁻¹' A):=measureReal_mono (oriented_of_light hs sides)
    _ ≤ ∑ sw:Bool,(siteLaw p).real (⋃turn:Bool,orientConfig sw turn ⁻¹' A):=measureReal_iUnion_fintype_le _
    _ ≤ ∑ sw:Bool,∑turn:Bool,(siteLaw p).real (orientConfig sw turn ⁻¹' A):=
      Finset.sum_le_sum fun _ _=>measureReal_iUnion_fintype_le _
    _ = 4*(siteLaw p).real A:=by simp [mp];ring
    _ ≤ _:=by have hh:=mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤4);dsimp [w] at hh; linarith
#print axioms oriented_of_light
#print axioms local_all_components_price
end KiwiLean.R404.Triangular.Shape
