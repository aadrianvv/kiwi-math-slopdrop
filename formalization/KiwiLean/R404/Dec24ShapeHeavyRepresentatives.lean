import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R404.Dec24ShapeHeavyStripPrice
import KiwiLean.R404.TriangularRepresentativeOuterProbability
/-! K1613: the probability that any lowest representative has a small local
component is exponentially small, without a union bound over microscopic
sites. No extra root arm is taken at this stage. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open RectangleCrossing Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
def reachedIn (W:Set Site) (v:Site) (ω:Config) : Set Site :=
  {x | Walk (openSites ω∩W) v x}
theorem reached_sub (W:Set Site) (v:Site) (ω:Config) : reachedIn W v ω⊆W :=
  fun _ hw=>hw.target_mem.2
theorem smallComponent_reads (W:Set Site) (v:Site) (k:ℕ) :
    ReadsColors W {ω | (reachedIn W v ω).ncard<k} := by
  intro ω ν he
  have E:openSites ω∩W=openSites ν∩W:=by
    ext x; exact ⟨fun ⟨a,b⟩=>⟨(he b).symm.trans a,b⟩,fun ⟨a,b⟩=>⟨(he b).trans a,b⟩⟩
  have eq:reachedIn W v ω=reachedIn W v ν:=by simp only [reachedIn,E]
  simp only [mem_ofPred_eq,eq]
theorem rep_mass_of_heavy {s:ℕ} (r:RectangleCrossing s) (W F S:Set Site) (Aw:W.Finite)
    {A:Finset Site} {k:ℕ} (w:S⊆W) (rW:r.vertices⊆W) {ω:Config}
    (ho:r.allOpen ω) (succ:readColors F ω∈heavyTrial F S r.vertices A k):
    k≤(reachedIn W (r.path 0) ω).ncard := by
  obtain ⟨Y,size,hy⟩:=succ
  have hr:r.vertices⊆openSites ω∩W:=fun _ h=>⟨ho h,rW h⟩
  have sub:(localOpenSites F (readColors F ω)∩S)∪r.vertices⊆openSites ω∩W:=by
    rw [localOpenSites_read]
    exact union_subset (fun _ h=>⟨h.1.1,w h.2⟩) hr
  have hY:(Y:Set Site)⊆reachedIn W (r.path 0) ω:=by
    intro x hx
    obtain ⟨_,y,yr,walk⟩:=hy x hx
    exact ((r.vertices_connected (show r.path 0∈r.vertices from ⟨0,rfl⟩) yr).mono hr).trans (walk.mono sub).symm
  have h:=Set.ncard_le_ncard hY (Aw.subset (reached_sub ..))
  simpa only [Set.ncard_coe_finset] using size.trans (by simpa only [Set.ncard_coe_finset] using h)
theorem rectangle_in_big (s:ℕ) : attachmentRectangle s⊆boxAround 0 (8*s):=by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change (s:ℤ)≤x ∧ x≤2*(s:ℤ) at hx
  change -(3*(s:ℤ))≤y ∧ y≤3*(s:ℤ) at hy
  change max (x-0).natAbs (y-0).natAbs≤8*s
  omega
theorem strip_in_big {s t:ℕ} (large:480*t≤s) {peak:Site} (h:peak∈attachmentRectangle s) (col:ℤ) :
    stripTrialDomain t col peak⊆boxAround 0 (8*s):=by
  intro x hx
  have ax:=h.1;have ay:=h.2
  change (s:ℤ)≤peak.1 ∧ peak.1≤2*(s:ℤ) at ax
  change -(3*(s:ℤ))≤peak.2 ∧ peak.2≤3*(s:ℤ) at ay
  have d:latticeDist peak x≤16*t:=hx.1
  change max (x.1-peak.1).natAbs (x.2-peak.2).natAbs≤16*t at d
  change max (x.1-0).natAbs (x.2-0).natAbs≤8*s
  omega
def heavyChance (a b c K k:ℝ):ℝ:=a*b*c*((coreFirstConstant k)^2/(4*coreSecondConstant K))
theorem weighted_light {s t:ℕ} (r:RectangleCrossing s) (ht:20≤t) (large:480*t≤s) (C:StripColumns s t)
    (p:Set.Icc (0:ℝ) 1) {a b c K k:ℝ} (ap:0≤a) (bp:0≤b) (cp:0≤c) (Kp:0≤K) (kp:0<k)
    (rs:r.PreparedRSW (by omega) large C p a b c)
    (upper:∀(x:Site)(L:ℕ),0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    (lower:∀x:Site,k*((3*t:ℕ):ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm x (3*t))) :
    (siteLaw p).real (r.representativeEvent∩{ω | (reachedIn (boxAround 0 (8*s)) (r.path 0) ω).ncard<reservoirCoreThreshold k t})≤
      (siteLaw p).real r.representativeEvent*Real.exp (-(attachmentRate*heavyChance a b c K k*(C.size:ℝ))) := by
  have tp:0<t:=by omega
  let W:=boxAround (0:Site) (8*s)
  let T i:=r.prepareStrip tp large C i
  let S i:=r.preparedTrialDomain tp large C i
  let E (i:Fin C.size):=heavyTrial (r.freshMask C i) (S i) r.vertices
    (reservoirCore (gridCenter t (T i).grid.val) t) (reservoirCoreThreshold k t)
  have read (i):MeasurableSet (E i):=heavy_measurable _ _ _ (finite_stripTrialDomain t _ _) _ _
  have price (i):heavyChance a b c K k≤(colorsOnLaw (r.freshMask C i) p).real (E i):=by
    let V:=T i
    exact heavy_strip_price (Nat.succ_pos _) ht r.path r.edge _ _ V.peak _ V.peak_mem V.peak_column V.center_near
      V.crossing_leaves_large_box V.box_fresh p bp cp Kp kp (rs.small i) (rs.large i) (rs.bridge i) upper (fun x _=>lower x)
  obtain ⟨B,hB,eB⟩:=r.exists_exteriorTrialRecord_eq_representative C tp large
  have h:=conditional_freshTrial_lower_tail p (r.freshMask C) (r.freshMask_disjoint C tp) hB E read price
  rw [eB] at h
  simp only [Fintype.card_fin] at h
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨hr,small⟩;refine ⟨hr,?_⟩
  have impossible (i:Fin C.size):ω∉freshTrialEvent (r.freshMask C) E i:=by
    intro ok
    have pr: (T i).peak∈attachmentRectangle s:=by obtain ⟨j,hj⟩:=(T i).peak_mem;rw [←hj];exact r.inside j
    have rW:r.vertices⊆W:=by rintro x ⟨j,rfl⟩;exact rectangle_in_big s (r.inside j)
    exact (not_le_of_gt small) (rep_mass_of_heavy r W (r.freshMask C i) (S i) (finite_boxAround 0 (8*s))
      (strip_in_big large pr _) rW hr.1 ok)
  have zer:trialCount (freshTrialEvent (r.freshMask C) E) ω=0:=by
    unfold trialCount;simp only [indicator_of_notMem (impossible _),Finset.sum_const_zero]
  change trialCount (freshTrialEvent (r.freshMask C) E) ω ≤ _
  rw [zer]
  have C0:=coreSecondConstant_pos K
  unfold heavyChance
  positivity
#print axioms weighted_light
end KiwiLean.R404.Triangular.Shape
