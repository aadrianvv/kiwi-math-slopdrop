import KiwiLean.R404.TriangularRepresentativeTrials
import KiwiLean.R404.TriangularReservoirGridArmProbability
/-! K1613, local mass. A successful trial joins many different core sites, not just
a circuit, to a given crossing. Its read is finite and confined to the actual
bounded fresh strip. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
def clipped (S:Set Site) (ω:Config) : Config := fun x => if x∈S then ω x else false
theorem open_clipped (S:Set Site) (ω:Config) :
    openSites (clipped S ω) = openSites ω ∩ S := by
  ext x
  by_cases hx:x∈S <;> simp [openSites,clipped,hx]
def tripleTest (S:Set Site) (peak z:Site) (t:ℕ) : Set (S→Bool) :=
  smallCircuitTrial S z t ∩ largeCircuitTrial S peak t ∩ bridgeWalkTrial S peak z t
theorem triple_increasing (S:Set Site) (peak z:Site) (t:ℕ) : IncreasingColors (tripleTest S peak z t) :=
  ((smallCircuitTrial_increasing S z t).inter (largeCircuitTrial_increasing S peak t)).inter
    (bridgeWalkTrial_increasing S peak z t)
theorem triple_clip {t:ℕ} {col:ℤ} {peak z:Site} {ω:Config}
    (h:readColors (stripTrialDomain t col peak) ω ∈ tripleTest (stripTrialDomain t col peak) peak z t) :
    clipped (stripTrialDomain t col peak) ω ∈ fullStripAttachmentTest t col peak z := by
  let S:=stripTrialDomain t col peak
  have E:localOpenSites S (readColors S ω)=openSites (clipped S ω) := by rw [localOpenSites_read,open_clipped]
  obtain ⟨⟨⟨D,hd⟩,⟨L,hl,ha,ho⟩⟩,⟨x,hx,y,hy,hw⟩⟩:=h
  have sub:localOpenSites S (readColors S ω)⊆openSites (clipped S ω)∩wideStrip t col := by
    intro w h
    exact ⟨E▸h,((localOpenSites_read S ω)▸h).2.2⟩
  exact ⟨D,L,hd.trans (sub.trans inter_subset_left),hl,ha,ho.trans (sub.trans inter_subset_left),
    x,hx,y,hy,hw.mono sub⟩
def heavyTrial (F S trace:Set Site) (A:Finset Site) (k:ℕ) : Set (F→Bool) :=
  {b | ∃ Y:Finset Site, k≤Y.card ∧ ∀ x∈Y, x∈A ∧ ∃y∈trace,
    Walk ((localOpenSites F b ∩ S) ∪ trace) x y}
theorem heavy_measurable (F S trace:Set Site) (hs:S.Finite) (A:Finset Site) (k:ℕ) :
    MeasurableSet (heavyTrial F S trace A k) := by
  let U:=F∩S
  let read:(F→Bool)→(U→Bool):=fun b x=>b ⟨x.val,x.property.1⟩
  have hm:Measurable read:=Measurable.of_eval fun x=>measurable_pi_apply _
  have E:heavyTrial F S trace A k=read ⁻¹' heavyTrial U S trace A k:=by
    ext b
    have eq:localOpenSites F b ∩ S = localOpenSites U (read b) ∩ S:=by
      ext x
      exact ⟨fun ⟨⟨hf,h⟩,hs⟩=>⟨⟨⟨hf,hs⟩,h⟩,hs⟩,fun ⟨⟨hu,h⟩,hs⟩=>⟨⟨hu.1,h⟩,hs⟩⟩
    change (∃Y:Finset Site, k≤Y.card ∧ ∀ x∈Y, x∈A ∧ ∃y∈trace, Walk ((localOpenSites F b ∩ S) ∪ trace) x y) ↔ _
    rw [eq];rfl
  let _ : Finite U := (hs.subset (show U⊆S from inter_subset_right)).to_subtype
  rw [E]
  exact (Set.to_countable _).measurableSet.preimage hm
theorem smallBox_in_test {t:ℕ} {col:ℤ} {peak z:Site}
    (colp:|peak.1-col|≤2*(t:ℤ)) (near:latticeDist peak z≤5*t):
    boxAround z t ⊆ stripTrialDomain t col peak := by
  intro x hx
  have h:latticeDist peak x≤5*t+t:=(latticeDist_triangle peak z x).trans (Nat.add_le_add near hx)
  exact ⟨(show latticeDist peak x≤16*t by omega),boxAround_subset_wideStrip colp (show latticeDist peak x≤11*t by omega)⟩
/-- Each long open arm from the reservoir core meets the very same fresh
small contour before leaving the fresh box; no independence between arms. -/
theorem heavy_of_triple_arm {n t:ℕ} (hn:0<n) (ht:20≤t) (u:Fin (n+1)→Site)
    (hu:∀i:Fin n,adjacent (u i.castSucc) (u i.succ)) (col:ℤ) (top:ℝ) (peak z:Site)
    (hp:peak∈Set.range u) (colp:|peak.1-col|≤2*(t:ℤ)) (near:latticeDist peak z≤5*t)
    (out:∃a∈Set.range u,a∉boxAround peak (11*t))
    (fresh:boxAround z t⊆aboveCrossing u t col top) (k:ℕ) {ω:Config}
    (triple:readColors (stripTrialDomain t col peak) ω∈tripleTest (stripTrialDomain t col peak) peak z t)
    (arms:k≤fullPlaneArmCount (reservoirCore z t) (3*t) ω) :
    readColors (aboveCrossing u t col top) ω ∈ heavyTrial (aboveCrossing u t col top)
      (stripTrialDomain t col peak) (Set.range u) (reservoirCore z t) k := by
  let S:=stripTrialDomain t col peak
  let F:=aboveCrossing u t col top
  let U:=localOpenSites F (readColors F ω) ∩ S
  let Y:Finset Site:=(reservoirCore z t).filter fun x=>ω∈fullPlaneArm x (3*t)
  have Ef:freshOpenSites u t col top (fun x:F=>clipped S ω x.val)=U:=by
    rw [freshOpenSites_read,open_clipped]
    dsimp [U];rw [localOpenSites_read]
    ext x; exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩⟩
  have ev:=fullStripAttachmentTest_subset_fresh hn u hu ht col top peak z hp colp near out fresh (triple_clip triple)
  obtain ⟨D,hD,a,ha,i,j,hai,hij,hj⟩:=ev
  change D.boundary⊆freshOpenSites u t col top (fun x:F=>clipped S ω x.val) at hD
  change Walk (freshOpenSites u t col top (fun x:F=>clipped S ω x.val)) a i at hai
  rw [Ef] at hD hai
  let V:=U∪Set.range u
  have endWalk:Walk V a j := (hai.mono (show U⊆V from subset_union_left)).tail hij (Or.inr hj)
  refine ⟨Y,arms,?_⟩
  intro x hx
  obtain ⟨hx0,y,hy,hw⟩:=Finset.mem_filter.mp hx
  refine ⟨hx0,j,hj,?_⟩
  have hzx:latticeDist z x≤t/20:=mem_reservoirCore.mp hx0
  have hxD:x∈D.inside:=D.inner_box_inside ht (show latticeDist z x≤t/4 by omega)
  rcases hw.stay_or_first_exit hxD with hstay | ⟨v,w,hv,hvw,_,hwn⟩
  · have hzy:latticeDist z y≤t:=D.inside_subset_box hstay.target_mem.2
    have hxy:=latticeDist_triangle x z y
    rw [latticeDist_comm x z] at hxy
    omega
  · have hb:=D.val.adjacent_leave_inside hv.target_mem.2 hvw hwn
    have sub:(openSites ω∩D.inside)⊆U:=by
      intro q hq
      have hh:=D.inside_subset_box hq.2
      refine ⟨?_,smallBox_in_test colp near hh⟩
      rw [localOpenSites_read];exact ⟨hq.1,fresh hh⟩
    have path:Walk U x w := (hv.mono sub).tail hvw (hD hb)
    exact ((path.trans ((D.val.walk_vertices hb ha).mono hD)).mono (show U⊆V from subset_union_left)).trans endWalk
#print axioms heavy_of_triple_arm
end KiwiLean.R404.Triangular.Shape
