import KiwiLean.R404.Dec23PeriodicMajorityReroute
import KiwiLean.R404.TriangularReservoirCylinderTests
import KiwiLean.R398.RSWStripGeometry
/-! An annularly observable increasing event forces a macroscopic number
of real sites of any escaping root cluster into the crop. This applies also
when the root actually belongs to the infinite cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory PeriodicPlateau
open scoped ENNReal Classical

def pocket (t:ℕ):Site:=(96*(t:ℤ),0)
def bridge (t:ℕ):Set Config:=horizontalRect (pocket t).1 0 (512*t) t
def trial (t u:ℕ):Set Config:=
  openSurroundingCircuit 0 (512*t) ∩ (openSurroundingCircuit (pocket t) (8*t) ∩
    (bridge t ∩ {w|u≤fullPlaneArmCount (reservoirCore (pocket t) (8*t)) (3*(8*t)) w}))

def tip {c:Site}{t:ℕ}(C:AnnularCandidate c t):Site:=C.val.vertex 0
theorem tip_mem {c:Site}{t:ℕ}(C:AnnularCandidate c t):tip C∈C.boundary:=⟨0,rfl⟩

theorem reach_tip {c x y:Site}{t:ℕ}{w:Config}(C:AnnularCandidate c t)(opened:C.boundary⊆openSites w)
    (start:x∈C.inside)(finish:y∉C.inside)(walk:Walk (openSites w) x y):Walk (openSites w) x (tip C):=by
  rcases stays_or_hits_rim C start walk with untouched|⟨z,zb,path⟩
  · exact (finish untouched.1).elim
  · exact (path.mono inter_subset_left).trans ((C.val.walk_vertices zb (tip_mem C)).mono opened)

theorem trial_forces_mass {t u:ℕ}{w:Config}(wide:20≤t)(trialOK:w∈trial t u)
    (escapes:w∈fullPlaneArm 0 (513*t)) :
    u≤(originCluster w ∩ boxAround 0 (640*t)).ncard:=by
  obtain ⟨⟨C,cOpen⟩,⟨D,dOpen⟩,⟨l,r,lx,rx,span⟩,large⟩:=trialOK
  obtain ⟨y,far,fromRoot⟩:=escapes
  have wC:20≤512*t:=by omega
  have wD:20≤8*t:=by omega
  have leftBox:l∈axisRectangle (pocket t).1 0 (512*t) t:=span.1.2
  have ly:0≤l.2 ∧ l.2≤(t:ℤ):=by simpa only [Set.mem_Icc,zero_add] using leftBox.2
  have leftD:l∈boxAround (pocket t) ((8*t)/4):=by
    rw [show (8*t)/4=2*t by omega,boxAround_eq_prod]
    change (96*(t:ℤ)-_≤l.1 ∧ l.1≤96*(t:ℤ)+_) ∧ (0-_≤l.2 ∧ l.2≤0+_)
    change l.1=96*(t:ℤ) at lx
    push_cast;omega
  have leftC:l∈boxAround 0 ((512*t)/4):=by
    rw [show (512*t)/4=128*t by omega,boxAround_eq_prod]
    change (0-_≤l.1 ∧ l.1≤0+_) ∧ (0-_≤l.2 ∧ l.2≤0+_)
    change l.1=96*(t:ℤ) at lx
    push_cast;omega
  have rightC:r∉C.inside:=by
    intro h
    have H:=C.inside_subset_box h
    rw [boxAround_eq_prod] at H
    have farx:=H.1.2
    change r.1≤0+((512*t:ℕ):ℤ) at farx
    change r.1=96*(t:ℤ)+((512*t:ℕ):ℤ) at rx
    omega
  have rightD:r∉D.inside:=by
    intro h
    have H:=D.inside_subset_box h
    rw [boxAround_eq_prod] at H
    have farx:=H.1.2
    change r.1≤96*(t:ℤ)+((8*t:ℕ):ℤ) at farx
    change r.1=96*(t:ℤ)+((512*t:ℕ):ℤ) at rx
    omega
  have toD:=reach_tip D dOpen (D.inner_box_inside wD leftD) rightD (span.mono inter_subset_left)
  have toC:=reach_tip C cOpen (C.inner_box_inside wC leftC) rightC (span.mono inter_subset_left)
  have oy:y∉C.inside:=by
    intro hy
    have bd:latticeDist 0 y≤512*t:=C.inside_subset_box hy
    omega
  have root:=reach_tip C cOpen (C.inner_box_inside wC (by simp [boxAround,latticeDist_self])) oy fromRoot
  let A:Finset Site:=(reservoirCore (pocket t) (8*t)).filter fun x=>w∈fullPlaneArm x (3*(8*t))
  have sub:(A:Set Site)⊆originCluster w ∩ boxAround 0 (640*t):=by
    intro x h
    obtain ⟨core,arm⟩:=Finset.mem_filter.mp (show x∈A from h)
    have close:=mem_reservoirCore.mp core
    obtain ⟨y,distant,walk⟩:=arm
    have st: x∈D.inside:=D.inner_box_inside wD (show latticeDist (pocket t) x≤(8*t)/4 by omega)
    have endAway:y∉D.inside:=by
      intro hy
      have hh:latticeDist (pocket t) y≤8*t:=D.inside_subset_box hy
      have s:=latticeDist_triangle x (pocket t) y
      rw [latticeDist_comm x (pocket t)] at s
      omega
    have wired:=reach_tip D dOpen st endAway walk
    refine ⟨mem_originCluster_iff_walk.mpr (((root.trans toC.symm).trans toD).trans wired.symm),?_⟩
    have px:latticeDist 0 (pocket t)=96*t:=by
      simp [pocket,latticeDist,siteRadius,Int.natAbs_mul]
    exact (latticeDist_triangle 0 (pocket t) x).trans (by rw [px];omega)
  have counts:=Set.ncard_le_ncard sub ((finite_boxAround 0 (640*t)).subset inter_subset_right)
  rw [Set.ncard_coe_finset] at counts
  exact large.trans counts

#print axioms trial_forces_mass
end KiwiLean.R404.Triangular.HeavyRim
