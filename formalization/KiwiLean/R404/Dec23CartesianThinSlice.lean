import KiwiLean.R404.Dec23NineCartesianQuads
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R404.TriangularGridOrient
import Mathlib.Analysis.Convex.PathConnected
/-! An actual half-width axial lattice connection forces one of nine
fixed ordinary Cartesian 1:2 quad tests in the true Voronoi encoding.
The lattice interchange of the two axes is exact for every Bernoulli
law; no rotation invariance of any continuum law is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def piece (n:ℕ):ℕ:=(n-1)/2
def screenSide:ℝ:=2/5
theorem screenSide_pos:0<screenSide:=by norm_num [screenSide]
def screens := nineQuads screenSide screenSide_pos
def screenHit (R:ℝ) (i:Fin 5 ⊕ Fin 4):Set Config:=
  {w|crossed (⋃ z∈openSites w,tile R z) (screens i)}

theorem exact_centres (R:ℝ)(x:Site):
    (scaled R x) 0=((x.1:ℝ)+(x.2:ℝ)/2)/R ∧
    (scaled R x) 1=(Real.sqrt 3*(x.2:ℝ)/2)/R:=by
  constructor <;> simp [scaled,equilateral,smul_eq_mul,div_eq_inv_mul]

theorem vertical_hits_nine {n:ℕ}(hn:100≤n){ω:Config}
    (ev:ω∈verticalRect 0 0 (2*n) (piece n)):
    ∃i:Fin 5⊕Fin 4, ω∈screenHit (n:ℝ) i := by
  obtain ⟨a,b,ha,hb,P⟩:=ev
  let k:=piece n
  let V:=⋃ z∈openSites ω,tile (n:ℝ) z
  let W:Set Plane:={z|0≤z 0 ∧ z 0≤6*screenSide}
  let D:=openSites ω ∩ axisRectangle 0 0 (2*n) k
  let H:=W ∩ V
  have n0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have k2:2*k≤n:=by dsimp only [k,piece];omega
  have k24:24*n≤50*k:=by dsimp only [k,piece];omega
  have k2':2*(k:ℝ)≤n:=by exact_mod_cast k2
  have k24':24*(n:ℝ)≤50*k:=by exact_mod_cast k24
  have ss:(5/3:ℝ)≤Real.sqrt 3:=by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  let X:Plane→ₗ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ ℝ).comp coordinatePair.toLinearMap
  have cv:Convex ℝ W:=(convex_Icc (0:ℝ) (6*screenSide)).linear_preimage X
  have inside {x:Site}(h:x∈D):scaled (n:ℝ) x∈H:=by
    obtain ⟨hop,⟨u0,uk⟩,v0,vk⟩:=h
    have u:(x.1:ℝ)≤2*(n:ℝ):=by exact_mod_cast (by simpa only [zero_add,Nat.cast_mul,Nat.cast_ofNat] using uk : x.1≤2*(n:ℤ))
    have v:(x.2:ℝ)≤k:=by exact_mod_cast (by simpa only [zero_add] using vk : x.2≤(k:ℤ))
    have ux:0≤(x.1:ℝ):=by exact_mod_cast u0
    have vy:0≤(x.2:ℝ):=by exact_mod_cast v0
    refine ⟨?_,mem_iUnion₂.mpr ⟨x,hop,center_mem_tile _ _⟩⟩
    change 0≤(scaled (n:ℝ) x) 0 ∧ (scaled (n:ℝ) x) 0≤6*screenSide
    rw [(exact_centres _ _).1]
    constructor
    · exact div_nonneg (by linarith) n0.le
    · apply (div_le_iff₀ n0).mpr
      dsimp only [screenSide]
      linarith only [u,v,k2',n0]
  have join {i j:Site}(w:Walk D i j):JoinedIn H (scaled (n:ℝ) i) (scaled (n:ℝ) j):=by
    obtain ⟨hi,steps⟩:=w
    induction steps with
    | refl => exact JoinedIn.refl (inside hi)
    | @tail j z pref step ih =>
      have hj:j∈D:=(show Walk D i j from ⟨hi,pref⟩).target_mem
      apply ih.trans
      apply JoinedIn.of_segment_subset
      intro c hc
      refine ⟨cv.segment_subset (inside hj).1 (inside step.2).1 hc,?_⟩
      rw [segment_eq_image'] at hc
      obtain ⟨t,⟨t0,t1⟩,rfl⟩:=hc
      rcases segment_step_mem_tiles n0 step.1 t0 t1 with left|right
      · exact mem_iUnion₂.mpr ⟨j,hj.1,left⟩
      · exact mem_iUnion₂.mpr ⟨z,step.2.1,right⟩
  obtain ⟨path,mem⟩:=join P
  apply nine_cartesian_tests (K:=range path) (h:=screenSide) (isCompact_range path.continuous)
    (isPreconnected_range path.continuous) (fun _ ⟨t,e⟩=>e ▸ (mem t).2) screenSide_pos
  · refine ⟨scaled (n:ℝ) a,⟨0,path.source⟩,?_⟩
    rw [(exact_centres _ _).2,ha];simp
  · refine ⟨scaled (n:ℝ) b,⟨1,path.target⟩,?_⟩
    rw [(exact_centres _ _).2,hb,zero_add]
    change screenSide≤(Real.sqrt 3*(k:ℝ)/2)/(n:ℝ)
    apply (le_div_iff₀ n0).mpr
    have cost:=mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg k)
    dsimp only [screenSide]
    linarith only [cost,k24']
  · rintro _ ⟨t,rfl⟩
    exact (mem t).1

theorem concrete_horizontal_le_screens (p:Icc (0:ℝ) 1){n:ℕ}(hn:100≤n):
    (siteLaw p).real (horizontalRect 0 0 (piece n) (2*n)) ≤
      (siteLaw p).real (⋃ i:Fin 5⊕Fin 4,screenHit (n:ℝ) i):=by
  let H:=horizontalRect 0 0 (piece n) (2*n)
  have meas:MeasurableSet H:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have sub:orientConfig true false ⁻¹' H⊆verticalRect 0 0 (2*n) (piece n):=by
    rintro ω ⟨l,r,hl,hr,q⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      q.orient_of_mapsTo true false (fun _ h=>⟨h.1,⟨h.2.2,h.2.1⟩⟩)⟩
  have eq:=((measurePreserving_orientConfig true false p).measureReal_preimage meas.nullMeasurableSet).symm
  refine eq.le.trans (measureReal_mono (fun _ w=>?_) (measure_ne_top _ _))
  obtain ⟨i,hi⟩:=vertical_hits_nine hn (sub w)
  exact mem_iUnion.mpr ⟨i,hi⟩

#print axioms vertical_hits_nine
#print axioms concrete_horizontal_le_screens
end KiwiLean.R404.Triangular.GPSPlane