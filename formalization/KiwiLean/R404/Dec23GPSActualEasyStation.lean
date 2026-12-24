import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.Dec23NolinIndependentSlabs
import Mathlib.Analysis.Convex.PathConnected
/-! An actual (integer) easy rhombus crossing supplies a compact
connected open crossing of ONE fixed charted quad in the literal
Voronoi encoding. The centers' piecewise-linear path stays inside
the actual sides, so no regularity of an open Euclidean cluster or
uniform boundary-continuity assumption is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

/-- Global inverse of the equilateral embedding in lattice units. -/
def axisEquiv : Plane ≃ₗ[ℝ] ℝ×ℝ where
  toFun z := (z 0-z 1/Real.sqrt 3, 2*z 1/Real.sqrt 3)
  invFun v := WithLp.toLp 2 ![v.1+v.2/2,Real.sqrt 3*v.2/2]
  left_inv z := by
    have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i
    fin_cases i <;> simp <;> field_simp [d]; ring
  right_inv v := by
    have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext <;> simp <;> field_simp [d]; ring
  map_add' x y := by
    apply Prod.ext <;> simp only [PiLp.add_apply,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c z := by
    apply Prod.ext <;> simp only [PiLp.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

def easyStation : Quad Plane := ⟨axisEquiv.toContinuousLinearEquiv.toHomeomorph,0,1,1,zero_lt_one,zero_lt_one⟩

private theorem easy_region_convex : Convex ℝ (rectangle easyStation) := by
  let Q : Set (ℝ×ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have E:rectangle easyStation=axisEquiv ⁻¹' Q:=by
    ext z
    change (0≤(axisEquiv z).1 ∧ (axisEquiv z).1≤1 ∧ |(axisEquiv z).2|≤1) ↔ _
    change _ ↔ (0≤(axisEquiv z).1 ∧ (axisEquiv z).1≤1) ∧ -1≤(axisEquiv z).2 ∧ (axisEquiv z).2≤1
    rw [abs_le]
    tauto
  rw [E]
  exact ((convex_Icc (0:ℝ) 1).prod (convex_Icc (-1:ℝ) 1)).linear_preimage axisEquiv.toLinearMap

theorem station_center (R:ℝ)(x:Site):axisEquiv (scaled R x)=((x.1:ℝ)/R,(x.2:ℝ)/R):=by
  have d:Real.sqrt 3≠0:=ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  apply Prod.ext <;> simp [axisEquiv,scaled,equilateral,smul_eq_mul] <;> field_simp [d]; ring

private theorem station_inside {n:ℕ}(hn:0<n){x:Site}(h:x∈axisRectangle 0 (-(n:ℤ)) n (2*n)):
    scaled (n:ℝ) x ∈ rectangle easyStation:=by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have L: (0:ℤ)≤x.1:=h.1.1
  have R:x.1≤(n:ℤ):=by simpa only [zero_add] using h.1.2
  have B:-(n:ℤ)≤x.2:=h.2.1
  have T:x.2≤(n:ℤ):=by have :=h.2.2;push_cast at this;omega
  change 0≤(axisEquiv _).1 ∧ (axisEquiv _).1≤1 ∧ |(axisEquiv _).2|≤1
  rw [station_center]
  exact ⟨div_nonneg (by exact_mod_cast L) np.le,(div_le_one np).mpr (by exact_mod_cast R),
    abs_le.mpr ⟨(le_div_iff₀ np).mpr (by simpa only [neg_one_mul] using (show -(n:ℝ)≤(x.2:ℝ) by exact_mod_cast B)),
    (div_le_one np).mpr (by exact_mod_cast T)⟩⟩

theorem actual_rhombus_crosses_station {n:ℕ}(hn:0<n){ω:Config}
    (openR:ω∈horizontalRect 0 (-(n:ℤ)) n (2*n)) :
    crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation := by
  obtain ⟨a,b,ha,hb,P⟩:=openR
  let D:=openSites ω ∩ axisRectangle 0 (-(n:ℤ)) n (2*n)
  let V:=⋃ z∈openSites ω,tile (n:ℝ) z
  let H:=rectangle easyStation∩V
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have mem {x:Site}(hx:x∈D):scaled (n:ℝ) x ∈ H:=
    ⟨station_inside hn hx.2,mem_iUnion₂.mpr ⟨x,hx.1,center_mem_tile _ _⟩⟩
  have join {i j:Site}(w:Walk D i j):JoinedIn H (scaled (n:ℝ) i) (scaled (n:ℝ) j) := by
    obtain ⟨hi,steps⟩:=w
    induction steps with
    | refl => exact JoinedIn.refl (mem hi)
    | @tail j k pref step ih =>
      have hj: j∈D:=(show Walk D i j from ⟨hi,pref⟩).target_mem
      apply ih.trans
      apply JoinedIn.of_segment_subset
      intro z hz
      refine ⟨easy_region_convex.segment_subset (mem hj).1 (mem step.2).1 hz,?_⟩
      rw [segment_eq_image'] at hz
      obtain ⟨r,⟨r0,r1⟩,rfl⟩:=hz
      rcases segment_step_mem_tiles np step.1 r0 r1 with u|u
      · exact mem_iUnion₂.mpr ⟨j,hj.1,u⟩
      · exact mem_iUnion₂.mpr ⟨k,step.2.1,u⟩
  obtain ⟨f,hf⟩:=join P
  have wA: |(axisEquiv (scaled (n:ℝ) a)).2|≤1:=(mem P.1).1.2.2
  have wB: |(axisEquiv (scaled (n:ℝ) b)).2|≤1:=(mem P.target_mem).1.2.2
  refine ⟨range f,isCompact_range f.continuous,isPreconnected_range f.continuous,range_subset_iff.mpr hf,
    ⟨_,⟨0,f.source⟩,?_,wA⟩,_,⟨1,f.target⟩,?_,wB⟩
  · change (axisEquiv (scaled (n:ℝ) a)).1=0
    rw [station_center,ha];simp
  · change (axisEquiv (scaled (n:ℝ) b)).1=1
    rw [station_center,hb];simp [np.ne']

theorem easy_le_station (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n):
    Nolin.easyCross p n ≤ (siteLaw p).real {ω|crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation} :=
  (Nolin.horizontal_translate_le p 0 0 0 (-(n:ℤ)) n (2*n)).trans
    (measureReal_mono (fun _ h=>actual_rhombus_crosses_station hn h) (measure_ne_top _ _))

#print axioms easy_region_convex
#print axioms actual_rhombus_crosses_station
#print axioms easy_le_station
end KiwiLean.R404.Triangular.GPSPlane