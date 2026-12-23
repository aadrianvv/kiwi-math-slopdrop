import KiwiLean.R404.Dec23GPSLocalTileFacts
import Mathlib.Topology.MetricSpace.Closeds

/-! The closed occupied hexagons in the actual percolation crossing process
and **their own** lattice centers represent the same macroscopic Hausdorff
family up to 2/(3R). This is uniform in the coloring, number of clusters,
and the finite box; the empty collection is allowed. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane

def centerPiece (R:ℝ) (K:Finset Site) (kn:K.Nonempty):NonemptyCompacts Plane :=
  ⟨⟨scaled R '' (K:Set Site),(K.finite_toSet.image _).isCompact⟩,kn.to_set.image _⟩

def hexPiece {R:ℝ} (rp:0<R) (K:Finset Site) (kn:K.Nonempty):NonemptyCompacts Plane :=
  ⟨⟨⋃i∈(K:Set Site),tile R i,K.finite_toSet.isCompact_biUnion (fun i _=>tile_compact rp i)⟩,
    let ⟨i,hi⟩:=kn
    ⟨scaled R i,mem_iUnion₂.mpr ⟨i,hi,center_mem_tile _ _⟩⟩⟩

theorem hex_center_error {R:ℝ} (rp:0<R) (K:Finset Site) (kn:K.Nonempty):
    dist (centerPiece R K kn) (hexPiece rp K kn)≤(2/3:ℝ)*R⁻¹ :=by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have pos:0≤(2/3:ℝ)*R⁻¹:=by positivity
  apply hausdorffDist_le_of_mem_dist pos
  · rintro a ⟨i,hi,rfl⟩
    exact ⟨scaled R i,mem_iUnion₂.mpr ⟨i,hi,center_mem_tile _ _⟩,(dist_self _).trans_le pos⟩
  · intro a ha
    obtain ⟨i,hi,inside⟩:=mem_iUnion₂.mp ha
    exact ⟨scaled R i,⟨i,hi,rfl⟩,dist_to_equilateralVoronoi_center_le rp inside⟩

def physicalBag {I:Type*} [Finite I] (K:I→NonemptyCompacts Plane):Compacts (NonemptyCompacts Plane):=
  ⟨Set.range K,(Set.finite_range K).isCompact⟩

theorem hex_bag_error {I:Type*} [Finite I] {R:ℝ} (rp:0<R) (K:I→Finset Site) (kn:∀i,(K i).Nonempty):
    edist (physicalBag (fun i=>centerPiece R (K i) (kn i))) (physicalBag (fun i=>hexPiece rp (K i) (kn i)))≤
      ENNReal.ofReal ((2/3:ℝ)*R⁻¹) :=by
  rw [Compacts.edist_eq]
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨i,rfl⟩;refine ⟨hexPiece rp (K i) (kn i),⟨i,rfl⟩,?_⟩
    rw [edist_dist];exact ENNReal.ofReal_le_ofReal (hex_center_error rp (K i) (kn i))
  · rintro _ ⟨i,rfl⟩;refine ⟨centerPiece R (K i) (kn i),⟨i,rfl⟩,?_⟩
    rw [edist_comm,edist_dist];exact ENNReal.ofReal_le_ofReal (hex_center_error rp (K i) (kn i))

/-- The bijection between matching components at distinct meshes is not an
input; inside one mesh one uses the identical components. -/
theorem centers_of_hex_limit {J:Type*} {l:Filter J} {R:J→ℝ} (rp:∀j,0<R j)
    (I:J→Type*) [∀j,Finite (I j)] (K:∀j,I j→Finset Site) (kn:∀j i,(K j i).Nonempty)
    {A:Compacts (NonemptyCompacts Plane)} (mesh:Tendsto (fun j=>(R j)⁻¹) l (𝓝 0))
    (lim:Tendsto (fun j=>physicalBag (fun i=>hexPiece (rp j) (K j i) (kn j i))) l (𝓝 A)):
    Tendsto (fun j=>physicalBag (fun i=>centerPiece (R j) (K j i) (kn j i))) l (𝓝 A) :=by
  let c:=fun j=>physicalBag (fun i=>centerPiece (R j) (K j i) (kn j i))
  let h:=fun j=>physicalBag (fun i=>hexPiece (rp j) (K j i) (kn j i))
  have gap:Tendsto (fun j=>edist (c j) (h j)) l (𝓝 0):=by
    have rhs:Tendsto (fun j=>ENNReal.ofReal ((2/3:ℝ)*(R j)⁻¹)) l (𝓝 0):=by
      have z:Tendsto (fun j=>(2/3:ℝ)*(R j)⁻¹) l (𝓝 0):=by simpa only [mul_zero] using mesh.const_mul (2/3:ℝ)
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp z
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rhs (fun _=>bot_le) (fun j=>hex_bag_error (rp j) (K j) (kn j))
  change Tendsto c l (𝓝 A)
  apply (EMetric.tendsto_nhds (f:=l) (u:=c) (a:=A)).mpr;intro ε ep
  have hh:Tendsto (fun j=>edist (h j) A) l (𝓝 0):=by
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    exact ((EMetric.tendsto_nhds (f:=l) (u:=h) (a:=A)).mp lim e he).mono (fun j hj=>hj.le)
  have sum:Tendsto (fun j=>edist (c j) (h j)+edist (h j) A) l (𝓝 0):=by simpa only [add_zero] using gap.add hh
  filter_upwards [sum.eventually (eventually_lt_nhds ep)] with j close
  exact (edist_triangle _ _ _).trans_lt close

#print axioms hex_bag_error
#print axioms centers_of_hex_limit
end KiwiLean.R404.Triangular.GPSPlane
