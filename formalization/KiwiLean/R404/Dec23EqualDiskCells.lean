import KiwiLean.R404.Dec23CartesianTerminalGrid
import KiwiLean.R404.TriangularEuclideanMultipointCutoff
/-! An actual common-radius disk geometry for the two-terminal diagram.
The measured cells remain disjoint Cartesian squares; their enlarged
*unweighted* terminals are equal Euclidean disks. No Yao assumption at
positive bias or convergence of tilted areas is being used here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def scaledAddress (R h:ℝ)(z:Site):Fin 2→ℤ:=
  fun i=>⌊(scaledEquilateral R z) i/(2*h)⌋

theorem center_closed_disk_cover (R:ℝ){h e:ℝ}(hp:0<h)(he:2*h≤e)(z:Site):
    z∈locatedDisk R (cartesianTileCenter h (scaledAddress R h z)) e:=by
  let x:=scaledEquilateral R z
  let c:=cartesianTileCenter h (scaledAddress R h z)
  have diff (i:Fin 2):|x i-c i|≤h:=by
    let j:=⌊x i/(2*h)⌋
    have low:(j:ℝ)*(2*h)≤x i:=(le_div_iff₀ (by positivity)).mp (Int.floor_le _)
    have high:x i<((j:ℝ)+1)*(2*h):=(div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one (x i/(2*h)))
    change |x i-((j:ℝ)*(2*h)+h)|≤h
    exact abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩
  have sq (i:Fin 2):(x i-c i)^2≤h^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (diff i) 2
  have E:dist x c^2=(x 0-c 0)^2+(x 1-c 1)^2:=by
    rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  change dist x c≤e
  apply le_trans _ he
  by_contra! gt
  have high:=pow_le_pow_left₀ (by positivity:0≤2*h) gt.le 2
  nlinarith only [sq 0,sq 1,E,high,sq_pos_of_pos hp]

private theorem physical_center_scale {R:ℝ}(rp:0<R)(x y:Site):
    dist (equilateral x) (equilateral y)=dist (scaledEquilateral R x) (scaledEquilateral R y)*R:=by
  rw [dist_scaledEquilateral_eq rp,div_mul_cancel₀ _ rp.ne',dist_eq_norm,←equilateral_sub_eq]
  rfl

private theorem lattice_vs_dist (x y:Site):(latticeDist x y:ℝ)≤2*dist (equilateral x) (equilateral y):=by
  rw [dist_comm,dist_eq_norm,←equilateral_sub_eq];exact latticeRadius_le_twice_euclidean (y-x)

theorem disk_cell_small {R e:ℝ}{s:ℕ}(rp:0<R)(fits:4*e*R≤((s-1:ℕ):ℝ))
    {c:PhysicalPlane}{x:Site}(own:x∈locatedDisk R c e):
    locatedDisk R c e⊆boxAround x (s-1):=by
  intro y yy
  have tri:=dist_triangle (scaledEquilateral R x) c (scaledEquilateral R y)
  rw [dist_comm c (scaledEquilateral R y)] at tri
  have H:dist (scaledEquilateral R x) (scaledEquilateral R y)≤2*e:=
    tri.trans (by linarith only [show dist (scaledEquilateral R x) c≤e from own,show dist (scaledEquilateral R y) c≤e from yy])
  have A:=lattice_vs_dist x y
  rw [physical_center_scale rp] at A
  change latticeDist x y≤s-1
  exact_mod_cast (show (latticeDist x y:ℝ)≤((s-1:ℕ):ℝ) by nlinarith only [A,mul_le_mul_of_nonneg_right H rp.le,fits])

/-- Only far cells are tested for a pair. Everything omitted comes from
true root-to-site pairs at scaled lattice distance O(b), regardless of
the number of terminal cells or the sign of the physical parameter. -/
theorem disk_pair_far_or_short {a c:PhysicalPlane}{R e b:ℝ}(rp:0<R){x y:Site}
    (own:x∈locatedDisk R a e)(seen:y∈locatedDisk R c e):
    (2*b+2*e≤dist a c → 2*(b*R)≤dist (equilateral x) (equilateral y)) ∧
    (¬2*b+2*e≤dist a c → (latticeDist x y:ℝ)≤(4*b+8*e)*R):=by
  let u:=scaledEquilateral R x
  let v:=scaledEquilateral R y
  have ua:dist u a≤e:=own
  have vc:dist v c≤e:=seen
  have ac:=dist_triangle a u c
  have uc:=dist_triangle u v c
  have uv:=dist_triangle u a v
  have av:=dist_triangle a c v
  rw [dist_comm a u] at ac
  rw [dist_comm c v] at av
  constructor
  · intro separated
    have d:2*b≤dist u v:=by linarith only [separated,ac,uc,ua,vc]
    rw [physical_center_scale rp]
    exact (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right d rp.le)
  · intro near
    have d:dist u v≤2*b+4*e:=by linarith only [lt_of_not_ge near,ua,vc,av,uv]
    have H:=lattice_vs_dist x y
    rw [physical_center_scale rp] at H
    nlinarith only [H,mul_le_mul_of_nonneg_right d rp.le]

#print axioms center_closed_disk_cover
#print axioms disk_cell_small
#print axioms disk_pair_far_or_short
end KiwiLean.R404.Triangular.RecordCross
end
