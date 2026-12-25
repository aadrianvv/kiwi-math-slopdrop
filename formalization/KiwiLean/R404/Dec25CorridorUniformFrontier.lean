import KiwiLean.R404.Dec25CorridorFrontierDigitization
import KiwiLean.R404.Dec25CorridorStarBoundary
import KiwiLean.R404.Dec25CorridorPhysicalAxes

/-! Any fixed genuine star-polygon leaf is approximated along its *entire*
Euclidean boundary by actual triangular in-out lattice edges, on every
sufficiently fine mesh. No smooth-edge hypothesis or regular domain
approximation is introduced into the statement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Metric Set Filter
open scoped Topology Classical

private theorem fixed_frontier_edge {U:Set (ℝ×ℝ)}(op:IsOpen U){z:Plane}
    (inner:nativeAxes z∈closure U)(outer:nativeAxes z∈closure ((closure U)ᶜ))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop){ε:ℝ}(pos:0<ε) :
    ∀ᶠ n in atTop,∃x y:Site, adjacent x y ∧ axialAt (R n) x∈U ∧ axialAt (R n) y∉U ∧
      scaled (R n) x∈ball z ε ∧ scaled (R n) y∈ball z ε := by
  have nb:nativeAxes.symm ⁻¹' ball z ε ∈ 𝓝 (nativeAxes z):=by
    apply nativeAxes.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [nativeAxes.symm_apply_apply] using (ball_mem_nhds z pos)
  obtain ⟨δ,p,all⟩:=Metric.mem_nhds_iff.mp nb
  filter_upwards [frontier_hits_discrete_side op inner outer R rp inf p] with n hit
  obtain ⟨x,y,a,l,h,b,d⟩:=hit
  have cv(s:Site):nativeAxes.symm (axialAt (R n) s) = scaled (R n) s :=by
    rw [←show nativeAxes (scaled (R n) s)=axialAt (R n) s from axes_scaled ..,nativeAxes.symm_apply_apply]
  exact ⟨x,y,a,l,h,by simpa only [mem_preimage,cv] using all b,by simpa only [mem_preimage,cv] using all d⟩

private theorem physical_frontier_compact {I:Type*}[Finite I](a b:I→ℝ×ℝ):
    IsCompact (frontier (nativeAxes ⁻¹' rectUnion a b)) := by
  let box:I→Set (ℝ×ℝ):=fun i=>Icc (a i).1 (b i).1 ×ˢ Icc (a i).2 (b i).2
  have comp:IsCompact (⋃ i, box i):=isCompact_iUnion (fun _=>isCompact_Icc.prod isCompact_Icc)
  have incl:rectUnion a b⊆⋃i,box i:=by
    rintro z hz
    obtain ⟨i,⟨l,r⟩,s,t⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,⟨l.le,r.le⟩,s.le,t.le⟩
  have pre:IsCompact (nativeAxes ⁻¹' (⋃i,box i)) :=nativeAxes.isCompact_preimage.mpr comp
  exact pre.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans
    (closure_minimal (preimage_mono incl) pre.isClosed))

theorem uniform_star_frontier {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (kernel:∀i,aboutKernel c (a i) (b i)) (R:ℕ→ℝ)(rp:∀n,0<R n)
    (inf:Tendsto R atTop atTop){ε:ℝ}(pos:0<ε) :
    ∀ᶠ n in atTop,∀z∈frontier (nativeAxes ⁻¹' rectUnion a b), ∃ x y:Site,
      adjacent x y ∧ axialAt (R n) x∈rectUnion a b ∧ axialAt (R n) y∉rectUnion a b ∧
      dist (scaled (R n) x) z<ε ∧ dist (scaled (R n) y) z<ε := by
  let F:=frontier (nativeAxes ⁻¹' rectUnion a b)
  let rad:=ε/2
  have rd:0<rad:=by dsimp only [rad];positivity
  have cover:F⊆⋃w:↥F,ball w.val rad:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self rd⟩
  obtain ⟨small,full⟩:=(physical_frontier_compact a b).elim_finite_subcover (fun w:↥F=>ball w.val rad) (fun _=>isOpen_ball) cover
  have one(w:↥small) := by
    have front:nativeAxes w.val.val ∈ frontier (rectUnion a b):=by
      change w.val.val ∈ nativeAxes ⁻¹' frontier (rectUnion a b)
      rw [nativeAxes.preimage_frontier]
      exact w.val.property
    exact fixed_frontier_edge (isOpen_iUnion (fun _=>isOpen_Ioo.prod isOpen_Ioo)) front.1
      (no_hidden_slits a b c kernel front) R rp inf rd
  filter_upwards [Filter.eventually_all.mpr one] with n conn z hz
  obtain ⟨w,ws,near⟩:=mem_iUnion₂.mp (full hz)
  obtain ⟨x,y,e,xu,yu,l,h⟩:=conn ⟨w,ws⟩
  have extend {v:Plane}(d:v∈ball w.val rad):dist v z<ε:=by
    have t:=dist_triangle v w.val z
    have s:dist w.val z<rad:=by simpa only [mem_ball,dist_comm z w.val] using near
    change dist v w.val<rad at d
    dsimp only [rad] at d s
    linarith only [t,d,s]
  exact ⟨x,y,e,xu,yu,extend l,extend h⟩

#print axioms uniform_star_frontier
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
