import KiwiLean.S0003.BallFiniteOffsetFloor
/-! An actual radial point of the finite obstacle on each physical ray. This
specific continuous common lower radius feeds both the all-space capacity
and the bounded inner/outer collar, with the same quadratic price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def finiteAngularSupport (Y:ι→H) (e:sphere (0:H) 1):ℝ:=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>⟪e.val,Y i⟫)

theorem finiteAngularSupport_continuous (Y:ι→H):Continuous (finiteAngularSupport Y):=by
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro i _
  exact continuous_subtype_val.inner continuous_const

theorem finiteAngularSupport_bound (Y:ι→H) {B:ℝ} (bd:∀i,‖Y i‖≤B) (e:sphere (0:H) 1):
    |finiteAngularSupport Y e|≤B:=by
  obtain ⟨i,_,he⟩:=Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty
    (fun i=>⟪e.val,Y i⟫)
  have one:‖(e:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using e.property
  have b:=abs_real_inner_le_norm e.val (Y i)
  rw [one,one_mul] at b
  rw [finiteAngularSupport,he]
  exact b.trans (bd i)

theorem finite_offset_true_witness (Y:ι→H) {B ζ δ:ℝ} (dn:0≤δ) (off:δ*B≤1/8)
    (shr:ζ*δ≤1/4) (zn:0≤ζ) (bd:∀i,‖Y i‖≤B) (e:sphere (0:H) 1):
    let R:=1+δ*(finiteAngularSupport Y e-ζ)-2*B^2*δ^2
    0<R ∧ R≤2 ∧ R • e.val∈(⋃i,closedBall (δ • Y i) (1-ζ*δ)):=by
  classical
  let R:=1+δ*(finiteAngularSupport Y e-ζ)-2*B^2*δ^2
  have B0:0≤B:=(norm_nonneg _).trans (bd (Classical.choice ‹Nonempty ι›))
  have db0:0≤δ*B:=mul_nonneg dn B0
  have tr:2*B^2*δ^2≤1/32:=by
    have le: (δ*B)^2≤(1/8:ℝ)^2:=(sq_le_sq₀ db0 (by norm_num)).mpr off
    nlinarith only [le]
  have z0:=mul_nonneg zn dn
  have b:=abs_le.mp (finiteAngularSupport_bound Y bd e)
  have pl:0<R:=by dsimp only [R];nlinarith only [shr,off,tr,mul_le_mul_of_nonneg_left b.1 dn]
  have pu:R≤2:=by
    have q:=mul_le_mul_of_nonneg_left b.2 dn
    have qq:=mul_nonneg (sq_nonneg B) (sq_nonneg δ)
    dsimp only [R]
    nlinarith only [z0,off,q,qq]
  refine ⟨pl,pu,?_⟩
  have ne:Finset.univ.Nonempty:=@Finset.univ_nonempty ι _ _
  have unit:‖e.val‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using e.property
  have lo:=(abs_le.mp (union_microscopic_radial Finset.univ ne Y e.val unit ζ δ B dn
    (fun i _=>bd i) (by linarith) (by linarith))).1
  have dom:R≤Finset.univ.sup' ne (fun i=>rayExtent (1-ζ*δ) δ e.val (Y i)):=by
    dsimp only [R,finiteAngularSupport];linarith only [lo]
  obtain ⟨i,_,h⟩:=(union_ray_read Finset.univ ne Y e.val unit (1-ζ*δ) δ B R
    (by linarith) dn (fun i _=>bd i) (by linarith) pl.le).mpr dom
  exact mem_iUnion.mpr ⟨i,by simpa only [Metric.mem_closedBall,dist_eq_norm] using h⟩

#print axioms finite_offset_true_witness
end KiwiLean.S0003
