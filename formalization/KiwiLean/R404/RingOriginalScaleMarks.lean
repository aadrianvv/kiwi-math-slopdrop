import KiwiLean.R404.RingReplicaMarkedBoundary
import KiwiLean.R404.RingReplicaScaleLimit
/-! # Putting same-board marked replicas into the actual remote size window
For each fixed source shape and any interior target relative radius, all large
real meshes admit same-shape replicas with the right strict size inequalities
and the right true boundary marks, without physical rotations. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Boundary KiwiLean.R404.Triangular
open scoped Topology
def replicaMagnification {V:Set Site} (_D:DiskMap V) (t α M:ℝ):ℝ:=M/(t*radius V/α)
theorem replica_physical_scale {V:Set Site} (D:DiskMap V) (dom:Domain V) {t α:ℝ}
    (tp:0<t) (ht:t<1) (ap:0<α) :
    Tendsto (fun M:ℝ=>radius (replicaBoard D t (replicaMagnification D t α M))/M) atTop (𝓝 α) :=by
  let c:=replicaMagnification D t α
  have mag:Tendsto c atTop atTop:=tendsto_id.atTop_div_const (div_pos (mul_pos tp D.pos) ap)
  have lim:=((replica_scale_converges D dom tp ht).comp mag).mul_const (α/t)
  rw [show t*(α/t)=α by field_simp [tp.ne']] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M mp
  dsimp only [Function.comp_apply,c,replicaMagnification]
  field_simp [tp.ne',mp.ne',D.pos.ne',ap.ne']
theorem original_marks_at_prescribed_scale {V:Set Site} (D:DiskMap V) (dom:Domain V)
    {α ε:ℝ} (one:1<α) (two:α<2) (ep:0<ε) :
    ∀ᶠ t:ℝ in 𝓝[<] 1,∀ᶠ M:ℝ in atTop,
       let c:=replicaMagnification D t α M;let W:=replicaBoard D t c
       Domain W ∧ M≤radius W ∧ radius W<2*M ∧ |radius W/M-α|<ε ∧
       ∀ (J:DiskMap W) (a:ℝ),∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
         dist (J.project X) (direction a)<ε ∧ dist ((c:ℂ)⁻¹*X) (D.map (direction a))<ε :=by
  filter_upwards [original_marks_on_replicas D dom ep] with t h
  obtain ⟨tp,ht,good⟩:=h
  have ap:0<α:=zero_lt_one.trans one
  have mag:Tendsto (replicaMagnification D t α) atTop atTop:=
    tendsto_id.atTop_div_const (div_pos (mul_pos tp D.pos) ap)
  have lim:=replica_physical_scale D dom tp ht ap
  filter_upwards [mag.eventually good,lim.eventually_const_lt one,lim.eventually_lt_const two,
    Metric.tendsto_nhds.mp lim ε ep,eventually_gt_atTop (0:ℝ)] with M g lo hi near mp
  refine ⟨g.1,?_,(div_lt_iff₀ mp).mp hi,near,g.2⟩
  simpa only [one_mul] using (le_div_iff₀ mp).mp lo.le
#print axioms original_marks_at_prescribed_scale
end KiwiLean.R398.Arm.Transform.Stop.Peel

