import KiwiLean.R404.Dec23IntegerDiskClock
import KiwiLean.R404.Dec23GPSCofinalCutoffs
import KiwiLean.R404.Dec24SpatialPathCore
/-! One filter for ALL choices of mesh and microscopic bias whose actual
normalized raw tilt tends to λ. No continuity of λ ↦ limiting laws,
positivity of λ, or sign stability of the approaching tilt is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter GPSMarks
open scoped Topology
def rawNormalized (x:Mesh):ℝ:=((x.2:ℝ)-1/2)*(x.1.val)^(3/4:ℝ)
def linearWindow (t:ℝ):Filter Mesh:=
  Filter.comap (fun x:Mesh=>x.1.val) atTop ⊓ Filter.comap rawNormalized (𝓝 t)
instance linearWindow_countable (t:ℝ):(linearWindow t).IsCountablyGenerated:=by
  unfold linearWindow;infer_instance
theorem radius_in_linearWindow (t:ℝ):Tendsto (fun x:Mesh=>x.1.val) (linearWindow t) atTop :=
  tendsto_comap.mono_left inf_le_left
theorem raw_in_linearWindow (t:ℝ):Tendsto rawNormalized (linearWindow t) (𝓝 t) :=
  tendsto_comap.mono_left inf_le_right

theorem path_linearWindow {t:ℝ}(P:NearCriticalSpatialPath t)(R:ℕ→ℝ)(rp:∀i,0<R i)(big:Tendsto R atTop atTop) :
    Tendsto (fun n=>((⟨R n,rp n⟩,P.p (R n)):Mesh)) atTop (linearWindow t):=by
  apply tendsto_inf.mpr
  refine ⟨tendsto_comap_iff.mpr big,tendsto_comap_iff.mpr ?_⟩
  apply (P.parameter_limit.comp big).congr'
  filter_upwards [big.eventually P.parameter_eq] with i eq
  change P.parameter (R i)=((P.p (R i):ℝ)-1/2)*R i^(3/4:ℝ)
  rw [eq,add_sub_cancel_left,Real.rpow_neg (rp i).le,mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (rp i) _).ne',mul_one]

instance linearWindow_neBot (t:ℝ):NeBot (linearWindow t):=by
  let R (n:ℕ):ℝ:=n+1
  have pos(n:ℕ):0<R n:=by dsimp [R];positivity
  have big:Tendsto R atTop atTop:=tendsto_atTop_mono (fun n=>by dsimp [R];linarith)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  let P : NearCriticalSpatialPath t := {
    p := nearCriticalProbability t
    parameter := fun _ => t
    parameter_limit := tendsto_const_nhds
    parameter_eq := nearCriticalProbability_eventually_eq t }
  exact (path_linearWindow P R pos big).neBot

theorem roaming_disk_time {a:ℕ→ℝ}{d:ℝ}
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))(t:ℝ):
    Tendsto (fun x:Mesh=>linearTime a x.2 (integerRadius x.1.val)) (linearWindow t) (𝓝 (t*d)):=by
  have big:=radius_in_linearWindow t
  have S:=sharp.comp (integerRadius_diverges.comp big)
  have ratio:Tendsto (fun x:Mesh=>((integerRadius x.1.val:ℝ)/x.1.val)^(3/4:ℝ)) (linearWindow t) (𝓝 1):=by
    simpa only [Real.one_rpow,Function.comp_apply] using (integerRadius_ratio.comp big).rpow_const (p:=(3/4:ℝ)) (Or.inl one_ne_zero)
  have both:=(raw_in_linearWindow t).mul (S.mul ratio)
  rw [mul_one] at both
  apply both.congr
  intro x
  let r:=x.1.val
  let n:ℝ:=integerRadius r
  have np:0<n:=integerRadius_pos r
  have rp:0<r:=x.1.property
  have pow:n^(5/4:ℝ)*n^(3/4:ℝ)=n^2:=by rw [←Real.rpow_add np];norm_num
  change ((x.2:ℝ)-1/2)*r^(3/4:ℝ)*(a (integerRadius r)*n^(5/4:ℝ)*(n/r)^(3/4:ℝ))=
    ((x.2:ℝ)-1/2)*n^2*a (integerRadius r)
  calc
    _=((x.2:ℝ)-1/2)*(n^(5/4:ℝ)*n^(3/4:ℝ))*a (integerRadius r)*(r^(3/4:ℝ)*(r^(3/4:ℝ))⁻¹):=by
      rw [Real.div_rpow np.le rp.le,div_eq_mul_inv];ring
    _=_:=by rw [pow,mul_inv_cancel₀ (Real.rpow_pos_of_pos rp _).ne',mul_one]
#print axioms roaming_disk_time
#print axioms path_linearWindow
end KiwiLean.R404.Triangular.DiskThreshold
