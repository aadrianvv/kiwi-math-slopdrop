import KiwiLean.R404.Dec23PhysicalZeroMoment
import KiwiLean.R404.Dec23SignedMeshCaps
/-! A true signed moving-mesh change of every normalized ordinary
microscopic correlation: only the limiting physical clock is fixed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function Pivotal PeriodicPlateau KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology Classical

theorem moving_samples_of_reference {ι:Type*}{l:Filter ι}
    {M D J:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1){lam:ℝ}
    (dose:Tendsto (fun n=>((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam))
    {m:ℕ}(mp:0<m)(y:Fin m→ℝ×ℝ)(inj:Injective (Fin.cons (0:ℝ×ℝ) y)){A:ℝ}
    (ref:Tendsto (fun r:ℝ=>sampledTagMass (nearCriticalProbability lam r) r y) atTop (𝓝 A)):
    Tendsto (fun n=>sampledTagMass (p n) (R n) y) l (𝓝 A):=by
  let : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  let other:=fun i:Fin (m+1)=>(exists_ne i).choose
  have diff (i:Fin (m+1)):i≠other i:=(exists_ne i).choose_spec.symm
  obtain ⟨caps,gap⟩:=signed_mesh_caps inf p dose
  have H:=true_moving_many_tag_change env J1 four (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y) inj 0 other diff R
    (fun n=>nearCriticalProbability lam (R n)) p inf (by positivity:0≤|lam|+1) caps gap
  have cmp:Tendsto (fun n=>sampledTagMass (p n) (R n) y-sampledTagMass (nearCriticalProbability lam (R n)) (R n) y) l (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine H.congr' ?_
    filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
    dsimp only
    rw [floor_root_packet,Fintype.card_fin,sampledTagMass,sampledTagMass,Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _),mul_comm armExponent]
  have V:=cmp.add (ref.comp inf)
  rw [zero_add] at V
  exact V.congr fun _=>sub_add_cancel _ _

#print axioms moving_samples_of_reference
end KiwiLean.R404.Triangular.RecordCross
