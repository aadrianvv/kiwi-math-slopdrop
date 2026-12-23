import KiwiLean.R404.Dec23SignedMomentTransfer
import KiwiLean.R404.Dec23MovingTagComparison
/-! Honest full physically vanishing window for ordinarily clipped volume
moments: |p-p_c|R^(3/4)→0. The comparison uses the true degree-sensitive
finite torus Russo bound, not an independently postulated nearcritical
multipoint law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function Pivotal PeriodicPlateau KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology Classical

theorem floor_root_packet {m:ℕ}(R:ℝ)(y:Fin m→ℝ×ℝ):
    (planeRoot (latticeFloorSite R ((Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y) 0))
      (fun j=>latticeFloorSite R (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y j)))=
    jointOrigin (Fin.cons (α:=fun _:Fin (m+1)=>Site) 0 (fun j=>latticeFloorSite R (y j))):=by
  have E:(fun j=>latticeFloorSite R (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y j))=Fin.cons (α:=fun _:Fin (m+1)=>Site) 0 (fun j=>latticeFloorSite R (y j)):=by
    funext j
    refine Fin.cases ?_ (fun _=>rfl) j
    exact latticeFloorSite_zero R
  rw [E,Fin.cons_zero,latticeFloorSite_zero]
  ext w
  exact forall_congr' (fun _=>mem_originCluster_iff_walk.symm)

theorem physical_zero_tag_change {ι:Type*}{l:Filter ι}
    {M D J:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0))
    {m:ℕ}(mp:0<m)(y:Fin m→ℝ×ℝ)(inj:Injective (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y)):
    Tendsto (fun n=>|sampledTagMass (p n) (R n) y-sampledTagMass critical (R n) y|) l (𝓝 0):=by
  let : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  let other:=fun i:Fin (m+1)=>(exists_ne i).choose
  have diff (i:Fin (m+1)):i≠other i:=(exists_ne i).choose_spec.symm
  have caps:∀ᶠ n in l,|(critical:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤1 ∧ |(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤1:=by
    filter_upwards [small.eventually (Iio_mem_nhds zero_lt_one)] with n h
    exact ⟨by simp,h.le⟩
  have H:=true_moving_many_tag_change env J1 four (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y) inj 0 other diff R (fun _=>critical) p inf zero_le_one caps small
  refine H.congr' ?_
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
  dsimp only
  rw [floor_root_packet,Fintype.card_fin,sampledTagMass,sampledTagMass,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _),mul_comm armExponent]

theorem zero_radius_prices {ι:Type*}{l:Filter ι}
    {M D J:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)) (K:ℝ):
    ∃A:ℝ,0≤A ∧ ∀ᶠ n in l,radiusPrice (p n) (R n) K A ∧ radiusPrice critical (R n) K A:=by
  obtain ⟨A,A1,G⟩:=eventual_tag_prices env J1 four
  let T:=euclideanCutoffBoxScale K
  have tp:0<T:=zero_lt_one.trans_le (le_max_left _ _)
  have sup:Tendsto (fun n=>T*R n) l atTop:=inf.const_mul_atTop tp
  have scaled:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (T*R n)^(3/4:ℝ)) l (𝓝 0):=by
    have H:=small.mul_const (T^(3/4:ℝ))
    rw [zero_mul] at H
    refine H.congr' ?_
    filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
    rw [Real.mul_rpow tp.le rp.le];ring
  refine ⟨A,zero_le_one.trans A1,?_⟩
  filter_upwards [G _ p sup scaled,inf.eventually (eventually_gt_atTop (0:ℝ))] with n prices rp
  have B (v:Icc (0:ℝ) 1)(close:|(v:ℝ)-(critical:ℝ)|≤|(p n:ℝ)-(critical:ℝ)|):radiusPrice v (R n) K A:=by
    intro d dp fit
    rw [←origin_fullPlaneArm_eq_radius dp]
    exact (prices v close).one 0 d dp (by change (d:ℝ)≤T*R n/2 at fit;linarith only [fit,mul_pos tp rp])
  exact ⟨B _ le_rfl,B _ (by simp)⟩

theorem true_zero_window_moments {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    {M D J:ℝ}(env:CriticalEnvelope M D)(J1:1≤J)(four:UniformFourBoxWindow 1 J)
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:ι→Icc (0:ℝ) 1)
    (small:Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)) (K:ℝ){m:ℕ}(mp:0<m):
    Tendsto (fun n=>(R n)^armExponent*((∫w,clippedSiteVolume (R n) K w^m ∂siteLaw (p n))-
      ∫w,clippedSiteVolume (R n) K w^m ∂siteLaw critical)) l (𝓝 0):=by
  obtain ⟨A,A0,arms⟩:=zero_radius_prices env J1 four inf p small K
  exact signed_clipped_moment_change inf p (fun _=>critical) K mp A0 arms (physical_zero_tag_change env J1 four inf p small mp)

#print axioms true_zero_window_moments
end KiwiLean.R404.Triangular.RecordCross
