import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.Dec23RectFromUniformFour
import KiwiLean.R404.TriangularMultipointFourPower
import KiwiLean.R404.TriangularOrdinaryArmRatio
import KiwiLean.R404.TriangularRectRSWMacroArm
import KiwiLean.R404.TriangularSpatialArmWindow
import KiwiLean.R404.TriangularRemoveVolumeCutoff

/-! Native off-diagonal marks: all located microscopic arm errors,
inside-out conditional arm ratios, open blocking circuits, and Riemann
majorants implied by the *same* raw four-box bound. Only cofinal
macroscopic disk decisions are left for the quad limit. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal NNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

def CofinalMacroDiskLaws : Prop :=
  ∀ (lam:ℝ) (P:Bool→NearCriticalSpatialPath lam) (L:ℝ),∃K≥max 1 L,
  ∀(m:ℕ),0<m→∀(y:Fin m→ℝ×ℝ),spatialInterior K y→MultipointMacroDiskLimits (fun j=>(P j).rounded y) K

private theorem width_inside_between {p u:Icc (0:ℝ) 1} (h:(u:ℝ)∈betweenCritical p):
    |(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|:=by
  have hu:(u:ℝ)∈paramSpan p:=by
    simpa only [paramSpan,betweenCritical,show (critical:ℝ)=1/2 from rfl,min_comm (p:ℝ),max_comm (p:ℝ)] using h
  exact closer ⟨hu.1.le,hu.2.le⟩

theorem common_rect_arms {ι σ:Type*} {z:ι→PhysicalPlane} {o:ι} {lam c η K:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam) (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow (|lam|+1) K):
    ∃A≥1, ∀j,∀ᶠ R:ℝ in atTop,∀u:Icc (0:ℝ) 1,
      (u:ℝ)∈betweenCritical ((f j).p R) ∪ betweenCritical (unitInterval.symm ((f j).p R))→RectArmPower u ⌊1*R⌋₊ A:=by
  obtain ⟨A,Ap,H⟩:=uniform_full_rect_arms hc hη disk (by positivity) K1 raw
  refine ⟨A,Ap,?_⟩
  intro j
  filter_upwards [H,(f j).parameter_window_eventually] with R tests near u hu
  rw [one_mul]
  apply tests
  rcases hu with hu|hu
  · exact (width_inside_between hu).trans near
  exact (width_inside_between hu).trans ((reflected_radius _).le.trans near)

theorem multipoint_ports_from_raw_four {ι σ:Type*} {z:ι→PhysicalPlane} {o:ι} {lam c η K b:ℝ}
    (f:σ→NearCriticalMultipointPath z o lam) (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow (|lam|+1) K) (bp:0<b) (b1:b≤1/2):
    ∃ d ∈ Ioc (0:ℝ) b, ∃(C:ℝ) (q A:ℝ≥0),0≤C ∧ 0<q ∧ q<1 ∧ 1≤A ∧
      LocatedMicroscopicArmBound f d c C ∧ MultipointOrdinaryInputs f d q A:=by
  have four:MultipointFourPower f b K:=by
    intro j v vp vb
    filter_upwards [raw,(f j).parameter_window_eventually,eventually_gt_atTop (0:ℝ)] with R F near Rp u hu
    exact (F u ((closer (q:=u) (p:=(f j).p R) ⟨hu.1.le,hu.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show v≤1 by linarith) Rp.le)
  obtain ⟨d,hd,H,H1,multi,_⟩:=four.both bp K1 hc hη disk
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  obtain ⟨w,hw,ready⟩:=multi.ready hd.1 H1 M D
  have Pw:=ready.armPower env H1
  let C₀:=pivotalSumConstant (completeCoeff M D H)
  have C0:0≤C₀:=pivotalSumConstant_nonneg ((zero_le_one.trans H1).trans (completeCoeff_ge _ _ _))
  have mic:=locatedMicroscopicArmBound_of_pivotal disk hc hη C0 (centeredArmPivotalGrowth_of_armPower Pw)
  obtain ⟨J,J1,test⟩:=common_rect_arms f hc hη disk K1 raw
  obtain ⟨q,qp,circ⟩:=ordinaryCircuit_of_rect_arms f hd.1 (show (0:ℝ)<1 by norm_num) J1 test
  let q':=min q (1/2:ℝ≥0)
  have qp':0<q':=lt_min qp (by norm_num)
  have q1':q'<1:=(min_le_right _ _).trans_lt (by norm_num)
  have cir':MultipointCircuitBounds f d q':=by
    intro j v v0 vd
    filter_upwards [circ j v v0 vd] with R H i t ht ts
    exact (by exact_mod_cast (min_le_left q (1/2:ℝ≥0)) : (q':ℝ≥0∞)≤q).trans (H i t ht ts)
  obtain ⟨v,hv,A,A1,ord⟩:=multi.ordinary hd.1 H1 hc hη disk cir'
  let r:=min v w
  have rp:0<r:=lt_min hv.1 hw.1
  have rv:r≤v:=min_le_left _ _
  have rw':r≤w:=min_le_right _ _
  refine ⟨r,⟨rp,(rv.trans hv.2).trans hd.2⟩,(4*((|lam|+1)*C₀+1)+c)/c,q',A,by positivity,qp',q1',A1,?_,ord.restrict rv⟩
  exact fun j u up ur=>mic j u up (ur.trans_le rw')

theorem mark_separation {m:ℕ} {K:ℝ} {y:Fin m→ℝ×ℝ} (Kp:0<K) (inside:spatialInterior K y):
    ∃b:ℝ,0<b ∧ b≤1/2 ∧ Pairwise (fun i j=>4*b<dist (spatialPhysicalMarks y i) (spatialPhysicalMarks y j)) ∧
      ∀i,dist (spatialPhysicalMarks y i) 0+b<K:=by
  let z:=spatialPhysicalMarks y
  have inj:Function.Injective z:=equilateralCoordinates_injective.comp inside.1
  have far:∀i,dist (z i) 0<K:=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [z,spatialPhysicalMarks,equilateralCoordinates_zero] using Kp
    simpa only [z,spatialPhysicalMarks,Fin.cons_succ,dist_zero_right] using inside.2 j
  let f (u:Fin (m+1)×Fin (m+1)):=if u.1=u.2 then 1 else dist (z u.1) (z u.2)/8
  let g (i:Fin (m+1)):=(K-dist (z i) 0)/2
  have fp:∀x,0<f x:=by
    intro x
    unfold f
    split_ifs with h
    · norm_num
    exact div_pos (dist_pos.mpr (fun e=>h (inj e))) (by norm_num)
  have gp:∀i,0<g i:=fun i=>half_pos (sub_pos.mpr (far i))
  let S:=Finset.univ.image f
  let T:=Finset.univ.image g
  have Sp:S.Nonempty:=Finset.univ_nonempty.image f
  have Tp:T.Nonempty:=Finset.univ_nonempty.image g
  have sp:0<S.min' Sp:=by obtain ⟨x,_,eq⟩:=Finset.mem_image.mp (Finset.min'_mem S Sp); rw [←eq]; exact fp x
  have tp:0<T.min' Tp:=by obtain ⟨x,_,eq⟩:=Finset.mem_image.mp (Finset.min'_mem T Tp); rw [←eq]; exact gp x
  let b:=min (1/2:ℝ) (min (S.min' Sp) (T.min' Tp))
  have bp:0<b:=lt_min (by norm_num) (lt_min sp tp)
  refine ⟨b,bp,min_le_left _ _,?_,?_⟩
  · intro i j ij
    have bound:b≤f (i,j):=(min_le_right _ _).trans ((min_le_left _ _).trans (Finset.min'_le S _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))
    have eq:f (i,j)=dist (z i) (z j)/8:=by simp [f,ij]
    rw [eq] at bound
    linarith only [bound,bp]
  intro i
  have bound:b≤g i:=(min_le_right _ _).trans ((min_le_right _ _).trans (Finset.min'_le T _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  change b≤(K-dist (z i) 0)/2 at bound
  linarith only [bound,bp]

theorem good_spatial_cutoffs_from_macro_and_four {c η E K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Ep:0<E) (K1:1≤K) (win:Clock.Window E K) (macroLaw:CofinalMacroDiskLaws):
    ∀(lam:ℝ) (P:Bool→NearCriticalSpatialPath lam) (L:ℝ),∃k≥L,GoodSpatialCutoff P k:=by
  intro lam P L
  obtain ⟨J,J1,raw⟩:=win.uniform Ep K1 (|lam|+1) (by positivity)
  obtain ⟨a,q,t,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (by positivity) J1 (show (0:ℝ)<1 by norm_num) raw
  have near (j:Bool):∀ᶠ R:ℝ in atTop, |((P j).p R:ℝ)-(critical:ℝ)|≤(|lam|+1)*R^(-(3/4:ℝ)):=
    ((P j).rounded (fun _:Fin 1=>(0:ℝ×ℝ))).parameter_window_eventually
  have origin:SpatialOriginArmWindow P 1 U:=by
    apply SpatialOriginArmWindow.of_fullPlaneArm
    intro j
    filter_upwards [G.laws,near j] with R h n l pos size
    exact ((h ((P j).p R) n).2.2 0 l pos size).2
  obtain ⟨k,kl,macroP⟩:=macroLaw lam P L
  have kp:0<k:=zero_lt_one.trans_le ((le_max_left _ _).trans kl)
  obtain ⟨A,A0,Aarm⟩:=origin.cutoffMajorant (by norm_num) G.upper_pos.le k
  refine ⟨k,(le_max_right _ _).trans kl,A,A0,Aarm,?_⟩
  intro m mp y inside
  obtain ⟨b,bp,b1,sep,far⟩:=mark_separation kp inside
  obtain ⟨v,hv,C,q',A',C0,qp,q1,A1,mic,ord⟩:=multipoint_ports_from_raw_four (fun j=>(P j).rounded y) hc hη disk J1 raw bp b1
  refine ⟨v,c,C,q',A',hv.1,hc,C0,?_,?_,qp,q1,A1,mic,ord,macroP m mp y inside⟩
  · intro i j ij
    linarith only [sep ij,hv.2]
  intro i
  linarith only [far i,hv.2]

#print axioms multipoint_ports_from_raw_four
#print axioms good_spatial_cutoffs_from_macro_and_four
end KiwiLean.R404.Triangular
