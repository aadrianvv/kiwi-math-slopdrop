import KiwiLean.R404.Dec24GPSSpatialMarkMargin
import KiwiLean.R404.Dec24GPSNativeMacroDisk
import KiwiLean.R404.Dec24GPSPivotalWindowPower
import KiwiLean.R404.TriangularOrdinaryArmRatio
import KiwiLean.R404.Dec24UniformNolinCircuits
import KiwiLean.R404.Dec24PublishedNolinWindows

/-! The cutoff is chosen from the ordinary signed quad law before the
number, positions or pairwise distances of the marks. At each finite
tuple the usual four-arm available window bootstraps the microscopic
coefficient, circuit/arm ratio and lower bound on the denominator.
There are no pointed limits, limits of cutoffs, or random occupation
measures among these inputs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms
open scoped ENNReal NNReal Topology
theorem cofinal_spatial_eq6_of_shortcuts {σ:Type*} [Nonempty σ] {lam:ℝ}
    (P:σ→NearCriticalSpatialPath lam) (ν:ProbabilityMeasure State)
    (cofinal:∀j (R:ℕ→ℝ) (rp:∀n,0<R n),Tendsto R atTop atTop →
      Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,(P j).p (R n))) atTop (𝓝 ν))
    (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {c η E H ε q g γ d:ℝ} (cp:0<c)(ηp:0<η)(ep:0<E)(H1:1≤H)
    (disk:KiwiLean.R398.Arm.DiskPrefactor c η) (window:Clock.Window E H)
    (strips : PublishedStrips ε q g γ)
    (rails : ∀ {m : ℕ}, ∀ y : Fin m → ℝ×ℝ, ∀ j, ∃ b W β : ℝ,
      0 < b ∧ b ≤ 1 ∧ 0 ≤ W ∧ 0 < β ∧ ShortcutUnitPublishedInputs ((P j).rounded y).p b W β)
    (sharp4:Clock.PowerOrder (fun R=>Clock.weight (Clock.diskExit R)) d) (L:ℝ):
    ∃K≥L, ∀(m:ℕ),0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y := by
  obtain ⟨K,KL,Kp,good⟩:=native_cofinal_good_cutoff ν L
  refine ⟨K,KL,?_⟩
  intro m mp y hy
  let _ : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  let f:=fun j=>(P j).rounded y
  obtain ⟨r,rr,four⟩:=window.multipoint ep f (b₀:=1) one_pos
  obtain ⟨v,hv,U,U1,multi,_⟩:=four.both rr.1 H1 cp ηp disk
  obtain ⟨qc,qcp,cs⟩:=multipoint_ordinary_circuits f strips hv.1 sharp4
  let q0:=min qc (1/2:ℝ≥0)
  have q0p:0<q0:=lt_min qcp (by norm_num)
  have q01:q0<1:=(min_le_right qc (1/2)).trans_lt (by norm_num)
  have circ : MultipointCircuitBounds f v q0 := by
    intro j b bpos small
    filter_upwards [cs j b bpos small] with R H i t ht htr
    exact (show (q0:ℝ≥0∞)≤(qc:ℝ≥0∞) from ENNReal.coe_le_coe.mpr (min_le_left _ _)).trans (H i t ht htr)
  obtain ⟨d0,hd0,Ka,Ka1,ord⟩:=multi.ordinary hv.1 U1 cp ηp disk circ
  obtain ⟨M,D,env⟩:=Pivotal.criticalEnvelope_of_disk cp ηp disk
  obtain ⟨u,hu,ready⟩:=multi.ready hv.1 U1 M D
  let B:=Pivotal.pivotalSumConstant (Pivotal.completeCoeff M D U)
  have nn:0≤B:=Pivotal.pivotalSumConstant_nonneg
    ((zero_le_one.trans U1).trans (Pivotal.completeCoeff_ge _ _ _))
  have mic:=locatedMicroscopicArmBound_of_pivotal disk cp ηp nn
    (centeredArmPivotalGrowth_of_armPower (ready.armPower env U1))
  obtain ⟨b,hb,bs,br⟩:=finite_spatial_mark_margin Kp (lt_min hu.1 hd0.1) y hy
  have bu:b≤u:=hb.2.le.trans (min_le_left _ _)
  have bd:b≤d0:=hb.2.le.trans (min_le_right _ _)
  obtain ⟨bM,bMp,low⟩:=multi.annulusLower hv.1 U1 cp ηp disk
  have macroscopic:NativeWeakMacro ν f:={
    straighten:=chart
    ordinary:=rails y
    cofinal:=cofinal
    maxArmRadius:=bM
    maxArmRadius_pos:=bMp
    annulusLower:=low }
  have hz0:spatialPhysicalMarks y 0=0:=by
    simp only [spatialPhysicalMarks,Fin.cons_zero,equilateralCoordinates_zero]
  refine ⟨b,c,(4*((|lam|+1)*B+1)+c)/c,q0,Ka,hb.1,cp,by positivity,bs,br,q0p,q01,Ka1,?_,ord.restrict bd,?_⟩
  · intro j a ap ab
    exact mic j a ap (ab.trans_le bu)
  · exact macroscopic.macroDiskLimits_of_good_cutoff hb.1 Kp hz0 bs good

theorem cofinal_spatial_eq6 {σ:Type*} [Nonempty σ] {lam:ℝ}
    (P:σ→NearCriticalSpatialPath lam) (ν:ProbabilityMeasure State)
    (cofinal:∀j (R:ℕ→ℝ) (rp:∀n,0<R n),Tendsto R atTop atTop →
      Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,(P j).p (R n))) atTop (𝓝 ν))
    (chart:GPSArc.InteriorArcCharts PhysicalPlane)
    {c η E H ε q g γ A C β d:ℝ} (cp:0<c)(ηp:0<η)(ep:0<E)(H1:1≤H)
    (disk:KiwiLean.R398.Arm.DiskPrefactor c η) (window:Clock.Window E H)
    (ordinary:PublishedNolin ε A q g γ) (C0:0≤C)(bp:0<β)(six:CriticalSix C β)
    (sharp4:Clock.Sharp (fun R=>Clock.weight (Clock.diskExit R)) d) (L:ℝ):
    ∃K≥L, ∀(m:ℕ),0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y := by
  refine cofinal_spatial_eq6_of_shortcuts P ν cofinal chart cp ηp ep H1 disk window
    ordinary.toPublishedStrips ?_ sharp4.powerOrder L
  intro m y j
  obtain ⟨x,W,xp,x1,W0,rails⟩ := multipoint_shortcut_inputs ((P j).rounded y)
    ordinary C0 bp six sharp4
  exact ⟨x,W,β,xp,x1,W0,bp,rails⟩

#print axioms cofinal_spatial_eq6_of_shortcuts
#print axioms cofinal_spatial_eq6
end KiwiLean.R404.Triangular.GPSPlane
end
