import KiwiLean.R404.Dec23SpatialFromMacroLaws
import KiwiLean.R404.TriangularGPSWeakTrajectory
import KiwiLean.R404.TriangularShortcutFixedGoodCutoff
import KiwiLean.R404.TriangularShortcutSixLocalExt

/-! One common macroscopic cutoff for *every* finite mark tuple, from the
actual one-time GPS weak convergence in its own clock. Four-arm, six-arm
and planar straightening enter as literal separate prior inputs; no
connectivity convergence, nonzero macroscopic disk, or spatial density
is assumed. The outer cutoff depends on lam and on the common state
law, NOT on the tuple, dimension or path. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

/-- The expected 2+β six-arm bound is needed only below one small fraction
of the physical scaling radius. Substantially weaker than a probability
bound on the conditional disk tests. -/
def LocalSixArmWindow : Prop :=
  ∀Λ:ℝ,0≤Λ→∃ d C β:ℝ,0<d ∧ d≤1 ∧ 0≤C ∧ 0<β ∧ ∀ᶠ R:ℝ in atTop,
    ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    ∀ (z:Site) (s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β)

private theorem cutoff_above {State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D:ShortcutQuadTopology State) (ν:ProbabilityMeasure State) (L:ℝ):
    ∃K≥max 1 L,D.goodOuterCutoff (ν:Measure State) K:=by
  by_contra! h
  let a:=max 1 L
  have no:∀ᵐ K ∂(volume:Measure ℝ), K∉Ioo a (a+1):=(D.ae_goodOuterCutoff (ν:Measure State)).mono
    (fun K good inside=>h K inside.1.le good)
  have bad:=measure_eq_zero_iff_ae_notMem.mpr no
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at bad
  linarith

theorem common_macro_disk_laws_from_GPS {State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ) (gps:GPSWeakStateLimitInput E law clock) {c₄ c η e K:ℝ}
    (clock_asym:Tendsto (fun R:ℝ=>clock R*R^(5/4:ℝ)) atTop (𝓝 c₄))
    (arc:ShortcutArcStraightening PhysicalPlane) (six:LocalSixArmWindow)
    (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η) (ep:0<e) (K1:1≤K) (win:Clock.Window e K):CofinalMacroDiskLaws:=by
  intro lam P L
  let ν:=law (2*c₄*lam)
  obtain ⟨Kcut,Kl,good⟩:=cutoff_above D ν L
  have Kp:0<Kcut:=zero_lt_one.trans_le ((le_max_left _ _).trans Kl)
  obtain ⟨J,J1,raw⟩:=win.uniform ep K1 (|lam|+1) (by positivity)
  refine ⟨Kcut,Kl,?_⟩
  intro m mp y inside
  letI : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  let f:=fun j=>(P j).rounded y
  obtain ⟨d,C,β,dp,d1,C0,βp,tests⟩:=six (|lam|+1) (by positivity)
  have sixp:MultipointShortcutSixPower f:=by
    apply MultipointShortcutSixPower.of_local_window
    intro j
    refine ⟨d,C,β,dp,d1,C0,βp,?_⟩
    filter_upwards [tests,(f j).parameter_window_eventually] with R H near
    exact H ((f j).p R) near
  obtain ⟨A,A1,rtest⟩:=common_rect_arms f hc hη disk J1 raw
  have unit:=sixp.shortcutUnitOrdinary (fun j=>blocking_of_rect_arms (f j).p (by positivity : 0≤|lam|+1) A1 (show (0:ℝ)<1 by norm_num) (f j).parameter_window_eventually (rtest j))
  have lower:=annulusLower_of_rect_arms f (show (0:ℝ)<1 by norm_num) A1 (fun j=>(rtest j).mono (fun R H u hu=>H u (Or.inl hu)))
  obtain ⟨W⟩:=ShortcutWeakMacroInputs.nonemptyOfGPSWeakStateLimit E law clock gps f clock_asym arc unit
    ⟨1,by norm_num,fun j i a b ap ab b1=>lower j i a b ap ab b1.le⟩
  obtain ⟨b,bp,_,sep,_⟩:=mark_separation Kp inside
  exact W.macroDiskLimits_of_good_cutoff bp Kp (by simp [spatialPhysicalMarks,equilateralCoordinates_zero]) sep good

#print axioms common_macro_disk_laws_from_GPS
end KiwiLean.R404.Triangular
