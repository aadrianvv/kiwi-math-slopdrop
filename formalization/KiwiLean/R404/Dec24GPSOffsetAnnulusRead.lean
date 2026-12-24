import KiwiLean.R404.Dec23InteriorWeakCalibration
/-! An actual macroscopic block-to-rim observable when the block
centre is NOT the centre of its outer wired aperture. This is the
asymmetric annulus crossing in the GPS coarse area approximation.
A first exit gives an exactly bounded witness, with no truncation
error and no estimate on crossing a faraway exterior. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

def ShortcutQuadTopology.offsetAnnulus {S : Type*} [TopologicalSpace S]
    (D : ShortcutQuadTopology S) (z o : PhysicalPlane) (r b : ℝ) : Set S :=
  D.hits (ball z r) (shortcutOpenExterior o b)

theorem ShortcutQuadTopology.offsetAnnulus_mono {S : Type*} [TopologicalSpace S]
    (D : ShortcutQuadTopology S) (z o : PhysicalPlane) {r r' b b':ℝ}
    (l : r≤r') (u : b'≤b) : D.offsetAnnulus z o r b⊆D.offsetAnnulus z o r' b' :=
  fun _ hit=>D.hits_mono (ball_subset_ball l) (fun _ h=>lt_of_le_of_lt u h) hit

theorem bounded_offset_annulus {R r b : ℝ} (hR : 1≤R) (z o : PhysicalPlane)
    (room : r+dist z o<b) {ω:Config}
    (h:shortcutConnection R (closedBall z r) (shortcutClosedExterior o b) ω) :
    boundedShortcutConnection R (‖o‖+b+1) (closedBall z r) (shortcutClosedExterior o b) ω := by
  obtain ⟨x,y,hx,hy,hw⟩:=h
  have sm : dist (scaledEquilateral R x) o<b:=(dist_triangle _ z _).trans_lt
    (by linarith only [mem_closedBall.mp hx,room])
  obtain ⟨t,ht,W⟩:=hw.first_exit_locatedDisk (zero_lt_one.trans_le hR) sm hy
  obtain ⟨v,hv,openW⟩:=exists_simple_latticeGraphWalk_of_walk W
  refine ⟨x,t,hx,ht,v,hv,fun u hu=>⟨(openW u hu).1,?_⟩⟩
  have L : dist (scaledEquilateral R u) o≤b+R⁻¹:=(openW u hu).2
  have E:=dist_triangle (scaledEquilateral R u) o (0:PhysicalPlane)
  rw [dist_zero_right,dist_zero_right] at E
  linarith only [E,L,inv_le_one_of_one_le₀ hR]

theorem calibrated_offset_annulus {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {D : ShortcutQuadTopology S} (encode : ℝ→Config→S)
    (realizes : ∀R>(0:ℝ),∀ω Q,Q∈D.crossed (encode R ω) ↔ Q.interiorCompactCrossed (openEquilateralTiles R ω))
    {R : ℕ→ℝ} (grow:Tendsto R atTop atTop) {p : ℝ→Icc (0:ℝ) 1}
    (chart : GPSArc.InteriorArcCharts PhysicalPlane) {q C β:ℝ}
    (qp:0<q) (q1:q≤1) (C0:0≤C) (bp:0<β) (raw:ShortcutUnitPublishedInputs p q C β)
    (ν:Measure S) [IsFiniteMeasure ν] (z o:PhysicalPlane) {r b:ℝ}
    (rp:0<r) (room:r+dist z o<b)
    (good : ShortcutDiagonalGood (fun t=>ν.real (D.offsetAnnulus z o t.1 t.2)) r b) :
    WeaklyCalibratedBit (fun n=>siteLaw (p (R n))) ν (fun n=>encode (R n))
      (fun n=>{ω|shortcutConnection (R n) (closedBall z r) (shortcutClosedExterior o b) ω})
      (D.offsetAnnulus z o r b) := by
  let A:=closedBall z r
  let B:=shortcutClosedExterior o b
  let F:=fun t:ℝ×ℝ=>ν.real (D.offsetAnnulus z o t.1 t.2)
  have fmono (s:ℝ) : Monotone (fun u:ℝ=>F (u,s-u)):=fun _ _ h=>
    measureReal_mono (D.offsetAnnulus_mono z o h (sub_le_sub_left h s))
  have d0 : 0≤dist z o:=dist_nonneg
  have bo : 0<b:=by linarith only [rp,room,d0]
  have ow (v w:ℝ) : IsOpen (D.offsetAnnulus z o v w):=
    D.openHits _ _ isOpen_ball (isOpen_shortcutOpenExterior _ _)
  have ident : D.hits (interior A) (interior B)=D.offsetAnnulus z o r b := by
    change D.hits (interior (closedBall z r)) (interior (shortcutClosedExterior o b))=_
    rw [interior_closedBall z rp.ne',interior_shortcutClosedExterior o bo];rfl
  rw [←ident]
  apply weaklyCalibratedBit_shortcutConnection_interior encode realizes grow chart qp q1 C0 bp raw ν
    (show IsClosed A from isClosed_closedBall) (isClosed_shortcutClosedExterior o b)
  rw [ident]
  intro ε ep
  obtain ⟨t,ht,ch⟩:=good.exists_smaller_positive_change fmono ep (show 0<(b-r-dist z o)/2 by linarith)
  let γ:=t/5
  let W:=‖o‖+b+1
  let Z:=D.offsetAnnulus z o (r+t) (b-t)
  have incl : D.offsetAnnulus z o r b⊆Z:=D.offsetAnnulus_mono z o (by linarith only [ht.1]) (by linarith only [ht.1])
  refine ⟨γ,W,Z,div_pos ht.1 (by norm_num),by dsimp only [W];positivity,?_,?_,incl,?_,?_⟩
  · intro u hu v hv
    have d1:=dist_triangle v u z
    have d2:=dist_triangle v z o
    rw [dist_comm v u] at d1
    change dist u z≤r at hu
    change b≤dist v o at hv
    dsimp only [γ]
    linarith only [ht.1,ht.2,hu,hv,d1,d2]
  · have e:5*γ=t:=by dsimp [γ];ring
    rw [e]
    intro y hit
    exact D.hits_mono (shortcutTargetEnlargement_closedBall_subset z r t)
      (shortcutTargetEnlargement_closedExterior_subset o b t) hit
  · rw [measureReal_sdiff incl (ow _ _).measurableSet]
    change ν.real (D.offsetAnnulus z o (r+t) (b-t))-ν.real (D.offsetAnnulus z o r b)≤ε
    change ν.real (D.offsetAnnulus z o (r+t) (b-t)) < ν.real (D.offsetAnnulus z o r b)+ε at ch
    linarith only [ch]
  · filter_upwards [grow.eventually_ge_atTop 1] with n hn
    have E:{ω|shortcutConnection (R n) A B ω}\{ω|boundedShortcutConnection (R n) W A B ω}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨yes,no⟩
      exact no (bounded_offset_annulus hn z o room yes)
    rw [E,measureReal_empty];linarith

#print axioms calibrated_offset_annulus
end KiwiLean.R404.Triangular
end
