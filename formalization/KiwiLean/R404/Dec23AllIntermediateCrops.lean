import KiwiLean.R404.Dec23HeavyRimCutoff
/-! An all-bias and giant-safe crop, simultaneously for *all* larger finite
windows and low-cardinality probes. The common crop may be fixed while
the observed root moves. The price keeps the true microscopic arm factor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory Pivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def cropCode (m a:ℕ):ℝ:=if a<m then (a:ℝ)+1 else 0

private theorem code_interpolate {m a b c:ℕ}(ab:a≤b)(bc:b≤c)(eq:cropCode m c=cropCode m a)
    (f:ℕ→ℝ)(cut:∀n,m≤n→f n=0):f c=f b:=by
  by_cases small:a<m
  · have mc:c<m:=by
      by_contra too
      have h:(0:ℝ)=(a:ℝ)+1:=by simpa only [cropCode,ite_eq_right too,ite_eq_left small] using eq
      linarith only [h,(Nat.cast_nonneg a:0≤(a:ℝ))]
    have ca:c=a:=by
      simpa only [cropCode,ite_eq_left mc,ite_eq_left small,add_left_inj,Nat.cast_inj] using eq
    exact congrArg f (by omega)
  · rw [cut c (by omega),cut b (by omega)]

/-- The same event prices even a configuration-dependent intermediate crop
and test. The full infinite component is scored zero. -/
theorem crop_code_controls_every_window (m N:ℕ)(w:Config)
    (good:fullStatistic (cropCode m) w=boxStatistic (cropCode m) N w)
    (W:Set Site)(fin:W.Finite)(large:boxAround 0 N⊆W)
    (f:ℕ→ℝ)(cut:∀n,m≤n→f n=0):
    fullStatistic f w=f (originCluster w∩W).ncard:=by
  let C:=originCluster w
  have sm:(C∩boxAround 0 N).ncard≤(C∩W).ncard:=
    ncard_le_ncard (fun _ h=>⟨h.1,large h.2⟩) (fin.subset inter_subset_right)
  by_cases cf:C.Finite
  · have hi:(C∩W).ncard≤C.ncard:=ncard_le_ncard inter_subset_left cf
    change (if C.Finite then cropCode m C.ncard else 0)=cropCode m (C∩boxAround 0 N).ncard at good
    rw [ite_eq_left cf] at good
    change (if C.Finite then f C.ncard else 0)=_
    rw [ite_eq_left cf]
    exact code_interpolate sm hi good f cut
  · change (if C.Finite then cropCode m C.ncard else 0)=cropCode m (C∩boxAround 0 N).ncard at good
    rw [ite_eq_right cf] at good
    have low:m≤(C∩boxAround 0 N).ncard:=by
      by_contra! h
      rw [cropCode,ite_eq_left h] at good
      linarith only [good,(Nat.cast_nonneg (C∩boxAround 0 N).ncard:0≤((C∩boxAround 0 N).ncard:ℝ))]
    change (if C.Finite then f C.ncard else 0)=_
    rw [ite_eq_right cf,cut _ (low.trans sm)]

theorem simultaneous_crop_probability {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀p:Icc (0:ℝ) 1,∀ t n N s:ℕ,20≤t→s≤32*t→640*stride t n≤N→
      (siteLaw p).real {w|∃ (W:Set Site) (f:ℕ→ℝ), W.Finite ∧ boxAround 0 N⊆W ∧
        (∀a,reservoirCoreThreshold k (8*t)≤a→f a=0) ∧ fullStatistic f w≠f (originCluster w∩W).ncard}
        ≤(siteLaw p).real (fullPlaneArm 0 s)*(1-q)^n:=by
  obtain ⟨q,qp,q1,safe⟩:=finite_crop_probability K0 kp arms
  refine ⟨q,qp,q1,?_⟩
  intro p t n N s ht hs fits
  let m:=reservoirCoreThreshold k (8*t)
  have cut:∀a:ℕ,m≤a→cropCode m a=0:=fun _ h=>ite_eq_right (not_lt.mpr h)
  refine (measureReal_mono (s₂:={w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) N w}) ?_ (measure_ne_top _ _)).trans (safe p t n N s ht hs fits _ cut)
  rintro w ⟨W,f,fin,large,stop,wrong⟩ good
  exact wrong (crop_code_controls_every_window m N w good W fin large f stop)

#print axioms crop_code_controls_every_window
#print axioms simultaneous_crop_probability
end KiwiLean.R404.Triangular.HeavyRim
end
