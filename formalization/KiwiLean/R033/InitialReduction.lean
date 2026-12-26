import KiwiLean.R033.InitialStep

/-! Finite approximation need only hold after refreshing a fixed number of initial blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def InitialApprox (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) (d : ℕ → ℕ)
    (L η : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ τ : ℝ, 0 < τ → ∃ (K : ℕ) (D : Set (DyadicWorld F)),
    InitialMark F K D ∧ ∀ᶠ n in atTop,
      let V := initialCond F W d L η n
      let R := Function.uncurry (initialReplace (F:=F) k)
      (V.prod W).real (R ⁻¹' (symmetricPhysicalEvent F (terminalCut (d n)) L η ∆ D)) ≤ τ

theorem initial_symmetric_meas (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :
    MeasurableSet (symmetricPhysicalEvent F h L η) :=
  physical_signed_meas F h _ (nonempty_Icc.mpr
    (Real.log_le_log (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    (by fun_prop) (by fun_prop)

theorem initial_limits_of_overlap (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L η : ℝ} (lp : 0 ≤ L)
    (overlap : InitialOverlap F W d L η) (apx : InitialApprox F W d L η) :
    InitialMarkLimits F W d L η := by
  apply initial_convergence_of_reduction W ind noise big lp η
  intro δ dp
  obtain ⟨c,hc,common⟩ := overlap (δ/2) (by positivity)
  have cp := hc.1
  refine ⟨c,⟨cp,hc.2.le⟩,?_⟩
  intro f
  let k := f.length + 1
  have kp : 0 < k := Nat.succ_pos _
  obtain ⟨E,b,_,bp,price,large⟩ := common k kp
  obtain ⟨p,hp,all⟩ := overlap (c*δ/4) (by positivity)
  obtain ⟨S,u,_,up,low,wide⟩ := all k kp
  let κ := p*u
  have kpos : 0 < κ := mul_pos hp.1 up
  obtain ⟨K,D,md,close⟩ := apx k kp (κ*(c*δ/4)) (by positivity)
  let g := md.average W f k
  let a := c * initialAverage W f E
  refine ⟨g.clip a c hc.2,a,?_⟩
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  filter_upwards [large,wide,close,grow.eventually_ge_atTop 2] with n hn hw hd hn2
  obtain ⟨U,mu,pu,gu⟩ := hn
  obtain ⟨T,mt,pt,gt⟩ := hw
  let V := initialCond F W d L η n
  let A := symmetricPhysicalEvent F (terminalCut (d n)) L η
  have ma : MeasurableSet A := initial_symmetric_meas ..
  have pos : W A ≠ 0 := symmetricPhysicalEvent_pos F W ind noise hn2 lp η
  let : IsProbabilityMeasure V := cond_isProbabilityMeasure pos
  refine (initialAverage_step W ind f (Nat.le_succ _) ma pos mu hc bp price gu g).trans ?_
  have floor (z) (hz : z ∈ T) : κ ≤ W.real (initialSection k A z) :=
    low.trans (measureReal_mono (gt z hz).1)
  have pay := initialAverage_error W V f k ma md.1 mt kpos floor
  refine (add_le_add (pay.trans (add_le_add pt
    (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr kpos.le))))
    (mul_le_mul_of_nonneg_left pu cp.le)).trans ?_
  rw [inv_mul_cancel_left₀ kpos.ne']
  exact le_of_eq (by ring)

#print axioms initial_limits_of_overlap
end KiwiLean.R033
