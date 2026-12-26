import KiwiLean.R033.TwinDecision

/-! The terminal probability error goes to zero on the paired conditional probability space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem secondConditional_prob (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {n : ℕ} (h : 2 ≤ terminalCut n) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    IsProbabilityMeasure (secondConditional F W L η n) := by
  apply cond_isProbabilityMeasure
  have p := secondPhysical_pos W ind noise h lp η
  have m := secondPhysicalEvent_meas F (terminalCut n) L η
  have q := (first_two_of_three W).measure_preimage (m.prod m).nullMeasurableSet
  rw [Measure.prod_prod] at q
  exact q.symm ▸ mul_ne_zero p p

def twinConditional (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) (L η : ℝ) (n : ℕ) :=
  let Q := secondConditional F W L η n
  Q.prod Q

def twinProxy (F : FBM.{0} (1/2)) (n : ℕ) (K : ℝ) :=
  twinRead F n ⁻¹' compactTerminalTest K 2 0

theorem twin_replacement (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    (u : ℝ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) {K : ℝ} (kp : 0 ≤ K) :
    Tendsto (fun n => (twinConditional F W L η (d n)).real
      (twinTest F (d n) u K ∆ twinProxy F (d n) K)) atTop (𝓝 0) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  let G := secondBrown F
  let U := secondLaw F W
  let : IsProbabilityMeasure U := secondLaw_prob W
  have ii := secondLaw_indep W ind
  have nn := secondLaw_noise W noise
  obtain ⟨P,μ,p,weak,inv,_,push,conv⟩ := signed_terminal_convergence G U ii nn grow h2 lp η
  have null : NoSignedContact (μ.map (reverseSignedAt 0)) := p.signed_contact (reverseEndWall_cont ..)
    (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually _ _ _ grow) weak inv
  let Q := fun n => secondConditional F W L η (d n)
  let : ∀ n, IsProbabilityMeasure (Q n) := fun n => secondConditional_prob W ind noise (h2 n) lp η
  have tail := twin_budget F (W:=Q) big u K (second_terminal_budget F ν H W raw ind noise good
    hg bp I big even d4 lp η kp)
  have pres (n) := (push n).comp (twinLift_cond W L η (d n))
  refine compactTerminal_approximation null kp conv pres (terminalRatio_limit.comp big) tail
    (T:=fun n => twinTest F (d n) u K) ?_
  intro n
  let V := Measure.pi (fun _ : Fin 3 => W)
  have full : ∀ᵐ z ∂V, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    ae_all_iff.mpr (fun i => (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
  have ok : ∀ᵐ z ∂Q n, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    full.filter_mono cond_absolutelyContinuous.ae_le
  have l : MeasurePreserving Prod.fst ((Q n).prod (Q n)) (Q n) := measurePreserving_fst
  have r : MeasurePreserving Prod.snd ((Q n).prod (Q n)) (Q n) := measurePreserving_snd
  filter_upwards [l.quasiMeasurePreserving.ae ok,r.quasiMeasurePreserving.ae ok] with z lz rz
  exact twin_decision F (d n) u K (even n) z lz rz

#print axioms twin_replacement
end KiwiLean.R033
