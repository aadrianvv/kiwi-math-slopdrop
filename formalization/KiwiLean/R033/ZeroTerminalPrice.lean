import KiwiLean.R033.ZeroTerminalBoundary
import KiwiLean.R033.InitialMarkLimits

/-! Any fixed measurable test on the first few blocks and the exact
terminal zero test have a joint limiting price under the soft wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def zeroTerminalPair (F : FBM.{0} (1/2)) (h : ℕ) (J : ℝ) :=
  signedTerminalPair F h ⁻¹' (zeroTerminalBand J ×ˢ zeroTerminalBand J)

def zeroProxy (F : FBM.{0} (1/2)) (h : ℕ) (J : ℝ) (S : Set (DyadicWorld F)) :=
  let E := S ∩ zeroTerminalPair F h J
  firstWorlds F ⁻¹' (E ×ˢ E)

theorem zero_proxy_limit (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (d4 : ∀ n, 4 ≤ d n)
    {L η J : ℝ} (lp : 0 ≤ L) (jp : 0 ≤ J) (initial : InitialMarkLimits F W d L η)
    {k : ℕ} {S : Set (DyadicWorld F)} (ms : InitialMark F k S) :
    ∃ b : ℝ, Tendsto (fun n => (terminalConditional F W L η (d n)).real
      (zeroProxy F (terminalCut (d n)) J S)) atTop (𝓝 b) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  obtain ⟨P,μ,p,weak,inv,_,_,_⟩ := signed_terminal_convergence F W ind noise grow h2 lp η
  let Q : Measure C(ℝ,ℝ) := μ.map (reverseSignedAt 0)
  let A := zeroTerminalBand J
  have ma : MeasurableSet A := terminalTest_meas ..
  have null : Q (frontier A) = 0 :=
    (p.tilt (le_refl 1)).signed_null (reverseEndWall_cont ..)
      (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually _ _ _ grow)
      weak inv isClosed_frontier.measurableSet (fresh_zero_terminal F jp)
  have lim := p.initial_pair_mixing (h:=h) grow W ind noise (reverseEndWall_cont ..)
    (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually _ _ _ grow) weak ma null
    (S:=fun _ => S) (Eventually.of_forall fun _ => ms) ma null
  let f := fun n => terminalWall 0 L η (h n)
  let U := fun n => ProbabilityTheory.cond W (terminalEvent F (h n) 0 (f n))
  let E := fun n => S ∩ zeroTerminalPair F (h n) J
  obtain ⟨b,hb⟩ := initial k S ms
  have term : Tendsto (fun n => (U n).real S) atTop (𝓝 b) := by
    apply hb.congr
    intro n
    unfold U f
    rw [terminalWall_event]
    simp only [Measure.real,cond_apply' ms.1,ENNReal.toReal_mul,ENNReal.toReal_inv,
      div_eq_mul_inv,h,Function.comp_apply]
    ring
  have both : Tendsto (fun n => (U n).real (E n)) atTop (𝓝 (Q.real A * Q.real A * b)) := by
    have H := lim.add (term.const_mul (Q.real A * Q.real A))
    rw [zero_add] at H
    exact H.congr fun _ => sub_add_cancel _ _
  refine ⟨_,(both.mul both).congr ?_⟩
  intro n
  obtain ⟨R,r,push⟩ := conditional_worlds F W ind noise (h2 n) lp η
  have me : MeasurableSet (E n) := by
    have mz : Measurable (signedTerminalPair F (h n)) := by
      let G := clipBrownWindow F (exp_pos _) (exp_le_exp.mpr
        (reverseWindow_lt (p.wide n)).le)
      have mp := (physical_terminal_law F W ind noise (h n) 0 G).measurable
      exact (laplaceDecode_meas.prodMap laplaceDecode_meas).comp mp
    exact ms.1.inter (mz (ma.prod ma))
  change _ = (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
    (symmetricFourEvent F (h n) L η)).real (firstWorlds F ⁻¹' (E n ×ˢ E n))
  unfold Measure.real
  rw [push.measure_preimage (me.prod me).nullMeasurableSet,Measure.prod_prod,
    r,ENNReal.toReal_mul]

#print axioms zero_proxy_limit
end KiwiLean.R033
