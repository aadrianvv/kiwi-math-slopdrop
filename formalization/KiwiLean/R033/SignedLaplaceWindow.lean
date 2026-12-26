import KiwiLean.R033.SignedLaplaceSlab
import KiwiLean.R033.SignedLaplaceTransfer
import KiwiLean.R033.WindowHistoryConvergence

/-! Every fixed suffix admits continuation to negative and zero
frequencies. This remains true for bounded tilts of the conditional
law, so remote reweighting can be tested after continuation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseWindow_laplace (F : FBM.{0} (1/2)) {l : ℝ} (lp : l ≤ 0)
    {K : ℕ} (j : ℕ) (w : Fin K → F.Ω) {D : ℝ} (hd : reverseWindowHeight F l 0 K j w ≤ D) :
    reverseWindowHistory F l 0 K w j ∈ laplaceObserved D := by
  choose f rep obs using fun i : Fin K => reverse_slab_laplace F lp i.val j (w i)
  obtain ⟨a,b,ha,hb,eq⟩ := LaplaceRep.sum_div rep one_pos
  simp only [div_one] at ha hb eq
  refine ⟨laplaceRead a b,⟨a,b,ha.trans hd,hb.trans hd,rfl⟩,?_⟩
  ext t
  change sqrt 2 * exp (-t/2) * laplaceRead a b (exp (-t)) = _
  rw [←eq,Finset.mul_sum,reverseWindowHistory,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (obs i t).symm

def reverseSignedAt (j : ℕ) : ReverseHistory → C(ℝ,ℝ) := laplaceDecode ∘ reverseAt j

theorem reverseSignedAt_meas (j : ℕ) : Measurable (reverseSignedAt j) :=
  laplaceDecode_meas.comp (reverseAt_continuous j).measurable

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.signed_price (p : WindowTilt F P 0 l K g M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop,
      (P n : Measure ReverseHistory).real (reverseAt j ⁻¹' (laplaceObserved D)ᶜ) ≤ C/D := by
  obtain ⟨B,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F B := fun wide cover _ cg gp j _ => price wide cover cg gp j
  obtain ⟨Q,q,_⟩ := p.dom
  refine ⟨M*B,mul_nonneg p.pos.le cn,?_⟩
  intro j D dp
  have mb := (laplaceObserved_closed D).measurableSet
  have cost := p.outside bound j dp mb (fun i w hd =>
    reverseWindow_laplace F (reverseWindow_lt (q.wide i)).le j w hd)
  filter_upwards [cost] with n hn
  rw [measureReal_def,ProbabilityMeasure.map_apply' _
    (reverseAt_continuous j).measurable.aemeasurable mb.compl] at hn
  exact hn

theorem WindowTilt.signed_weak (p : WindowTilt F P 0 l K g M)
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ)) (j : ℕ) :
    Tendsto (fun n => (P n).map (reverseSignedAt j)) atTop (𝓝 (μ.map (reverseSignedAt j))) := by
  obtain ⟨C,cn,cost⟩ := p.signed_price
  exact weak_laplace_decode weak (reverseAt_continuous j) cn (cost j)

theorem WindowHistories.signed_weak (p : WindowHistories F P 0 l K g)
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ)) (j : ℕ) :
    Tendsto (fun n => (P n).map (reverseSignedAt j)) atTop (𝓝 (μ.map (reverseSignedAt j))) :=
  (p.tilt (le_refl 1)).signed_weak weak j

#print axioms WindowTilt.signed_weak
end KiwiLean.R033
