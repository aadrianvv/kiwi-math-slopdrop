import KiwiLean.R033.WindowHistoryConvergence
import KiwiLean.R033.PrefixNull

/-! Every fixed refresh in a limiting window has an almost surely
nonempty section of positive proposal mass. Consequently a conditional
null event for the fresh prefix remains null in equilibrium. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.accept_positive (p : WindowTilt F P s l K g M)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory).map (reverseSplit m),
      reverseProposals F s m {u | (u,z.2) ∈ reverseAccept m (Iic s) f} ≠ 0 := by
  let Q := (μ : Measure ReverseHistory).map (reverseSplit m)
  let γ := reverseProposals F s m
  let A := reverseAccept m (Iic s) f
  let bad := {z : ReverseHead m × ReverseHistory | ¬ γ {u | (u,z.2) ∈ A} ≠ 0}
  change ∀ᵐ z ∂Q, γ {u | (u,z.2) ∈ A} ≠ 0
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm ?_ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨C,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F C := fun wide cover _ cg gp j _ => price wide cover cg gp j
  obtain ⟨J,D,jp,dp,lim⟩ := WindowTilt.good p.pos cn bound ep
  let G := localGoodPaths (reverseClock s m) s J D f
  have mg : MeasurableSet G := localGoodPaths_meas ..
  let L := (reverseProposals_standard F s).law hm
  obtain ⟨r,rp,box⟩ := reverse_continuum_box F jp dp
  obtain ⟨E,W,_,_,wp,low,sub⟩ := box (exp_pos _) (reverseClock_wide le_rfl hm)
    L f cf (by simp only [log_exp]; exact fun t ht => fp t ht.2)
  have incl : bad ⊆ (fun z : ReverseHead m × ReverseHistory => z.2 0) ⁻¹' Gᶜ := by
    intro z hz h
    apply hz
    have H := (sub (fun t => z.2 0 t) (by simp only [log_exp]; exact h)).1
    have lower : E ⊆ {u | (u,z.2) ∈ A} := by
      intro u hu t ht
      exact H hu t (by rw [log_exp]; exact ht)
    have pos : 0 < γ.real {u | (u,z.2) ∈ A} :=
      (mul_pos rp wp).trans_le (low.trans (measureReal_mono lower))
    exact fun eq => pos.ne' ((measureReal_eq_zero_iff).mpr eq)
  rw [zero_add]
  apply (measureReal_mono incl).trans
  unfold Q
  rw [measureReal_def,Measure.map_apply (reverseSplit_continuous m).measurable
    (mg.compl.preimage (by fun_prop))]
  have cost := lim p agree weak m
  rw [measureReal_def,ProbabilityMeasure.map_apply' _
    (reverseAt_continuous m).measurable.aemeasurable mg.compl] at cost
  simpa only [Set.preimage_preimage,Function.comp_def,reverseSplit,suffixAt,Nat.add_zero,reverseAt]
    using! cost

#print axioms WindowTilt.accept_positive
end KiwiLean.R033
