import KiwiLean.R033.InteriorShellCut
import KiwiLean.R033.ContinuumMargin
import KiwiLean.R033.PhysicalShellLaw

/-! A summably vanishing toll for imposing the tapered algebraic wall
on all four signed Gaussian sums under the soft wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem interior_shell_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {p D ε : ℝ} (pp : 1 < p) (dn : 0 ≤ D) (ep : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {h : ℕ}, 2 ≤ h → ∀ (S : Set ℝ), S.Nonempty →
      (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) →
      ∀ (f : ℝ → ℝ), Continuous f → (∀ t ∈ S, 0 ≤ f t) → ∀ s c : ℝ,
      let Q := ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (physicalWall F h S f)
      Q.real (physicalWall F h S (f-interiorCut s c p D J))ᶜ ≤ ε := by
  obtain ⟨L,_,tight⟩ := physical_near_tighten
  have pn : 0 ≤ p := zero_le_one.trans pp.le
  let e := cutShellPrice p D
  let b := fun J => exp (-L*∑'i:ℕ,e J i)
  have tail : Tendsto (fun J => b J ^ 4) atTop (𝓝 1) := by
    have H := (Real.continuous_exp.tendsto _).comp
      ((cutShellPrice_vanishes pp D).const_mul (-L))
    simpa only [Function.comp_def,mul_zero,exp_zero,one_pow] using H.pow 4
  filter_upwards [tail.eventually_const_le (show 1-ε < 1 by linarith),
    (cutShellPrice_vanishes pp D).eventually_le_const zero_lt_one] with J cheap small
  intro h wh S ne band f cf fp s c P
  let g := f-interiorCut s c p D J
  let V := Measure.pi fun _ : Fin 3 => W
  let A := physicalWall F h S f
  let B := physicalWall F h S g
  have cg : Continuous g := cf.sub (interiorCut_cont ..)
  have sub : B ⊆ A := by
    intro z hz i t ht
    exact (hz i t ht).trans (sub_le_self _ (interiorCut_bounds pn dn s c J t).1)
  obtain ⟨Q,wall⟩ := physical_common_wall_law F W ind noise h
  obtain ⟨ma,a⟩ := wall S ne f cf
  obtain ⟨mb,bm⟩ := wall S ne g cg
  have ratio : (1-ε)*V.real A ≤ V.real B := by
    unfold A B V
    rw [a,bm]
    refine (mul_le_mul_of_nonneg_right cheap (pow_nonneg measureReal_nonneg 4)).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le measureReal_nonneg)
    let _ := ne.to_subtype
    obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq S
    let t := fun i : ℕ => (z i : ℝ)
    have es : Summable (e J) := cutShellPrice_summable pp D J
    have en (i : ℕ) : 0 ≤ e J i := by
      unfold e cutShellPrice
      split
      · exact shellPrice_nonneg dn p _
      · exact le_rfl
    have ei (i : ℕ) : e J i ∈ Icc 0 1 :=
      ⟨en i,(es.le_tsum i (fun j _ => en j)).trans small⟩
    have T := tight (by norm_num : (0:ℝ)<2)
      (by exact_mod_cast (show 2*2 ≤ h+2 by omega) : 2*2 ≤ (h:ℝ)+2)
      Q t (f ∘ t) s c (e J) ei es (fun i => band _ (z i).2) (fun i => fp _ (z i).2)
    rw [below_in_dense_tests Q S z hz f cf,below_in_dense_tests Q S z hz g cg]
    apply T.trans (measureReal_mono ?_ (measure_ne_top Q.μ _))
    exact fun w hw i => (hw i).trans (sub_le_sub_left (interiorCut_bounds pn dn s c J (t i)).2 _)
  have price : V.real (A \ B) / V.real A ≤ ε := by
    by_cases zero : V.real A = 0
    · simpa only [zero,div_zero] using ep.le
    apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm zero))).mpr
    rw [measureReal_sdiff sub mb]
    linarith only [ratio]
  change (ProbabilityTheory.cond V A).real Bᶜ ≤ ε
  rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm]
  simpa only [measureReal_def,div_eq_mul_inv,Set.sdiff_eq] using! price

#print axioms interior_shell_price
end KiwiLean.R033
