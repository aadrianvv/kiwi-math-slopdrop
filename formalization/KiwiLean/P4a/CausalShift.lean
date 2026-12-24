import KiwiLean.P4a.ModePredict
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Strict stationarity on the entire product sigma algebra, including
the hidden variables. This makes one and the same output map work at
every deterministic time. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {ι Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Isonormal.eval_ident {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u v : ι → E) (he : ∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) :
    IdentDistrib (fun ω i ↦ J (u i) ω) (fun ω i ↦ J (v i) ω) P P := by
  classical
  let _ := (hJ 0).hasGaussianLaw.isProbabilityMeasure
  refine (identDistrib_iff_forall_finset_identDistrib
    (X := fun i ω ↦ J (u i) ω) (Y := fun i ω ↦ J (v i) ω)
    (P := P) (Measurable.of_eval (fun i ↦ eval_meas J (u i))).aemeasurable
    (Measurable.of_eval (fun i ↦ eval_meas J (v i))).aemeasurable).mpr ?_
  intro I
  have ha := Matrix.posSemidef_gram ℝ (fun i : I ↦ v i)
  have h₁ := eval_law hJ (fun i : I ↦ u i) ha (fun i j ↦ he i j)
  have h₂ := eval_law hJ (fun i : I ↦ v i) ha (fun _ _ ↦ rfl)
  exact ⟨h₁.aemeasurable,h₂.aemeasurable,h₁.map_eq.trans h₂.map_eq.symm⟩

theorem Causal.load_shift (f g : Causal) (s t u : ℝ) :
    ⟪f.load (s+t),g.load (s+u)⟫ = ⟪f.load t,g.load u⟫ := by
  have h (f g : Causal) (x y : ℝ) (n : ℕ) :
      ⟪f.load x n,g.load y n⟫ =
        ∫ r, past (g.pulse n) y r * past (f.pulse n) x r := by
    change ⟪f.coord x n,g.coord y n⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coord_ae x n,g.coord_ae y n] with r hx hy
    rw [hx,hy,Real.inner_apply,mul_comm]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [h,h,← integral_add_left_eq_self (fun r ↦
    past (g.pulse n) (s+u) r * past (f.pulse n) (s+t) r) s]
  simp only [past,add_sub_add_left_eq_sub]

variable {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}

theorem causal_shift (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → Causal) (q : ι → ℝ) (s : ℝ) :
    IdentDistrib (fun ω i ↦ J ((u i).load (q i)) ω)
      (fun ω i ↦ J ((u i).load (s+q i)) ω) P P :=
  Isonormal.eval_ident hJ _ _ fun i j ↦ ((u i).load_shift (u j) s _ _).symm

theorem cut_current (f : Causal) (s : ℝ) : cut s (f.load s) = f.load s := by
  apply lp.ext
  funext n
  apply Lp.ext
  filter_upwards [cut_ae s (f.load s) n,f.coord_ae s n] with r hx hf
  rw [hx]
  by_cases hr : r < s
  · exact indicator_of_mem (show r ∈ Iio s from hr) _
  rw [indicator_of_notMem (show r ∉ Iio s from hr)]
  change 0 = f.coord s n r
  rw [hf,past,indicator_of_notMem (show s-r ∉ Ioi 0 from
    not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hr)))]

theorem Predicts.read {u : ι → Causal} {output : Causal}
    (h : Predicts J u output)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) :
    ∃ g : (ι → ℝ) → ℝ, Measurable g ∧ ∀ s : ℝ, ⇑(J (output.load s)) =ᵐ[P] g ∘ state J u s := by
  have hh := h 0 0 le_rfl none
  rw [add_zero,cut_current] at hh
  obtain ⟨g,hg,he⟩ := hh
  refine ⟨g,hg,fun s ↦ ?_⟩
  let v (i : Option ι) := i.elim output u
  have hi := causal_shift hJ v (fun _ ↦ 0) s
  simp only [add_zero] at hi
  refine hi.ae_snd (p := fun z ↦ z none = g (fun i ↦ z (some i))) ?_ he
  exact measurableSet_eq_fun (measurable_pi_apply none)
    (hg.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (some i)))

#print axioms causal_shift
#print axioms Predicts.read
end
end KiwiLean.P4a
