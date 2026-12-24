import KiwiLean.P4b.GaussianFactor
import KiwiLean.P4b.OrthantSoft
import KiwiLean.P4b.SupportingEnergy

/-! Finite Gaussian orthant support, with an explicit covariance energy bound.
No invertibility, positive density or regularity of an orthant boundary is assumed. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → (ι → ℝ)} {A : ι → ι → ℝ}

private lemma pull_normal (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂normal ι) =
      ∫ x, f (fun i ↦ x (Fintype.equivFin ι i)) ∂source (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  let T := MeasurableEquiv.arrowCongr' e (.refl ℝ)
  have ht : MeasurePreserving T (source (Fintype.card ι)) (normal ι) :=
    measurePreserving_arrowCongr' (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)
      e (.refl ℝ) (fun _ ↦ MeasurePreserving.id _)
  exact (ht.integral_comp' f).symm

theorem normal_pl (ι : Type*) [Fintype ι] : PL (normal ι) := by
  intro u v hu hv hs f g h hf hg hh hfg
  rw [pull_normal f,pull_normal g,pull_normal h]
  have hc : Continuous (fun x : Fin (Fintype.card ι) → ℝ ↦ fun i ↦ x (Fintype.equivFin ι i)) :=
    continuous_pi fun _ ↦ continuous_apply _
  exact source_pl _ hu hv hs (hf.comp hc) (hg.comp hc) (hh.comp hc) (fun x y ↦ hfg _ _)

theorem normal_shift (w : ι → ℝ) : Shift (normal ι) w (∑ i, (w i)^2) := by
  intro f hf
  let e := Fintype.equivFin ι
  have hc : Continuous (fun x : Fin (Fintype.card ι) → ℝ ↦ fun i ↦ x (e i)) :=
    continuous_pi fun _ ↦ continuous_apply _
  have hx := source_shift (w ∘ e.symm) (hf.comp hc)
  rw [pull_normal f,pull_normal (fun x ↦ f (x+w)^2)]
  have he : (∑ k, (w ∘ e.symm) k ^ 2) = ∑ i, w i ^ 2 :=
    e.symm.sum_comp (fun j ↦ w j ^ 2)
  rw [he] at hx
  simpa only [Function.comp_apply,Pi.add_apply,Equiv.symm_apply_apply,e] using! hx

theorem orthant_law (hX : AEMeasurable X μ) :
    Orthant X μ = Orthant id (μ.map X) := by
  ext x
  exact (map_measureReal_apply_of_aemeasurable hX (measurableSet_Iic (a := x))).symm

theorem orthant_positive_some [IsProbabilityMeasure μ] (X : Ω → (ι → ℝ)) :
    ∃ x, 0 < Orthant X μ x := by
  by_contra! h
  have hu : (⋃ n : ℕ, {ω | X ω ≤ fun _ ↦ (n:ℝ)}) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω ↦ ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ‖X ω‖
    exact Set.mem_iUnion.mpr ⟨n,fun i ↦ (le_abs_self _).trans ((norm_le_pi_norm _ i).trans hn.le)⟩
  have hz (n : ℕ) : μ {ω | X ω ≤ fun _ ↦ (n:ℝ)} = 0 :=
    (measureReal_eq_zero_iff).mp (le_antisymm (h _) measureReal_nonneg)
  have hh := measure_iUnion_null hz
  rw [hu,measure_univ] at hh
  exact one_ne_zero hh

lemma gram_shift {M : ι → ι → ℝ} (hM : ∀ i j, (∑ k, M i k * M j k) = A i j) (x ν : ι → ℝ) :
    Orthant (applyRows M) (normal ι) x ^ 2 ≤
      exp (energy A ν) * Orthant (applyRows M) (normal ι) (x - action A ν) := by
  let w := fun k ↦ ∑ i, ν i * M i k
  have hw : applyRows M w = action A ν := by
    ext i
    simp only [rows_apply,w,action,← hM,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hq : (∑ k, w k ^ 2) = energy A ν := by
    rw [energy,← hw]
    simp only [rows_apply,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i k ↦ ν i * (M i k * w k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq,show w k = ∑ i, ν i * M i k from rfl,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hq,← hw]
  exact orthant_shift (applyRows M) _ (normal_shift w) x

theorem orthant_energy (hX : HasGaussianLaw X μ) (hc : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hA : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; μ] = A i j)
    (hdiag : ∀ i, A i i = 1) (hs : ∀ i j, 0 ≤ A i j) :
    0 < Orthant X μ 0 ∧ ∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧
      (∀ x, Orthant X μ x ≤ Orthant X μ 0 * exp (∑ i, ν i * x i)) ∧
      (∑ i, ∑ j, ν i * ν j * A i j) ≤ 4 * (-log (Orthant X μ 0)) := by
  obtain ⟨M,hM,he⟩ := gaussian_factor hX hc hA
  have hm : AEMeasurable (applyRows M) (normal ι) := by fun_prop
  rw [orthant_law hX.aemeasurable,he,← orthant_law hm]
  exact support_energy (fun _ _ h ↦ measureReal_mono (fun _ hh ↦ le_trans hh h)) hdiag hs
    (orthant_positive_some _) (orthant_pl _ _ (normal_pl ι)) (gram_shift hM)

#print axioms orthant_energy
end
end KiwiLean.P4b.Gauss
