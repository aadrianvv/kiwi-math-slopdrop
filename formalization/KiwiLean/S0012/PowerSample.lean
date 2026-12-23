import KiwiLean.S0012.PowerCross

/-! A sum of k independent mean-one nonnegative variables obeys the
one-step estimate with diagonal coefficient k and no k² term. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem iid_power_budget (A : Finset ι) {g : Ω→ℝ} (hn : ∀z,0≤g z) (hm : Measurable g)
    (hg : Integrable g μ) (hmean : ∫ z,g z ∂μ = 1) {η : ℝ} (hη : 0<η) (hη' : η≤1)
    (hP : Integrable (fun z => (g z)^(1+η)) μ) :
    let P:= Measure.infinitePi (fun _ : ι => μ)
    let H:=fun x : ι→Ω => (∑ i∈A,g (x i))^(1+η)
    Integrable H P ∧ ∫ x,H x ∂P ≤ A.card * (∫ z,(g z)^(1+η) ∂μ) + 2*(A.card:ℝ)^(1+η) := by
  let P := Measure.infinitePi (fun _ : ι => μ)
  let G (i : ι) (x : ι→Ω) := (g (x i))^(1+η)
  let F (i : ι) (x : ι→Ω) := g (x i)*(1+(∑ j∈A.erase i,g (x j))/(A.card:ℝ))
  let H (x : ι→Ω) := (∑ i∈A,g (x i))^(1+η)
  let B (x : ι→Ω) := (∑ i∈A,G i x) + (A.card:ℝ)^η * ∑ i∈A,F i x
  change Integrable H P ∧ ∫ x,H x ∂P ≤ _
  by_cases hA : A.Nonempty
  · have hK : 0<(A.card:ℝ) := by exact_mod_cast hA.card_pos
    have hb (x : ι→Ω) : H x≤B x := leave_one_out_power A _ (fun i _ => hn _) hK hη.le hη'
    have hL (i : ι) : HasLaw (fun x : ι→Ω => x i) μ P :=
      ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval_infinitePi _ i).map_eq⟩
    have hG (i : ι) : Integrable (G i) P := (hL i).integrable_comp hP
    have hF (i : ι) (hi : i∈A) := affine_sibling_budget μ A hm hg hmean hi
    have hBI : Integrable B P := (integrable_finsetSum _ (fun i _ => hG i)).add ((integrable_finsetSum _ (fun i hi => (hF i hi).1)).const_mul _)
    have hH : Measurable H := (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).pow_const _
    have hnn (x : ι→Ω) : 0≤H x := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hn _) _
    have hI : Integrable H P := hBI.mono' hH.aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hnn x)] using hb x))
    refine ⟨hI,(integral_mono hI hBI hb).trans ?_⟩
    unfold B
    rw [integral_add (integrable_finsetSum _ (fun i _ => hG i)) ((integrable_finsetSum _ (fun i hi => (hF i hi).1)).const_mul _),
      integral_const_mul,integral_finsetSum _ (fun i _ => hG i),integral_finsetSum _ (fun i hi => (hF i hi).1)]
    have he (i : ι) : ∫ x,G i x ∂P = ∫ z,(g z)^(1+η) ∂μ := (hL i).integral_comp hP.aestronglyMeasurable
    simp only [he,Finset.sum_const,nsmul_eq_mul,add_le_add_iff_left]
    have hbnd : (∑ i∈A, ∫ x,F i x ∂P) ≤ (A.card:ℝ)*2 :=
      (Finset.sum_le_sum (fun i hi => (hF i hi).2)).trans_eq (by simp)
    rw [Real.rpow_add hK,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hK.le η)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [he,H,Real.zero_rpow (by linarith : 1+η≠0)]

#print axioms iid_power_budget
end
end KiwiLean.S0012
