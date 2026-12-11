import KiwiLean.Wave5_6Continuation.FiniteRank

namespace KiwiLean.Wave5_6.Continuation
open Matrix
open scoped BigOperators

theorem det_analytic {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z) :
    AnalyticAt ℂ (fun w => (M w).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun j _ => h (σ j) j))

theorem adjugate_analytic {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z) (i j : Fin n) :
    AnalyticAt ℂ (fun w => (M w).adjugate i j) z := by
  simp only [Matrix.adjugate_apply]
  apply det_analytic
  intro r c
  simp only [Matrix.updateRow_apply]
  split
  · exact analyticAt_const
  · exact h r c

theorem adjugate_vec_analytic {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {v : ℂ → Fin n → ℂ} {z : ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z) (hv : ∀ j, AnalyticAt ℂ (fun w => v w j) z)
    (i : Fin n) : AnalyticAt ℂ (fun w => (((M w).adjugate *ᵥ v w) i)) z := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ (fun j _ => (adjugate_analytic hM i j).mul (hv j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem matrix_entries_analytic {n : ℕ} (J : ℂ → (Fin n → ℂ) →L[ℂ] E)
    (P : E →L[ℂ] (Fin n → ℂ)) {z : ℂ}
    (hJ : ∀ i, AnalyticAt ℂ (fun w => J w (Pi.single i 1)) z) :
    ∀ i j, AnalyticAt ℂ (fun w => smallMatrix (J w) P i j) z := by
  intro i j
  simp only [smallMatrix,LinearMap.toMatrix'_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Pi.sub_apply]
  apply AnalyticAt.fun_sub analyticAt_const
  exact analyticAt_pi_iff.mp ((P.analyticAt _).fun_comp (hJ j)) i

theorem finite_rank_numerator_analytic {n : ℕ} (J : ℂ → (Fin n → ℂ) →L[ℂ] E)
    (P : E →L[ℂ] (Fin n → ℂ)) (b : ℂ → E) {z : ℂ}
    (hJ : ∀ i, AnalyticAt ℂ (fun w => J w (Pi.single i 1)) z) (hb : AnalyticAt ℂ b z) :
    AnalyticAt ℂ (fun w =>
      (smallMatrix (J w) P).det • b w + J w ((smallMatrix (J w) P).adjugate *ᵥ P (b w))) z := by
  let M w := smallMatrix (J w) P
  have hM := matrix_entries_analytic J P hJ
  apply AnalyticAt.fun_add ((det_analytic hM).fun_smul hb)
  have he (f : Fin n → ℂ) : f = ∑ i, f i • Pi.single i 1 := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  let a w := (M w).adjugate *ᵥ P (b w)
  change AnalyticAt ℂ (fun w => J w (a w)) z
  have hE (w : ℂ) : J w (a w) = ∑ i, (a w i) • J w (Pi.single i 1) := by
    calc J w (a w) = J w (∑ i, a w i • Pi.single i 1) := congrArg (J w) (he (a w))
         _ = _ := by simp
  simp only [hE]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (adjugate_vec_analytic hM (analyticAt_pi_iff.mp ((P.analyticAt _).fun_comp hb)) i).fun_smul (hJ i)

#print axioms finite_rank_numerator_analytic
end KiwiLean.Wave5_6.Continuation
