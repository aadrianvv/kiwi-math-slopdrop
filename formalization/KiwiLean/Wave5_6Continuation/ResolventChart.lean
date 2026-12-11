import KiwiLean.Wave5_6Continuation.AnalyticMatrix
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Meromorphic.NormalForm

namespace KiwiLean.Wave5_6.Continuation
open Matrix Filter
open scoped Topology Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

noncomputable def zResolvent (T : End E) (z : ℂ) : End E :=
  Ring.inverse (1 - z • T)

theorem zResolvent_analytic {T : End E} {z : ℂ} (h : ‖z • T‖ < 1) :
    AnalyticAt ℂ (zResolvent T) z := by
  have H := isUnit_one_sub_of_norm_lt_one h
  obtain ⟨u,hu⟩ := H
  have ho : AnalyticAt ℂ (fun w : ℂ => 1 - w • T) z := by fun_prop
  unfold zResolvent
  exact (analyticAt_inverse (𝕜 := ℂ) u).fun_comp_of_eq ho hu.symm

theorem zResolvent_right {T : End E} {z : ℂ} (h : ‖z • T‖ < 1) (x : E) :
    (1 - z • T) (zResolvent T z x) = x := by
  have H := Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h)
  exact congrArg (fun A : End E => A x) H

noncomputable def powerGeom (T : End E) (m : ℕ) (z : ℂ) : End E :=
  ∑ j ∈ Finset.range m, (z • T)^j

omit [CompleteSpace E] in
theorem powerGeom_mul (T : End E) (m : ℕ) (z : ℂ) :
    powerGeom T m z * (1 - z • T) = 1 - z^m • T^m := by
  rw [powerGeom,geom_sum_mul_neg,smul_pow]

omit [CompleteSpace E] in
theorem powerGeom_mul_rev (T : End E) (m : ℕ) (z : ℂ) :
    (1 - z • T) * powerGeom T m z = 1 - z^m • T^m := by
  rw [powerGeom,mul_neg_geom_sum,smul_pow]

noncomputable def rankResidual {n : ℕ} (T : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) : End E :=
  T^m - U.comp P

noncomputable def chartJ {n : ℕ} (R : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (z : ℂ) : (Fin n → ℂ) →L[ℂ] E :=
  z^m • (zResolvent R (z^m)).comp U

noncomputable def chartB (R : End E) (m : ℕ) (x : E) (z : ℂ) : E :=
  zResolvent R (z^m) x

noncomputable def chartDet {n : ℕ} (R : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (z : ℂ) : ℂ :=
  (smallMatrix (chartJ R m U z) P).det

noncomputable def chartNumerator {n : ℕ} (R : End E) (m : ℕ)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E) (z : ℂ) : E :=
  let M := smallMatrix (chartJ R m U z) P
  let b := chartB R m x z
  M.det • b + chartJ R m U z (M.adjugate *ᵥ P b)

theorem chartB_analytic {R : End E} {m : ℕ} {z : ℂ} (h : ‖(z^m) • R‖ < 1) (x : E) :
    AnalyticAt ℂ (chartB R m x) z := by
  have H : AnalyticAt ℂ (fun w : ℂ => w^m) z := by fun_prop
  have H' : AnalyticAt ℂ (fun w : ℂ => zResolvent R (w^m)) z :=
    (zResolvent_analytic (z:=z^m) h).fun_comp (f:=fun w : ℂ => w^m) H
  exact ((ContinuousLinearMap.apply ℂ E x).analyticAt _).fun_comp H'

theorem chartJ_basis_analytic {n : ℕ} {R : End E} {m : ℕ} {z : ℂ} (h : ‖(z^m) • R‖ < 1)
    (U : (Fin n → ℂ) →L[ℂ] E) (i : Fin n) :
    AnalyticAt ℂ (fun w => chartJ R m U w (Pi.single i 1)) z := by
  have H : AnalyticAt ℂ (fun w : ℂ => w^m) z := by fun_prop
  exact H.fun_smul (chartB_analytic h (U (Pi.single i 1)))

theorem chartDet_analytic {n : ℕ} {R : End E} {m : ℕ} {z : ℂ} (h : ‖(z^m) • R‖ < 1)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) :
    AnalyticAt ℂ (chartDet R m U P) z :=
  det_analytic (matrix_entries_analytic _ P (chartJ_basis_analytic h U))

theorem chartNum_analytic {n : ℕ} {R : End E} {m : ℕ} {z : ℂ} (h : ‖(z^m) • R‖ < 1)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E) :
    AnalyticAt ℂ (chartNumerator R m U P x) z :=
  finite_rank_numerator_analytic _ _ _ (chartJ_basis_analytic h U) (chartB_analytic h x)

omit [CompleteSpace E] in
theorem chartDet_at_zero {n : ℕ} (R : End E) {m : ℕ} (hm : 0 < m)
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) :
    chartDet R m U P 0 = 1 := by
  simp [chartDet,smallMatrix,chartJ,zero_pow hm.ne',LinearMap.toMatrix'_one]

theorem chart_solve {n : ℕ} (T : End E) (m : ℕ) {z : ℂ}
    (U : (Fin n → ℂ) →L[ℂ] E) (P : E →L[ℂ] (Fin n → ℂ)) (x : E)
    (h : ‖(z^m) • rankResidual T m U P‖ < 1) :
    let R := rankResidual T m U P
    (1 - z^m • T^m) (chartNumerator R m U P x z) =
      chartDet R m U P z • x := by
  let R := rankResidual T m U P
  let A := 1 - z^m • R
  let B := zResolvent R (z^m)
  have hB (x : E) : A (B x) = x := zResolvent_right h x
  have hJ : chartJ R m U z = B.comp ((z^m) • U) := by
    ext a
    simp [chartJ,B]
  let y := chartNumerator R m U P x z
  have H : A y - ((z^m) • U) (P y) = chartDet R m U P z • x :=
    finite_rank_scaled_solve A B (z^m • U) P x hB _ hJ
  change (1 - z^m • T^m) y = chartDet R m U P z • x
  simp only [A,R,rankResidual,smul_sub,_root_.sub_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,one_apply_eq_self] at H ⊢
  abel_nf at H ⊢
  exact H

#print axioms chart_solve
end KiwiLean.Wave5_6.Continuation
