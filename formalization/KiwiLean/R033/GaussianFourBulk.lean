import KiwiLean.R033.GaussianGlobalGluing
import KiwiLean.R033.PolynomialPersistence
import KiwiLean.R033.KacChartGeometry
import KiwiLean.R033.GaussianTransforms

/-! The four actual Kac charts, not four independent substitutes. Their four
marginals dominate the same stationary-sech probability, and the intervals
left by those comparisons are confined to the two microscopic physical caps. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}

theorem chart_marginals (h:NormalCoeffs a μ) (L:PathLaw stationary) (m:ℕ) {T e:ℝ}
    (ht:0≤T) (es:e^2=1) :
    survival L.samples L.μ T ≤ μ.real (below (physical a (2*m+1)) (innerSet T e) 0) ∧
    survival L.samples L.μ T ≤ μ.real (below (physical a (2*m+1)) (outerSet T e) 0) := by
  have ss:∀j,(e^j)^2=1:= fun j=>by rw [←pow_mul,Nat.mul_comm,pow_mul,es,one_pow]
  let n:=2*m
  have hd:0<n+1:=Nat.succ_pos _
  let F:=signedReindex a id (fun j=>e^j)
  let R:=signedReindex a (revIndex n) (fun j=>e^j)
  have f:=h.transform Function.injective_id (fun j=>e^j) ss
  have g:=h.transform (revIndex_injective n) (fun j=>e^j) ss
  constructor
  · apply (actual_polynomial_persistence (a:=F) hd f.meas f.indep f.gauss f.centered f.unitVar L ht).trans (measureReal_mono ?_)
    rintro ω hw x ⟨t,htt,rfl⟩
    change (kac (n+1) (fun j=>a j ω)).eval (e*arg t)≤0
    rw [←signed_eval]
    exact hw t htt
  · apply (actual_polynomial_persistence (a:=R) hd g.meas g.indep g.gauss g.centered g.unitVar L ht).trans (measureReal_mono ?_)
    rintro ω hw x ⟨t,htt,nz,rfl⟩
    have q:=hw t htt
    change (kac (n+1) (fun i=>e^i*a (revIndex n i) ω)).eval (arg t) ≤ 0 at q
    rw [signed_eval,rev_eval_eq (fun i=>a i ω) n (e*arg t)] at q
    have eq:=reverse_eval n (fun i=>a i ω) (inv_ne_zero nz)
    rw [inv_inv] at eq
    change (kac (n+1) (fun j=>a j ω)).eval ((e*arg t)⁻¹) ≤ 0
    rw [←eq];exact mul_nonpos_of_nonpos_of_nonneg q (by dsimp [n]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

#print axioms chart_marginals
end KiwiLean.R033
