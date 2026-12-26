import KiwiLean.R033.WindowShellFloor
/-! Full arbitrary-center version, using two separated unit pieces per shell.
No independence between the pieces is asserted: countable Gaussian
association gives a squared universal lower mass. This is the deterministic
relative-barrier pricing step in the conditioning domination estimate (1). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem symmetric_kac_wall_price {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) {ι:Type} [Countable ι]
    (t k:ι→ℝ) (s:ℝ) {D:ℝ},0≤D→(∀i,a≤exp (t i) ∧ exp (t i)≤b)→(∀i,0≤k i)→
    Q.μ.real {w|∀i,Q.X (t i) w≤k i+D*exp (-η*|t i-s|)} ≤
      (A*(1+D)^K) * Q.μ.real {w|∀i,Q.X (t i) w≤k i} := by
  obtain ⟨p,hp,p1,W⟩:=window_shell_floor
  let c:ℝ:= -log p
  have hc:0≤c:=neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨c/η,exp (c*(1+1/(1-exp (-η)))),div_nonneg hc hη.le,exp_pos _,?_⟩
  intro a b ha hab Q ι _ t k s D hD band hk
  let zone:=fun i=>distanceZone (t i) s
  let n:=cutoffZone a b s
  let e:=fun j:ℕ=>D*(exp (-η))^j
  have hpos:=window_cov_nonneg (show a<b by linarith only [ha,hab]) Q
  have bound(i):zone i<n:=zone_below_cutoff ha (by linarith only [ha,hab]) (band i).1 (band i).2 s
  have g:=KiwiLean.R007.Gaussian.finite_block_comparison Q.gaussian Q.meas Q.mean hpos t k zone e n
    (fun i _=>hk i) (fun j _=>mul_nonneg hD (pow_nonneg (exp_pos _).le _)) hp p1 (fun j _=>W ha hab Q t s j band)
  have incl:{w|∀i,Q.X (t i) w≤k i+D*exp (-η*|t i-s|)} ⊆ {w|∀i,Q.X (t i) w≤k i+if zone i<n then e (zone i) else 0}:=by
    intro w hw i
    apply (hw i).trans
    rw [ite_eq_left (bound i)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (zone_wall_upper hη.le s (t i)) hD) _
  apply ((measureReal_mono incl).trans g).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (KiwiLean.R007.Gaussian.clipped_exponential_budget hD hη n) hc)).trans_eq
  rw [rpow_def_of_pos (show 0<1+D by linarith only [hD]),←exp_add];congr 1;ring
#print axioms symmetric_kac_wall_price
end KiwiLean.R033
