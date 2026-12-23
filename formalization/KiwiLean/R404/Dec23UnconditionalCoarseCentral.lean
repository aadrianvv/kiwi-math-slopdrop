import KiwiLean.R404.Dec23CoarseEntropyLimit
import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.Dec23ReflectedCircuits
/-! Unconditional all-size central stability from genuine elementary
critical RSW only. It needs no SLE estimate, sharp one-arm prefactor,
four-arm comparison, GPS convergence, cluster tail law or smooth
size-profile assumption. It covers a strict subwindow, not rank 7. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.CoarseEntropy
open KiwiLean.R398.Arm

private theorem coarse_bernoulli_trials :
    ∃s q:ℝ,0<s ∧ 0<q ∧
      (∀L:ℕ,20 ≤ L → ∃W:ℕ,L ≤ W ∧ s ≤ (siteLaw critical).real (horizontalRect 0 0 W L)) ∧
      (∀L:ℕ,20 ≤ L → q ≤ (siteLaw critical).real (closedSeal (4*L))) := by
  obtain ⟨s,sp,S⟩:=record_full_strip_bound
  obtain ⟨q,qp,Q⟩:=RecordCross.critical_record_rings
  refine ⟨s,q,sp,qp,(fun L h=>⟨803*L,by omega,S L (by omega)⟩),?_⟩
  have half:unitInterval.symm critical=critical := by
    apply Subtype.ext;rw [unitInterval.coe_symm_eq];norm_num [critical]
  intro L h
  change q ≤ (siteLaw critical).real (closedShortcutCircuit 0 (4*L))
  rw [RectPivotal.measureReal_closedCircuit,half]
  exact Q 0 (4*L) (by omega)

theorem critical_exp_root_log_floor :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*sqrt (n:ℝ)*log (n:ℝ)) ≤ fullVolumeMass critical n := by
  obtain ⟨s,q,sp,qp,strip,ring⟩:=coarse_bernoulli_trials
  exact floor_from_coarse_rectangles (by norm_num [critical]) (by norm_num [critical]) sp qp strip ring

theorem central_relative_three_quarters {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>(n:ℝ)^(3/4:ℝ)*sqrt (log (n:ℝ))*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨s,q,sp,qp,strip,ring⟩:=coarse_bernoulli_trials
  exact true_central_of_coarse_rectangles sp qp strip ring scale

#print axioms critical_exp_root_log_floor
#print axioms central_relative_three_quarters
end KiwiLean.R404.Triangular.CoarseEntropy
