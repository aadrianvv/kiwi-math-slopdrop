import KiwiLean.R033.GaussianTighten
import KiwiLean.R033.WindowShellFloor
/-! Tighten the nearer radial shell on either end of a true finite 
Gaussian Kac window. The common left/right floor costs a square, not 
a conditional-independence assumption. Negative barriers after the 
first tightening introduce no extra mass charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def nearZone (t s c:ℝ):ℕ:=min (distanceZone t s) (distanceZone t c)
theorem two_end_shell_floor : ∃p:ℝ,0<p ∧ p≤1 ∧ ∀{a b:ℝ},0<a→2*a≤b→
    ∀(Q:PathLaw (windowKernel a b)){ι:Type}[Countable ι](t:ι→ℝ)(s c:ℝ)(j:ℕ),
    (∀i,a≤exp (t i) ∧ exp (t i)≤b)→
    p≤Q.μ.real {w|∀i:{i//nearZone (t i) s c=j},Q.X (t i) w≤ -1}:=by
  obtain ⟨p,hp,p1,W⟩:=window_shell_floor
  refine ⟨p*p,mul_pos hp hp,(mul_le_mul p1 p1 hp.le zero_le_one).trans_eq (one_mul _),?_⟩
  intro a b ha hab Q ι _ t s c j band
  let L:=fun i:{i//distanceZone (t i) s=j}=>t i.val
  let R:=fun i:{i//distanceZone (t i) c=j}=>t i.val
  have B:=KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean
    (window_cov_nonneg (show a<b by linarith only [ha,hab]) Q) L R (fun _=>-1) (fun _=>-1)
  apply ((mul_le_mul (W ha hab Q t s j band) (W ha hab Q t c j band) hp.le measureReal_nonneg).trans B).trans
  apply measureReal_mono ?_ (measure_ne_top Q.μ _)
  intro w h i
  rcases le_total (distanceZone (t i.val) s) (distanceZone (t i.val) c) with q|q
  · exact h.1 ⟨i.val,by simpa only [nearZone,min_eq_left q] using i.property⟩
  · exact h.2 ⟨i.val,by simpa only [nearZone,min_eq_right q] using i.property⟩

theorem physical_near_tighten : ∃L:ℝ,0≤L ∧ ∀{a b:ℝ},0<a→2*a≤b→
    ∀(Q:PathLaw (windowKernel a b)){ι:Type}[Countable ι](t k:ι→ℝ)(s c:ℝ)(e:ℕ→ℝ),
    (∀j,e j∈Set.Icc 0 1)→Summable e→(∀i,a≤exp (t i) ∧ exp (t i)≤b)→(∀i,0≤k i)→
    exp (-L*∑'j:ℕ,e j)*Q.μ.real {w|∀i,Q.X (t i) w≤k i}≤
    Q.μ.real {w|∀i,Q.X (t i) w≤k i-e (nearZone (t i) s c)}:=by
  obtain ⟨p,hp,p1,W⟩:=two_end_shell_floor
  refine ⟨-log p,neg_nonneg.mpr (log_nonpos hp.le p1),?_⟩
  intro a b ha hab Q ι _ t k s c e ep es band kp
  let zone:=fun i=>nearZone (t i) s c
  let n:=cutoffZone a b s
  have bd(i):zone i<n:=(min_le_left _ _).trans_lt (zone_below_cutoff ha (by linarith only [ha,hab]) (band i).1 (band i).2 s)
  have B:=finite_tighten Q.gaussian Q.meas Q.mean (window_cov_nonneg (show a<b by linarith only [ha,hab]) Q)
    t k zone e n (fun i _=>kp i) (fun j _=>ep j) hp (fun j _=>W ha hab Q t s c j band)
  simp only [ite_eq_left (bd _)] at B
  apply le_trans _ B
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply exp_le_exp.mpr
  rw [neg_neg]
  exact mul_le_mul_of_nonpos_left (es.sum_le_tsum _ (fun j _=>(ep j).1)) (log_nonpos hp.le p1)
#print axioms two_end_shell_floor
#print axioms physical_near_tighten
end KiwiLean.R033
