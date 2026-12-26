import KiwiLean.R007.LogCellPair
import KiwiLean.R007.PhysicalCellWhiteLaw

/-! # Realization of the low cut process on stationary white noise -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian Finset
open KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))

def observedLoad (M : ℝ) (i : ℕ) : Driving := cellSD (cellSize M i) • logCell i

def observedPath (M : ℝ) (d : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  J (observedLoad M i.val) ω

theorem observed_law (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {M : ℝ} (hM : 0 < M) (d : ℕ) :
    MeasurePreserving (observedPath J M d) P (whiteCells hM 0 d) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let u := fun i : Fin d => observedLoad M i.val
  have cov (i j : Fin d) : cov[⇑(J (u i)),⇑(J (u j));P] = ⟪u i,u j⟫ := by
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean law,zero_mul,sub_zero]
    exact eval_inner J _ _
  have I : iIndepFun (fun (i : Fin d) w => J (u i) w) P :=
    (eval_gaussian law u).iIndepFun_of_covariance_eq_zero (fun i j ne => by
      rw [cov]
      dsimp only [u,observedLoad]
      rw [real_inner_smul_left,real_inner_smul_right,logCell_inner,
        ite_eq_right (fun E => ne (Fin.ext E)),mul_zero,mul_zero])
  have V (i : Fin d) : ‖u i‖₊^2 = cellVar hM (0+i.val) := by
    apply NNReal.coe_injective
    change ‖u i‖^2 = (letterVariance _ _ : ℝ)
    rw [←real_inner_self_eq_norm_sq,Nat.zero_add,boltzmann_success_as_exp M hM _]
    dsimp only [u,observedLoad,cellSize]
    rw [real_inner_smul_left,real_inner_smul_right,logCell_inner,ite_eq_left rfl,
      exact_cell_variance,mul_one,sq]
  have laws (i : Fin d) : HasLaw (fun w => J (u i) w)
        (gaussianReal 0 (cellVar hM (0+i.val))) P := by
    simpa only [V i] using law (u i)
  exact (I.hasLaw_pi laws).measurePreserving (Measurable.of_eval (fun i => eval_meas J (u i)))

theorem onCells_ae (M : ℝ) (d k : ℕ) :
    ∀ᵐ ω ∂P, onCells (observedPath J M d ω) k = J (cellApprox M d k) ω := by
  have he : J (cellApprox M d k) =
      ∑ i : Fin d, cutW k i.val • J (observedLoad M i.val) := by
    simp only [cellApprox,map_sum,mul_smul,map_smul,observedLoad]
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i : Fin d =>
      cutW k i.val • J (observedLoad M i.val)),
      ae_all_iff.mpr (fun i : Fin d => Lp.coeFn_smul (cutW k i.val) (J (observedLoad M i.val)))]
      with ω hω h
  rw [hω,onCells]
  exact sum_congr rfl fun i _ => (h i).symm

theorem cap_ae (k : ℕ) :
    ∀ᵐ ω ∂P, J (capLoad k) ω = √2 * √(k:ℝ) * J (load (log k)) ω := by
  rw [capLoad,map_smul]
  exact Lp.coeFn_smul _ _

#print axioms observed_law
#print axioms onCells_ae
end KiwiLean.R007.Switch.Low
