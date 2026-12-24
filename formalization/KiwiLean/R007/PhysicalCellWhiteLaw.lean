import KiwiLean.R007.PhysicalCellScale
import KiwiLean.P4a.IsonormalProcess
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
/-! The canonical independent normal vector in a partition block is
literally the vector of the original physical white noise on disjoint
unit cells, with the correct temperature-dependent variances. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Real KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def physicalCell (a:ℕ):Set ℝ:=Ioc (a:ℝ) ((a:ℝ)+1)
def unitCellLoad (a:ℕ):Lp ℝ 2 (volume:Measure ℝ):=
  indicatorConstLp 2 (measurableSet_Ioc (a:=(a:ℝ)) (b:=(a:ℝ)+1)) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top) (1:ℝ)
theorem unitCell_inner_eq (a b:ℕ):
    ⟪unitCellLoad a,unitCellLoad b⟫=(if a=b then (1:ℝ) else 0):=by
  have H (n:ℕ):(volume:Measure ℝ) (Ioc (n:ℝ) ((n:ℝ)+1))≠∞:=by
    rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top
  rw [unitCellLoad,unitCellLoad,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ (H a) (H b)]
  by_cases e:a=b
  · subst b
    rw [ite_eq_left rfl,inter_self,Real.volume_real_Ioc_of_le (by linarith)]
    ring
  · have D: Ioc (a:ℝ) ((a:ℝ)+1) ∩ Ioc (b:ℝ) ((b:ℝ)+1)=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases hx with ⟨⟨a1,a2⟩,⟨b1,b2⟩⟩
      rcases lt_or_gt_of_ne e with lt|gt
      · have N:(a:ℝ)+1≤(b:ℝ):=by exact_mod_cast (show a+1≤b by omega)
        linarith only [a2,b1,N]
      · have N:(b:ℝ)+1≤(a:ℝ):=by exact_mod_cast (show b+1≤a by omega)
        linarith only [a1,b2,N]
    simp only [D,measureReal_empty,ite_eq_right e]

def weightedCellLoad (L i:ℕ) (h:ℕ→ℝ):Lp ℝ 2 (volume:Measure ℝ):=cellSD (h i) • unitCellLoad (L+i)
theorem weighted_cell_gram (L i j:ℕ) (h:ℕ→ℝ):
    ⟪weightedCellLoad L i h,weightedCellLoad L j h⟫=(if i=j then cellSD (h i)^2 else 0):=by
  unfold weightedCellLoad
  rw [real_inner_smul_left,real_inner_smul_right,unitCell_inner_eq]
  by_cases ij:i=j
  · subst j
    simp [sq]
  · simp [ij]

theorem physical_white_cells {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L d:ℕ) (h:ℕ→ℝ)(hp:∀i,0<h i):
    MeasurePreserving (fun w:Ω=>fun i:Fin d=>J (weightedCellLoad L i.val h) w)
      P (Measure.pi (fun i:Fin d=>gaussianReal 0 (letterVariance (expSuccess (h i.val) (hp _)) (h i.val)))):=by
  let _:IsProbabilityMeasure P:=(hJ 0).hasGaussianLaw.isProbabilityMeasure
  let u:=fun i:Fin d=>weightedCellLoad L i.val h
  have cov (i j:Fin d):cov[⇑(J (u i)),⇑(J (u j));P] = ⟪u i,u j⟫:=by
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean hJ,zero_mul,sub_zero]
    exact eval_inner J _ _
  have I:iIndepFun (fun (i:Fin d) w=>J (u i) w) P:=
    (eval_gaussian hJ u).iIndepFun_of_covariance_eq_zero (fun i j ne=>by
      rw [cov,show ⟪u i,u j⟫ = _ from weighted_cell_gram L i.val j.val h]
      exact ite_eq_right (fun E=> ne (Fin.ext E)))
  have V (i:Fin d):‖u i‖₊^2=letterVariance (expSuccess (h i.val) (hp i.val)) (h i.val):=by
    apply NNReal.coe_injective
    change ‖u i‖^2=(letterVariance _ _:ℝ)
    rw [←real_inner_self_eq_norm_sq];dsimp only [u];rw [weighted_cell_gram,ite_eq_left rfl,exact_cell_variance]
  have laws (i:Fin d):HasLaw (fun w=>J (u i) w)
        (gaussianReal 0 (letterVariance (expSuccess (h i.val) (hp i.val)) (h i.val))) P:=by
    simpa only [V i] using hJ (u i)
  exact (I.hasLaw_pi laws).measurePreserving (Measurable.of_eval (fun i=>eval_meas J (u i)))

#print axioms physical_white_cells
end KiwiLean.R007.BlockFourier
