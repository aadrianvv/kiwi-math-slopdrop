import KiwiLean.R007.LogCell
import KiwiLean.R007.PhysicalCellWhiteLaw
import KiwiLean.R007.GenericWindowSampler
import KiwiLean.R007.WhiteCutSupport
/-! An arbitrary (possibly chopped) dyadic packet of the physical wing
is read from the matching **local** window of the actual logarithmic
white sheet. Its normalization is the true unconditioned letter variance;
there is no asymptotic replacement in the product normal law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Real KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.Gaussian
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def logDyadicLoad (L i:ℕ) (h:ℕ→ℝ):Lp ℝ 2 (volume:Measure ℝ):=cellSD (h i) • logCell (L+i)
theorem log_dyadic_gram (L i j:ℕ) (h:ℕ→ℝ):
    ⟪logDyadicLoad L i h,logDyadicLoad L j h⟫=(if i=j then cellSD (h i)^2 else 0):=by
  unfold logDyadicLoad
  rw [real_inner_smul_left,real_inner_smul_right,logCell_inner]
  by_cases ij:i=j
  · subst j
    simp [sq]
  · simp [ij]

theorem log_dyadic_white_cells {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L d:ℕ) (h:ℕ→ℝ)(hp:∀i,0<h i):
    MeasurePreserving (fun w:Ω=>fun i:Fin d=>J (logDyadicLoad L i.val h) w)
      P (Measure.pi (fun i:Fin d=>gaussianReal 0 (letterVariance (expSuccess (h i.val) (hp _)) (h i.val)))):=by
  let _:IsProbabilityMeasure P:=(hJ 0).hasGaussianLaw.isProbabilityMeasure
  let u:=fun i:Fin d=>logDyadicLoad L i.val h
  have cov (i j:Fin d):cov[⇑(J (u i)),⇑(J (u j));P] = ⟪u i,u j⟫:=by
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean hJ,zero_mul,sub_zero]
    exact eval_inner J _ _
  have I:iIndepFun (fun (i:Fin d) w=>J (u i) w) P:=
    (eval_gaussian hJ u).iIndepFun_of_covariance_eq_zero (fun i j ne=>by
      rw [cov,show ⟪u i,u j⟫ = _ from log_dyadic_gram L i.val j.val h]
      exact ite_eq_right (fun E=> ne (Fin.ext E)))
  have V (i:Fin d):‖u i‖₊^2=letterVariance (expSuccess (h i.val) (hp i.val)) (h i.val):=by
    apply NNReal.coe_injective
    change ‖u i‖^2=(letterVariance _ _:ℝ)
    rw [←real_inner_self_eq_norm_sq];dsimp only [u];rw [log_dyadic_gram,ite_eq_left rfl,exact_cell_variance]
  have laws (i:Fin d):HasLaw (fun w=>J (u i) w)
        (gaussianReal 0 (letterVariance (expSuccess (h i.val) (hp i.val)) (h i.val))) P:=by
    simpa only [V i] using hJ (u i)
  exact (I.hasLaw_pi laws).measurePreserving (Measurable.of_eval (fun i=>eval_meas J (u i)))


theorem log_dyadic_support (L n : ℕ) (lp:0<L) (h:ℕ→ℝ) (i:Fin n):
    sheetSupported (Ioc (log L) (log ((L:ℝ)+n))) (logDyadicLoad L i.val h):=by
  have lp':0<(L:ℝ):=by exact_mod_cast lp
  have endp:0<(L:ℝ)+n:=by positivity
  filter_upwards [Lp.coeFn_smul (cellSD (h i.val)) (logCell (L+i.val)),
    logCell_ae (L+i.val)] with x he hc
  intro out
  change (cellSD (h i.val) • logCell (L+i.val):Driving) x=0
  rw [he,Pi.smul_apply,smul_eq_mul,hc,cellFun]
  have no: exp x ∉ Ioc ((L+i.val:ℕ):ℝ) (((L+i.val:ℕ):ℝ)+1):=by
    rintro ⟨hl,hr⟩
    push_cast at hl hr
    apply out
    have H:(i.val:ℝ)+1≤(n:ℝ):=by exact_mod_cast i.isLt
    exact ⟨(log_lt_iff_lt_exp lp').mpr (lt_of_le_of_lt (by linarith only [Nat.cast_nonneg (α:=ℝ) i.val] : (L:ℝ)≤L+i.val) hl),
      (le_log_iff_exp_le endp).mpr (by linarith only [hr,H])⟩
  simp only [ite_eq_right no,mul_zero]

theorem log_dyadic_window (L n:ℕ) (lp:0<L)(nl:n≤L):
    0≤log L ∧ log L≤log ((L:ℝ)+n) ∧ log ((L:ℝ)+n)≤log L+1:=by
  have lp':0<(L:ℝ):=by exact_mod_cast lp
  have m:(n:ℝ)≤L:=by exact_mod_cast nl
  have hlo:1≤(L:ℝ):=by exact_mod_cast lp
  refine ⟨log_nonneg hlo, Real.log_le_log lp' (by linarith only [Nat.cast_nonneg (α:=ℝ) n]),?_⟩
  have bound:=Real.log_le_log (show 0<(L:ℝ)+n by positivity) (show (L:ℝ)+n≤L*2 by linarith only [m])
  rw [Real.log_mul lp'.ne' (by norm_num)] at bound
  linarith only [bound,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

#print axioms log_dyadic_white_cells
#print axioms log_dyadic_support
#print axioms log_dyadic_window
end KiwiLean.R007.BlockFourier
