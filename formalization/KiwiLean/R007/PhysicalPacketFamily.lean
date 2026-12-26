import KiwiLean.R007.LogDyadicCells
import KiwiLean.R007.IndependentPacketCurry
/-! All possibly truncated dyadic packets of one ORIGINAL logarithmic white sheet.
Independence is a proved joint product law on the whole array. Disjointness is
an injection of the literal physical integer cell addresses, not a probabilistic
independence premise; cell horizons may have different lengths and temperatures. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Real KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem physical_packet_family {Ω B:Type} [Fintype B] [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L n:B→ℕ)(h:B→ℕ→ℝ)(hp:∀b i,0<h b i)
    (disj:Function.Injective (fun j:Σ b,Fin (n b)=>L j.1+j.2.val)):
    MeasurePreserving (fun w b (i:Fin (n b))=>J (logDyadicLoad (L b) i.val (h b)) w) P
      (Measure.pi (fun b=>normalCells (windowVars (h b) (hp b)) (n b))):=by
  let _ : IsProbabilityMeasure P:=(law 0).hasGaussianLaw.isProbabilityMeasure
  let S:=Σ b,Fin (n b)
  let u:=fun j:S=>logDyadicLoad (L j.1) j.2.val (h j.1)
  let G:=fun b (i:Fin (n b))=>gaussianReal 0 (windowVars (h b) (hp b) i.val)
  have gram(i j:S)(ne:i≠j):⟪u i,u j⟫=(0:ℝ):=by
    dsimp only [u,logDyadicLoad]
    rw [real_inner_smul_left, real_inner_smul_right, logCell_inner,
      ite_eq_right (fun e=>ne (disj e)),mul_zero,mul_zero]
  have I:iIndepFun (fun (j:S) w=>J (u j) w) P:=
    (eval_gaussian law u).iIndepFun_of_covariance_eq_zero (fun i j ne=>by
      rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean law,zero_mul,sub_zero]
      exact (eval_inner J (u i) (u j)).trans (gram i j ne))
  have norm (j:S): ‖u j‖₊^2=windowVars (h j.1) (hp j.1) j.2.val:=by
    apply NNReal.coe_injective
    change ‖u j‖^2=(letterVariance _ _:ℝ)
    rw [←real_inner_self_eq_norm_sq];dsimp only [u];rw [log_dyadic_gram,ite_eq_left rfl,exact_cell_variance]
  have H (j:S):HasLaw (fun w=>J (u j) w) (G j.1 j.2) P:=by
    simpa only [norm,G] using law (u j)
  have p:MeasurePreserving (fun w j=>J (u j) w) P (Measure.pi fun j:S=>G j.1 j.2):=
    (I.hasLaw_pi H).measurePreserving (Measurable.of_eval (fun j=>eval_meas J _))
  exact (independent_packet_curry G).comp p
#print axioms physical_packet_family
end KiwiLean.R007.BlockFourier
