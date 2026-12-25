import KiwiLean.R007.MacroStencilEnergy
import KiwiLean.R007.EndCapProbeStability
/-! An arbitrary number of adjacent physical observations can be replaced
by a fixed exit mesh under the true retained wall. The slope energy lives on
one compact raw cap, and is charged only once, not once per lattice point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem physical_exit_mesh_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (R:ℕ):∃C:ℝ,0≤C ∧ ∀{d m:ℕ}(_mp:0<m)(L N:ℕ)(_Lp:0<L)(w:ℕ→ℝ)
      {B:ℝ}(_B0:0≤B)(_wb:∀i∈range d,|w i|≤B)(u:Fin d→Driving)
      (_std:MeasurePreserving (fun z i=>J (u i) z) P (normalCells (fun _=>1) d))
      {T:ℝ}{ι:Type}[Countable ι](t h:ι→ℝ)(_T1:1≤T)(_ti:∀i,t i∈Icc 0 T)(_h0:∀i,0≤h i)
      (_supp:∀i,sheetSupported (capSupport T R) (u i)){mesh δ:ℝ}(_mz:0<mesh)(_dz:0<δ),
      let A:={z|∀i,J (interior T (t i)) z≤h i}
      let X:=fun z=>thresholdCurve L w (fun i=>J (u i) z)
      (P.restrict A).real {z|∃k l:ℕ,k≤l ∧ l≤N ∧ ((l-k:ℕ):ℝ)/m≤mesh ∧
        δ < |(X z l-X z k)/sqrt (m:ℝ)|} ≤ P.real A*C*
          sqrt (((N:ℝ)*(((1/(L:ℝ))*B*sqrt (d:ℝ))^2*normalMoment 2))/(δ^2/mesh)):=by
  obtain ⟨C,c0,S⟩:=retained_joint_cap_event law R
  refine ⟨C,c0,?_⟩
  intro d m mp L N Lp w B B0 wb u std T ι _ t h T1 ti h0 supp mesh δ mz dz A X
  let Q:=normalCells (fun _=>1) d
  let E:=fun v:Fin d→ℝ=>curveEnergy (thresholdCurve L w v) N
  let D:ℝ:=δ^2/mesh
  have E0(v:Fin d→ℝ):0≤E v:=sum_nonneg (fun _ _=>sq_nonneg _)
  have eme:Measurable E:=Finset.measurable_fun_sum _ (fun j _=>by
    apply Measurable.pow_const;apply Measurable.sub <;> unfold thresholdCurve linearCellTotal <;>
      exact Finset.measurable_fun_sum _ (fun i _=>(measurable_pi_apply i).const_mul _))
  have dm:0<D:=div_pos (sq_pos_of_pos dz) mz
  have V:=actual_macro_energy (d:=d) N L Lp w B0 wb
  have v0:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=E) (ae_of_all _ E0) V.1 D
  have tail:Q.real {v|D≤E v}≤((N:ℝ)*(((1/(L:ℝ))*B*sqrt (d:ℝ))^2*normalMoment 2))/D:=
    (le_div_iff₀ dm).mpr (by rw [mul_comm];exact v0.trans V.2)
  have wm:MeasurableSet {v|D≤E v}:=measurableSet_le measurable_const eme
  have S₁:=S t h u T1 ti h0 supp {v|D≤E v} wm
  have S₂:P.real {z|D≤E (fun i=>J (u i) z)}=Q.real {v|D≤E v}:=
    congrArg ENNReal.toReal (std.measure_preimage wm.nullMeasurableSet)
  apply (measureReal_mono (s₂:={z|D≤E (fun i=>J (u i) z)}) ?_ (measure_ne_top (P.restrict A) _)).trans
  · exact S₁.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (S₂.trans_le tail)) (mul_nonneg measureReal_nonneg c0))
  · rintro z ⟨k,l,kl,leN,span,bad⟩
    let x:=fun i=>J (u i) z
    have H:=normalized_stencil_energy mp kl leN (thresholdCurve L w x)
    have D₁:=mul_le_mul_of_nonneg_right span (E0 x)
    apply (div_le_iff₀ mz).mpr
    have W:= (sq_lt_sq₀ dz.le (abs_nonneg _)).mpr bad
    rw [sq_abs] at W
    exact (W.le.trans (H.trans D₁)).trans_eq (mul_comm _ _)

#print axioms physical_exit_mesh_price
end KiwiLean.R007.Gaussian
