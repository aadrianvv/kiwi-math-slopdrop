import KiwiLean.S0001.MeetingGap
import KiwiLean.S0001.MeetingShiftCore

open scoped BigOperators Matrix
open Matrix MeasureTheory Set

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nonnegative Hilbert--Schmidt excess above the stationary component. -/
noncomputable def gramExcess (D : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  trace (heatGram D t) - 1

theorem gramExcess_continuous (D : Matrix ι ι ℝ) : Continuous (gramExcess D) := by
  have h : Continuous (fun t => trace (heatGram D t)) := by
    unfold trace
    exact continuous_finsetSum _ (fun i _ => continuous_iff_continuousAt.mpr fun t =>
      (heatGram_entry_deriv D i i t).continuousAt)
  exact h.sub continuous_const

theorem gramExcess_nonneg (D J : Matrix ι ι ℝ) (t : ℝ)
    (hJ : J*J=J) (hJs : Jᵀ=J) (htraceJ : trace J = 1) (hDJ : D*J=0) :
    0 ≤ gramExcess D t := by
  let P := heat D t
  have hPJ : P*J=J := heat_mul_proj D J t hDJ
  have hJP : J*Pᵀ=J := by
    have h := congrArg transpose hPJ
    rwa [transpose_mul, hJs] at h
  have hpos := (posSemidef_self_mul_conjTranspose (P-J)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, hJs, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hPJ, hJP, hJ, sub_self, sub_zero, trace_sub, htraceJ] at hpos
  unfold gramExcess heatGram
  rwa [heat_transpose]

/-- Stationary-component cancellation of the auxiliary strictly positive
    generator. The hypotheses are exact matrix identities (kernel
    projection, inverse of the shifted reversible generator), not any
    heat-semigroup probability or trace estimate. -/
theorem gramExcess_integral_le (S D J G : Matrix ι ι ℝ)
    (hD : D + Dᵀ = S + S) (hJ : J*J=J) (hJs : Jᵀ=J)
    (htraceJ : trace J=1) (hDJ : D*J=0) (hJD : J*D=0)
    (hpos : (S+J).PosDef) (hinv : (S+J)⁻¹=G+J)
    (H : ℝ) (hH : 0 < H) (htrG : trace G ≤ H) :
    IntegrableOn (gramExcess D) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), gramExcess D t) ≤ trace G / 2 := by
  have hD' : D+J + (D+J)ᵀ = S+J + (S+J) := by
    rw [transpose_add,hJs]
    calc
      _ = (D+Dᵀ)+(J+J) := by abel
      _ = _ := by rw [hD]; abel
  have htrace' : trace (S+J)⁻¹ ≤ H+1 := by
    rw [hinv,trace_add,htraceJ]
    linarith
  have hH' : 0 < H+1 := by linarith
  obtain ⟨hint',hlim'⟩ := heatGram_decay_integrable (S+J) (D+J) (H+1) hH' hD'
    (spectral_gap_from_trace (S+J) hpos (H+1) hH' htrace')
  have hbound' := heatGram_trace_integral_le (S+J) (D+J) hpos hD' hint' hlim'
  have hI' : IntegrableOn (fun t => trace (heatGram (D+J) t)) (Ioi (0 : ℝ)) := by
    unfold trace
    exact integrable_finsetSum _ (fun i _ => hint' i i)
  have hIexp : IntegrableOn (fun t : ℝ => Real.exp (-2*t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hshift : ∀ t, trace (heatGram (D+J) t) = gramExcess D t + Real.exp (-2*t) := by
    intro t
    rw [heatGram_shift D J t hJ hJs hDJ hJD, trace_add, trace_smul, htraceJ, smul_eq_mul, mul_one]
    unfold gramExcess
    ring
  have hf : gramExcess D = fun t => trace (heatGram (D+J) t) - Real.exp (-2*t) := by
    ext t
    rw [hshift]
    ring
  constructor
  · rw [hf]
    exact hI'.sub hIexp
  · rw [hf,integral_sub hI' hIexp]
    have he : ∫ t in Ioi (0 : ℝ), Real.exp (-2*t) = 1/2 := by
      rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
      norm_num
    rw [he]
    rw [hinv,trace_add,htraceJ] at hbound'
    linarith

end KiwiLean.S0001
