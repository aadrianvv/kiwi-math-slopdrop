import KiwiLean.R007.OrdinaryExitWhiteLimit

/-! Exact joint evaluation of a retained finite exit mesh. The error
against the fixed limit observation has compact support and vanishing
total white energy, including for nonconstant sequences of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open scoped ENNReal Topology

def ordinaryExitError (reserve : Bool) (R ε θ x : ℝ) (m : ℕ) (M : ℝ) (k : ℕ) : Driving :=
  ordinaryExitLoad reserve m M ε k -
    whiteShift (log ((m : ℝ)+1) - R) (exitLimitLoad reserve R ε θ x)

theorem ordinary_exit_error_supported (reserve : Bool) {R ε : ℝ} (width : exp (-R) ≤ ε)
    (θ x : ℝ) (m : ℕ) (M : ℝ) (k : ℕ) :
    let T := log ((m : ℝ)+1)
    sheetSupported (Ioc (T-R) T) (ordinaryExitError reserve R ε θ x m M k) := by
  intro T
  let w := ordinaryExitWeight reserve m M k
  let U := whiteShift R (macroWhite (integer_exit_meas (m+1) ε w) (integer_exit_mem (m+1) ε w))
  let V := exitLimitLoad reserve R ε θ x
  have us : sheetSupported (Ioc 0 R) U := by
    apply compact_exit_cap_supported (integer_exit_meas (m+1) ε w) (integer_exit_mem (m+1) ε w) R
    intro z out
    exact integer_exit_outside _ _ _ _ fun h => out ⟨width.trans_lt h.1,h.2⟩
  have vs : sheetSupported (Ioc 0 R) V := exitLimit_supported _ width _ _
  have both : sheetSupported (Ioc 0 R) (U-V) := by
    filter_upwards [us,vs,Lp.coeFn_sub U V] with z u v eq out
    rw [eq,Pi.sub_apply,u out,v out,sub_zero]
  have A : ordinaryExitLoad reserve m M ε k = whiteShift (T-R) U := by
    rw [ordinaryExitLoad,exitStencil_as_translation (Nat.succ_pos m) R,Nat.cast_succ]
  rw [ordinaryExitError,A,← map_sub (whiteShift (T-R))]
  simpa only [add_zero,sub_add_cancel] using white_shift_supported both (T-R)

def ordinaryExitRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (m : ℕ) (M ε : ℝ) (k : ℕ) (z : Ω) : ℝ :=
  (∑ i ∈ exitRetainedIndices (m+1) ε, ordinaryExitWeight reserve m M k i * J (logCell i) z) /
    sqrt ((m : ℝ)+1)

theorem ordinary_exit_read_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (m : ℕ) (M ε : ℝ) (k : ℕ) :
    ⇑(J (ordinaryExitLoad reserve m M ε k)) =ᵐ[P] ordinaryExitRead J reserve m M ε k := by
  let s := exitRetainedIndices (m+1) ε
  let w := ordinaryExitWeight reserve m M k
  let g := fun i => w i • J (logCell i)
  let c := 1 / sqrt ((m : ℝ)+1)
  have L : J (ordinaryExitLoad reserve m M ε k) = c • ∑ i ∈ s, g i := by
    simp only [ordinaryExitLoad,exitStencilLoad,Nat.cast_add,Nat.cast_one,map_sum,map_smul,
      Finset.smul_sum,c,g,w,s,smul_smul,mul_comm]
  have r (i : ℕ) : ⇑(g i) =ᵐ[P] fun z => w i * J (logCell i) z := Lp.coeFn_smul _ _
  rw [L]
  filter_upwards [Lp.coeFn_smul c (∑ i ∈ s, g i),Lp.coeFn_finsetSum s g,ae_all_iff.mpr r]
    with z a b d
  rw [a,Pi.smul_apply,smul_eq_mul,b,Finset.sum_apply]
  have eq : (∑ i ∈ s, g i z) = ∑ i ∈ s, w i * J (logCell i) z :=
    Finset.sum_congr rfl fun i _ => d i
  rw [eq,ordinaryExitRead,div_eq_inv_mul]
  simp only [c,one_div,w,s]

theorem ordinary_exit_error_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (reserve : Bool) (R ε θ x : ℝ) (m : ℕ) (M : ℝ) (k : ℕ) :
    ⇑(J (ordinaryExitError reserve R ε θ x m M k)) =ᵐ[P] fun z =>
      ordinaryExitRead J reserve m M ε k z -
        J (whiteShift (log ((m : ℝ)+1) - R) (exitLimitLoad reserve R ε θ x)) z := by
  rw [ordinaryExitError,map_sub]
  filter_upwards [Lp.coeFn_sub (J (ordinaryExitLoad reserve m M ε k))
    (J (whiteShift (log ((m : ℝ)+1) - R) (exitLimitLoad reserve R ε θ x))),
    ordinary_exit_read_ae J reserve m M ε k] with z a b
  rw [a,Pi.sub_apply,b]

theorem ordinary_exit_mesh_energy {I : Type} [Fintype I] {m : ℕ → ℕ} {k : I → ℕ → ℕ}
    {M : ℕ → ℝ} {x : I → ℝ} {ε θ : ℝ}
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (cut : ∀ i, Tendsto (fun n => (k i n : ℝ) / ((m n : ℝ)+1)) atTop (𝓝 (x i)))
    (ep : 0 < ε) (reserve : Bool) (R : ℝ) :
    Tendsto (fun n => ∑ i, ‖ordinaryExitError reserve R ε θ (x i) (m n) (M n) (k i n)‖^2)
      atTop (𝓝 0) := by
  have H := tendsto_finsetSum Finset.univ fun i _ =>
    (ordinary_exit_white_limit ml cap heat tp (cut i) ep reserve R).pow 2
  simpa only [ordinaryExitError,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using H

#print axioms ordinary_exit_error_supported
#print axioms ordinary_exit_error_ae
#print axioms ordinary_exit_mesh_energy
end KiwiLean.R007.Gaussian
