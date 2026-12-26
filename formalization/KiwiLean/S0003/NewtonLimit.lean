import KiwiLean.S0003.ShellRotation

/-! Removing the regularization by monotone convergence. The true
Newtonian kernel is infinite on the diagonal in dimensions d ≥ 3. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def weight (x y : Space d) :=
  ENNReal.ofReal ‖x-y‖ ^ (2-(d:ℝ))

lemma weight_cont : Continuous (Function.uncurry (weight (d := d))) :=
  ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (continuous_fst.sub continuous_snd).norm)

def reg (n : ℕ) := 1/((n:ℝ)+1)

lemma reg_pos (n : ℕ) : 0 < reg n := by unfold reg; positivity

theorem limit_weight (x y : Space d) :
    Tendsto (fun n => ENNReal.ofReal (kernel (reg n) x y)) atTop
      (𝓝 (weight x y)) := by
  have H : Tendsto (fun n => ‖x-y‖^2 + reg n) atTop (𝓝 (‖x-y‖^2)) := by
    simpa [reg] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (‖x-y‖^2)
  have L := (ENNReal.continuous_rpow_const (y := power d)).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal H)
  rw [ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.rpow_natCast_mul,
    show (↑(2:ℕ):ℝ)*power d = 2-d by unfold power; push_cast; ring] at L
  exact L.congr fun n => (ENNReal.ofReal_rpow_of_pos
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖x-y‖) (reg_pos n)))

lemma shell_limit (hd : 3 ≤ d) (x : Space d) :
    (∫⁻ θ : Direction d, weight x θ.val ∂uniform d) =
      ⨆ n, ENNReal.ofReal (shell (reg n) x) := by
  let _ : NeZero d := ⟨by omega⟩
  let F (n : ℕ) (θ : Direction d) := kernel (reg n) x θ.val
  let W (n : ℕ) (θ : Direction d) := ENNReal.ofReal (F n θ)
  have C (n : ℕ) : Continuous (F n) :=
    (kernel_cont (d := d) (reg_pos n)).comp (f := fun θ : Direction d => (x,θ.val))
      (continuous_const.prodMk continuous_subtype_val)
  have I (n : ℕ) : Integrable (F n) (uniform d) :=
    integrableOn_univ.mp ((C n).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have m : Monotone W := by
    intro i j ij θ
    apply ENNReal.ofReal_le_ofReal
    unfold F kernel
    apply rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (sq_nonneg _) (reg_pos _))
    · exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr ij) le_rfl))
    have l : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold power
    linarith
  have L (θ : Direction d) : weight x θ.val = ⨆ n, W n θ :=
    tendsto_nhds_unique (limit_weight x θ.val) (tendsto_atTop_iSup (fun _ _ h => m h θ))
  simp_rw [L]
  rw [lintegral_iSup (fun n => (C n).measurable.ennreal_ofReal) m]
  exact iSup_congr fun n => (ofReal_integral_eq_lintegral_ofReal (I n)
    (Eventually.of_forall fun θ => rpow_nonneg
      (add_nonneg (sq_nonneg _) (reg_pos n).le) _)).symm

end Newton
end KiwiLean.S0003
