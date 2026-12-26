import KiwiLean.R007.LowDyadicTransfer
import KiwiLean.R007.LocalPaddedDecoder

/-! # Simultaneous strong approximation for low cut statistics

A geometric family of physical packets covers the initial segment.
Each packet uses the actual local sampler once. Its prefix error is
multiplied by the first cut weight on the packet before summing.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier BlockApprox Finset
open scoped ENNReal Classical Topology

theorem single_window {M : ℝ} (hM : 0 < M) (o d : ℕ) (hd : 0 < d) (ho : d ≤ o+1)
    (hfit : ((o+d:ℕ):ℝ) ≤ M) {p : ℕ} (hp : 96 ≤ p) (he : Even p) {R : ℝ} (hr : 0 < R) :
    Nonempty (Block hM o d (2*R) (slabC p/R^p)) := by
  let h (i : ℕ) := cellSize M (o+i)
  have hh (i : ℕ) : 0 < h i := by unfold h cellSize; positivity
  have hcap (i : ℕ) (hi : i < d) : h i ≤ 1 := by
    apply (div_le_one hM).mpr
    apply le_trans _ hfit
    exact_mod_cast (show o+i+1 ≤ o+d by omega)
  obtain ⟨S,_,H⟩ := local_padded_sampler d hd h hh hcap
  let P := normalCells (windowVars h hh) d
  let Q := P.prod (volume : Measure unitInterval)
  let Ω := (Fin d → ℝ) × unitInterval
  let x (z : Ω) := (S z.1 z.2).1
  let f (z : Ω) := (S z.1 z.2).2
  obtain ⟨HX,HY,HZ⟩ := H P id (MeasurePreserving.id P)
  have hq (i : ℕ) : geomSuccess (boltzTilt M hM) (o+i) = expSuccess (h i) (hh i) :=
    boltzmann_success_as_exp M hM _
  have hx : MeasurePreserving x Q (tailWingLaw (boltzTilt M hM) o d) := by
    simp only [tailWingLaw,hq]
    exact HX
  have hg : MeasurePreserving Prod.fst Q (whiteCells hM o d) := by
    have hu : whiteCells hM o d = P := by
      unfold whiteCells P normalCells windowVars cellVar
      simp only [hq]
      rfl
    rw [hu]
    exact measurePreserving_fst
  let L := R * (2*(d:ℝ))^α
  have hl : 0 < L := by unfold L; positivity
  let G (z : Ω) := 0 ≤ f z ∧ ∀ t ≤ d,
    |∑ i ∈ range t, observedError h hh (x z) z.1 i| ≤ f z
  have hy : ∀ᵐ z ∂Q, G z := HY
  let B : Set Ω := {z | ¬G z ∨ L ≤ f z}
  refine ⟨⟨Ω,Q,x,Prod.fst,hx,hg,B,?_,?_⟩⟩
  · have hb : Q B ≤ Q {z | L^p ≤ (f z)^p} := by
      apply measure_mono_ae
      filter_upwards [hy] with z hz
      intro h'
      exact pow_le_pow_left₀ hl.le (Or.resolve_left h' (not_not.mpr hz)) _
    have hi : Integrable (fun z => f z^p) Q := (HZ p hp he).1
    have ht := mul_meas_ge_le_integral_of_nonneg (μ:=Q)
      (ae_of_all _ (fun z => he.pow_nonneg (f z))) hi (L^p)
    apply (ENNReal.toReal_mono (measure_ne_top _ _) hb).trans
    apply le_of_mul_le_mul_left _ (pow_pos hl p)
    apply (ht.trans (HZ p hp he).2).trans_eq
    change slabC p * ((2*(d:ℝ))^α)^p = _
    unfold L
    rw [mul_pow]
    field_simp
  · intro z hz k hk
    have hz' : G z ∧ f z < L := by
      change ¬(¬G z ∨ L ≤ f z) at hz
      exact ⟨by tauto,lt_of_not_ge (fun he' => hz (Or.inr he'))⟩
    have hw := actual_durfee_weighted_error k (o+1) d (by omega)
      (observedError h hh (x z) z.1) (f z) hz'.1.2
    have hw' : |discrepancy hM o (x z) z.1 k| ≤ min 1 ((k:ℝ)/((o+1:ℕ):ℝ))*f z := by
      rw [← Fin.sum_univ_eq_sum_range] at hw
      apply le_trans _ hw
      apply le_of_eq
      congr 1
      apply sum_congr rfl
      intro i _
      have hrow : rowWeight k (o+1) i.val = cutW k (o+i.val) := by
        unfold rowWeight cutW
        rw [show o+1+i.val=o+i.val+1 by omega,Nat.cast_succ]
      simp only [observedError,dite_eq_left i.isLt,hrow,hq]
      rfl
    apply hw'.trans
    apply (mul_le_mul_of_nonneg_left hz'.2.le (by positivity)).trans
    unfold L
    linear_combination R * cut_scale hd ho hk

theorem initial_windows {M : ℝ} (hM : 0 < M) (j : ℕ)
    (hfit : (2:ℝ)^j ≤ M) {p : ℕ} (hp : 96 ≤ p) (he : Even p) {R : ℝ} (hr : 0 < R) :
    Nonempty (Block hM 0 (2^j) ((j+1:ℝ)*(2*R)) ((j+1:ℝ)*(slabC p/R^p))) := by
  induction j with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,one_mul]
    exact single_window hM 0 1 (by omega) (by omega) (by simpa using hfit) hp he hr
  | succ j ih =>
    obtain ⟨A⟩ := ih ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ j)).trans hfit)
    have hlen : 2^j+2^j = (2:ℕ)^(j+1) := by rw [pow_succ,mul_two]
    obtain ⟨B⟩ := single_window hM (2^j) (2^j) (by positivity) (by omega)
      (by rw [hlen];exact_mod_cast hfit) hp he hr
    rw [← hlen,Nat.cast_succ,add_one_mul ((j:ℝ)+1),add_one_mul ((j:ℝ)+1)]
    exact ⟨A.join B⟩

#print axioms single_window
#print axioms initial_windows
end KiwiLean.R007.Switch.Low
