import KiwiLean.P5d.SegmentWord
import Mathlib.Topology.Order.ProjIcc

/-! Reconstruction by clamping each child to the portion already traversed.
Outside the designated cell its contribution is constant on each side. -/
namespace KiwiLean.P5e.Pieces
open KiwiLean.P5d Finset
noncomputable section

variable {N d : ℕ}

def clock (i : Fin N) (t : ↥unitInterval) : ↥unitInterval :=
  Set.projIcc 0 1 zero_le_one ((N:ℝ)*(t:ℝ)-i.val)

def insertPiece (i : Fin N) (w : WalkPath d) : WalkPath d where
  toFun t := (Real.sqrt N)⁻¹ • (w (clock i t) - w 0)
  continuous_toFun := by
    have hc : Continuous (clock i) := continuous_projIcc.comp (by fun_prop)
    have hz : Continuous (fun _t : ↥unitInterval ↦ w 0) := continuous_const
    exact ((w.continuous.comp hc).sub hz).const_smul (Real.sqrt N)⁻¹

theorem insert_meas (i : Fin N) : Measurable (insertPiece (d := d) i) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun w : WalkPath d ↦ (Real.sqrt N)⁻¹ • (w (clock i t) - w 0))
  have hc (u : ↥unitInterval) : Continuous (fun w : WalkPath d ↦ w u) := continuous_eval_const _
  exact (((hc (clock i t)).sub (hc 0)).const_smul (Real.sqrt N)⁻¹).measurable

theorem clock_left (i : Fin N) {t : ↥unitInterval} (ht : (N:ℝ)*(t:ℝ) ≤ i.val) :
    clock i t = 0 := by
  apply Subtype.ext
  change max (0:ℝ) (min 1 ((N:ℝ)*(t:ℝ)-i.val)) = 0
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

theorem clock_right (i : Fin N) {t : ↥unitInterval} (ht : (i.val:ℝ)+1 ≤ N*(t:ℝ)) :
    clock i t = 1 := by
  apply Subtype.ext
  change max (0:ℝ) (min 1 ((N:ℝ)*(t:ℝ)-i.val)) = 1
  rw [min_eq_left (by linarith : 1 ≤ (N:ℝ)*(t:ℝ)-i.val),max_eq_right zero_le_one]

theorem clock_middle (hn : 0 < N) (i : Fin N) {t : ↥unitInterval}
    (hl : (i.val:ℝ) ≤ N*(t:ℝ)) (hu : (N:ℝ)*(t:ℝ) ≤ (i.val:ℝ)+1) :
    blockTime hn i (clock i t) = t := by
  apply Subtype.ext
  change ((i.val:ℝ)+max 0 (min 1 ((N:ℝ)*(t:ℝ)-i.val)))/N = (t:ℝ)
  rw [min_eq_right (by linarith : (N:ℝ)*(t:ℝ)-i.val ≤ 1),
    max_eq_right (sub_nonneg.mpr hl),div_eq_iff (by positivity)]
  ring

theorem inserted (hn : 0 < N) (f : WalkPath d) (i : Fin N) (t : ↥unitInterval) :
    insertPiece i (segment hn i f) t =
      f (min t (boundary N (i.val+1))) - f (min t (boundary N i.val)) := by
  change (Real.sqrt N)⁻¹ • (Real.sqrt N •
    (f (blockTime hn i (clock i t)) - f (blockTime hn i 0)) -
    Real.sqrt N • (f (blockTime hn i 0)-f (blockTime hn i 0))) = _
  rw [sub_self,smul_zero,sub_zero,inv_smul_smul₀ (by positivity),blockTime_zero]
  have hl : (N:ℝ)*(boundary N i.val:ℝ) = i.val := by
    change (N:ℝ)*(((min i.val N : ℕ):ℝ)/N) = _
    rw [min_eq_left i.isLt.le,mul_div_cancel₀ _ (by positivity)]
  have hu : (N:ℝ)*(boundary N (i.val+1):ℝ) = (i.val:ℝ)+1 := by
    change (N:ℝ)*(((min (i.val+1) N : ℕ):ℝ)/N) = _
    rw [min_eq_left (Nat.succ_le_of_lt i.isLt),mul_div_cancel₀ _ (by positivity),
      Nat.cast_succ]
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rcases le_total ((N:ℝ)*(t:ℝ)) (i.val:ℝ) with h | h
  · have h₁ : t ≤ boundary N i.val :=
      Subtype.coe_le_coe.mp <| le_of_mul_le_mul_left (h.trans_eq hl.symm) hp
    have h₂ : t ≤ boundary N (i.val+1) :=
      Subtype.coe_le_coe.mp <| le_of_mul_le_mul_left (show (N:ℝ)*(t:ℝ) ≤ N*(boundary N (i.val+1):ℝ) by linarith) hp
    rw [clock_left i h,blockTime_zero,min_eq_left h₁,min_eq_left h₂,sub_self,sub_self]
  have h₁ : boundary N i.val ≤ t :=
      Subtype.coe_le_coe.mp <| le_of_mul_le_mul_left (hl.le.trans h) hp
  rw [min_eq_right h₁]
  rcases le_total ((N:ℝ)*(t:ℝ)) ((i.val:ℝ)+1) with h' | h'
  · have h₂ : t ≤ boundary N (i.val+1) :=
      Subtype.coe_le_coe.mp <| le_of_mul_le_mul_left (h'.trans_eq hu.symm) hp
    rw [clock_middle hn i h h',min_eq_left h₂]
  · have h₂ : boundary N (i.val+1) ≤ t :=
      Subtype.coe_le_coe.mp <| le_of_mul_le_mul_left (hu.le.trans h') hp
    rw [clock_right i h',blockTime_one,min_eq_right h₂]

theorem restore_all (hn : 0 < N) (f : WalkPath d) (hf : f 0 = 0) :
    ∑ i : Fin N, insertPiece i (segment hn i f) = f := by
  apply ContinuousMap.ext
  intro t
  let g (j : ℕ) := f (min t (boundary N j))
  rw [ContinuousMap.sum_apply]
  simp_rw [inserted hn]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ g (j+1)-g j),sum_range_sub]
  have he : boundary N N = 1 := by
    apply Subtype.ext
    change (((min N N:ℕ):ℝ)/N) = 1
    rw [min_self,div_self (by positivity)]
  have ht₀ : (0:↥unitInterval) ≤ t := t.property.1
  have ht₁ : t ≤ (1:↥unitInterval) := t.property.2
  unfold g
  rw [he,boundary_zero,min_eq_left ht₁,min_eq_right ht₀,hf,sub_zero]

#print axioms restore_all
end
end KiwiLean.P5e.Pieces