import KiwiLean.P4b.QuarterContacts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Disjoint open slope intervals for distinct central integer contacts. -/
namespace KiwiLean.P4b.Quarter
open Real Set MeasureTheory
noncomputable section

variable {N i j : ℕ} {B I : ℝ → ℝ} {M : ℝ}

private lemma separated (hi : i ∈ sites N) (hj : j ∈ sites N)
    (h : i < j) (si : success B I N i) (sj : success B I N j) :
    B j + 1 ≤ B i - 1 := by
  rw [sites,Finset.mem_Icc] at hi hj
  have ha := si.2 (j-i) (by omega) (by omega)
  have hb := sj.1 (j-i) (by omega) (by omega)
  unfold forth at ha
  unfold back at hb
  rw [Nat.cast_sub h.le,show (i:ℝ)+(j-i) = j by ring] at ha
  rw [Nat.cast_sub h.le,sub_sub_cancel] at hb
  have hd : (0:ℝ) < j-i := sub_pos.mpr (by exact_mod_cast h)
  exact le_of_mul_le_mul_left (by linarith only [ha,hb]) hd

/-- Count integer contacts whose derivative lies in a fixed bounded range. -/
theorem integer_bound (hM : 0 ≤ M) (s : Finset ℕ) (hs : s ⊆ sites N)
    (hc : ∀ i ∈ s, success B I N i ∧ |B i| ≤ M) :
    (s.card:ℝ) ≤ M+1 := by
  let f (i : ℕ) := Ioo (B i-1) (B i+1)
  have hd : PairwiseDisjoint (↑s) f := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (separated (hs hi) (hs hj) h (hc i hi).1 (hc j hj).1).not_gt (hxi.1.trans hxj.2)
    exact (separated (hs hj) (hs hi) h (hc j hj).1 (hc i hi).1).not_gt (hxj.1.trans hxi.2)
  have he : (⋃ i ∈ s, f i) ⊆ Icc (-M-1) (M+1) := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp hx
    have hh := abs_le.mp (hc i hi).2
    exact ⟨le_trans (by linarith) hx'.1.le,hx'.2.le.trans (by linarith)⟩
  have hv := measureReal_mono (μ := volume) he (by simp [Real.volume_Icc])
  have hf (i : ℕ) : volume.real (f i) = 2 := by
    unfold f
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ measurableSet_Ioo)
    (fun _ _ ↦ by simp [f,Real.volume_Ioo]), Real.volume_real_Icc_of_le (by linarith)] at hv
  simp only [hf,Finset.sum_const,nsmul_eq_mul] at hv
  linarith

#print axioms integer_bound
end
end KiwiLean.P4b.Quarter
