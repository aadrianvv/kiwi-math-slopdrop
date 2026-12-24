import KiwiLean.P6b.LocalScore
import KiwiLean.P6b.DeletionShift
import KiwiLean.P6b.DeleteFiber

/-! The selected logarithmic scores give the relative comparison for
the actual graph deletions. -/
namespace KiwiLean.P6b
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Real
open scoped Topology
noncomputable section

theorem GraphPoint.card_remaining (g : GraphPoint) (u : g.V) :
    Fintype.card (Remaining u) = g.n - 1 := by
  unfold Remaining GraphPoint.n
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

def GraphPoint.drop (g : GraphPoint) (u : g.V) (hn : 1 < g.n) : GraphPoint := by
  classical
  have hp : Nonempty (Remaining u) :=
    Fintype.card_pos_iff.mp (by rw [g.card_remaining]; omega)
  exact ⟨Remaining u,inferInstance,inferInstance,hp,dropVertex g.graph u,inferInstance⟩

theorem GraphPoint.drop_n (g : GraphPoint) (u : g.V) (hn : 1 < g.n) :
    (g.drop u hn).n = g.n - 1 := g.card_remaining u

theorem GraphPoint.drop_pos (g : GraphPoint) (u : g.V) (hn : 1 < g.n) :
    0 < (g.drop u hn).n := by rw [GraphPoint.drop_n]; omega

theorem GraphPoint.drop_volume (g : GraphPoint) (u : g.V) (hn : 1 < g.n) :
    g.vol ≤ (g.drop u hn).vol := gridVolume_dropVertex g.graph u

theorem GraphPoint.drop_density_close (g : GraphPoint) (u : g.V) (hn : 1 < g.n) :
    |(g.drop u hn).p - g.p| ≤ 2/(g.n:ℝ) := shift_one g.graph u

theorem GraphPoint.drop_two_density_close (g : GraphPoint) (u : g.V) (hn : 1 < g.n)
    (w : (g.drop u hn).V) (hw : 1 < (g.drop u hn).n) :
    |((g.drop u hn).drop w hw).p - g.p| ≤ 4/(g.n:ℝ) := shift_two g.graph u w

theorem GraphPoint.record_drop (g : GraphPoint) (u : g.V) (hn : 1 < g.n)
    {t : ℕ} {H : ℝ → ℝ} {e : ℝ}
    (h : DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) g 4 e) :
    (g.drop u hn).score t H ≤ g.score t H + e := by
  apply h
  · rw [GraphPoint.drop_n]; omega
  · rw [GraphPoint.drop_n]; omega
  · have hn' : 0 < (g.n:ℝ) := by positivity
    have H := mul_le_mul_of_nonneg_left (g.drop_density_close u hn)
      (Nat.cast_nonneg (α:=ℝ) (g.drop u hn).n)
    have hle : ((g.drop u hn).n : ℝ) ≤ g.n := by
      exact_mod_cast (show (g.drop u hn).n ≤ g.n by rw [GraphPoint.drop_n]; omega)
    exact H.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans (by field_simp; norm_num))

theorem GraphPoint.record_drop_two (g : GraphPoint) (u : g.V) (hn : 1 < g.n)
    (w : (g.drop u hn).V) (hw : 1 < (g.drop u hn).n)
    {t : ℕ} {H : ℝ → ℝ} {e : ℝ}
    (h : DeletionBound GraphPoint.n GraphPoint.p (GraphPoint.score t H) g 4 e) :
    ((g.drop u hn).drop w hw).score t H ≤ g.score t H + e := by
  apply h
  · rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega
  · rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega
  · have hn' : 0 < (g.n:ℝ) := by positivity
    have H := mul_le_mul_of_nonneg_left (g.drop_two_density_close u hn w hw)
      (Nat.cast_nonneg (α:=ℝ) ((g.drop u hn).drop w hw).n)
    have hle : (((g.drop u hn).drop w hw).n : ℝ) ≤ g.n := by
      exact_mod_cast (show ((g.drop u hn).drop w hw).n ≤ g.n by
        rw [GraphPoint.drop_n,GraphPoint.drop_n]; omega)
    exact H.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans (by field_simp; norm_num))

theorem GraphPoint.score_to_ratio {g g' : GraphPoint} {t : ℕ} {H : ℝ → ℝ} {e : ℝ}
    (hg : 0 < g.C t H) (hg' : 0 < g'.C t H) (hs : g'.score t H ≤ g.score t H + e) :
    g'.vol/g'.C t H ≤ Real.exp e * (g.vol/g.C t H) := by
  have hh := Real.exp_le_exp.mpr hs
  unfold GraphPoint.score at hh
  rw [Real.exp_add,Real.exp_log (div_pos g'.vol_pos hg'),
    Real.exp_log (div_pos g.vol_pos hg),mul_comm] at hh
  exact hh

#print axioms GraphPoint.record_drop
#print axioms GraphPoint.record_drop_two
#print axioms GraphPoint.score_to_ratio
end
end KiwiLean.P6b
