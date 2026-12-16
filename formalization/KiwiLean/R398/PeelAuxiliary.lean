import KiwiLean.R398.PeelExit

/-!
# Transporting each triple of auxiliary marks

These lifts have the same orientation as the tip, so their final
absolute angles in the initial chart are the new offsets plus w.
The sup-norm cubic error follows uniformly from (6).
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

def Central (p : Triple) : Prop := ∀ i, 1 ≤ distEnd (p i)

theorem regular_central : Central Cardy.regular := by
  intro i
  fin_cases i <;> simp [Cardy.regular,distEnd] <;> constructor <;> linarith [two_le_pi]

theorem skew_central : Central skew := by
  intro i
  fin_cases i <;> simp [skew,distEnd] <;> constructor <;> linarith [two_le_pi]

theorem auxiliary {z y p : Triple} {u w t A : ℝ} (up : 0 < u) (tiny : u ≤ 1/100)
    (time : t ≤ 2*u^2) (large : 3072 ≤ A) (central : Central p) (near : ‖z-p‖ ≤ 1/2)
    (marks : ∀ i, Transport u (z i) (y i+w) t) :
    Move z y w t u A := by
  have ap : 0 < A := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A*u^3)).mpr
  intro i
  have close : |z i - p i| ≤ 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z-p) i).trans near
  have sep := half_dist (central i) close
  have move := ((marks i).far up (by linarith : 32*u ≤ 1/2) sep time).2
  rw [Real.norm_eq_abs,show (y - shift z w - t • field z) i =
    y i + w - z i - kernel (z i)*t by
      simp [shift,field,kernel];ring]
  linarith only [move,mul_le_mul_of_nonneg_left time up.le,
    mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ u^3)]

structure Marked {Q : Quad} (S : Scan Q) (p : Triple) (u C : ℝ)
    (w t : Config → ℝ) : Prop where
  close : ‖Q.offsets-p‖ ≤ C*u^3
  start : |Q.prob-Phi Q.offsets| ≤ C*u^3
  marks : ∀ ω i, Transport u (Q.offsets i) ((S.final ω).offsets i + w ω) (t ω)
  last : ∀ ω, |(S.final ω).prob - Phi (S.final ω).offsets| ≤ C*u^3

theorem Marked.tested {Q : Quad} {S : Scan Q} {p : Triple} {u A C : ℝ}
    {w t : Config → ℝ} (h : Marked S p u C w t) (central : Central p)
    (up : 0 < u) (tiny : u ≤ 1/100) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*u^3 ≤ 1/2) (exit : ∀ ω, Exit u (w ω) (t ω)) :
    Tested S p u A w t := by
  have le := mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ u^3)
  exact ⟨h.close.trans le,h.start.trans le,fun ω =>
    auxiliary up tiny (exit ω).bounds.2 large central (h.close.trans small) (h.marks ω),
    fun ω => (h.last ω).trans le⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
