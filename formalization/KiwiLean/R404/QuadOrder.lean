import KiwiLean.R404.QuadMarks

/-! Arc endpoints may initially be supplied without an
orientation. Convergence of both physical labels and a uniform
short-arc bound force the order to stabilize. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate

def minor := direction '' Icc (5/4) (2*π-15/4)

theorem minor_closed : IsClosed minor :=
  (isCompact_Icc.image (continuous_circleMap 0 1)).isClosed

theorem minor_one {x y : ℂ} (h : conj x*y ∈ minor) : conj y*x ∉ minor := by
  obtain ⟨s,hs,a⟩ := h
  rintro ⟨t,ht,b⟩
  have eq : direction s = direction (-t) := by
    have e : direction (-t) = conj (direction t) := by
      rw [formula,formula,← Complex.exp_conj]
      simp
    rw [e,a,b,map_mul,starRingEnd_self_apply,mul_comm]
  have low : 0 < s+t := by linarith only [hs.1,ht.1]
  have high : s+t < 2*π := by linarith only [hs.2,ht.2,Real.pi_lt_d2]
  have := turn_injective (by rw [abs_lt];constructor <;> linarith) eq
  linarith

theorem stable_order {X Y P Q : ℕ → ℂ} {x y : ℂ}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (labels : ∀ᶠ n in atTop, (P n = X n ∧ Q n = Y n) ∨ (P n = Y n ∧ Q n = X n))
    (short : ∀ᶠ n in atTop, conj (P n)*Q n ∈ minor) :
    ∃ p q, Tendsto P atTop (𝓝 p) ∧ Tendsto Q atTop (𝓝 q) := by
  have avoid {X Y : ℕ → ℂ} {x y : ℂ}
      (l : Tendsto X atTop (𝓝 x)) (r : Tendsto Y atTop (𝓝 y))
      (off : conj x*y ∉ minor) : ∀ᶠ n in atTop, conj (X n)*Y n ∉ minor :=
    (((continuous_star.tendsto x).comp l).mul r).eventually
      (minor_closed.isOpen_compl.mem_nhds off)
  by_cases a : conj x*y ∈ minor
  · have eq : ∀ᶠ n in atTop, P n = X n ∧ Q n = Y n := by
      filter_upwards [labels,short,avoid hy hx (minor_one a)] with n h i j
      exact h.resolve_right fun m => j (by rw [← m.1,← m.2];exact i)
    exact ⟨_,_,hx.congr' (eq.mono fun _ h => h.1.symm),hy.congr' (eq.mono fun _ h => h.2.symm)⟩
  have eq : ∀ᶠ n in atTop, P n = Y n ∧ Q n = X n := by
    filter_upwards [labels,short,avoid hx hy a] with n h i j
    exact h.resolve_left fun m => j (by rw [← m.1,← m.2];exact i)
  exact ⟨_,_,hy.congr' (eq.mono fun _ h => h.1.symm),hx.congr' (eq.mono fun _ h => h.2.symm)⟩

#print axioms stable_order

end
end KiwiLean.R404.Triangular.QuadLimit
