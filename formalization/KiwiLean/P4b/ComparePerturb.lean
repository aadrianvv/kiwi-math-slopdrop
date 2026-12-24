import KiwiLean.P4b.Slepian
import KiwiLean.P4b.PerturbOrthant
import KiwiLean.P4b.GaussianGrid

/-! The finite-grid transfer behind (7)–(9). Repeated times are allowed. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real

variable {ι : Type*} [Fintype ι] {A B S : ι → ι → ℝ} {μ ν ρ : Measure (ι → ℝ)}

theorem compare_perturb (h : Centered μ A) (g : Centered ν B) (k : Centered ρ S)
    (hd : ∀ i, A i i = 1) (gd : ∀ i, B i i = 1) (kd : ∀ i, S i i = 1)
    (hs : ∀ i j, 0 ≤ B i j) {C ε : ℝ} (hC : 0 < C)
    (hE : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      (∑ i, ∑ j, w i * w j * S i j) ≤ C * ∑ i, ∑ j, w i * w j * B i j)
    (he : 0 < ε) (he' : ε < 1 / 2)
    (hcomp : ∀ i j, A i j ≤ (1-ε)*B i j + ε*S i j) :
    Orthant id μ 0 ≤ Orthant id ν 0 ^ (1-4*C*ε) := by
  have hm := g.mix k (√(1-ε)) (√ε)
  simp only [sq_sqrt he.le,sq_sqrt (show 0 ≤ 1-ε by linarith)] at hm
  have hd' (i : ι) : A i i = (1-ε)*B i i + ε*S i i := by
    rw [hd,gd,kd]
    ring
  have hc := slepian h hm hd' hcomp
  rw [← orthant_law (g.mix_law k (√(1-ε)) (√ε)).aemeasurable] at hc
  exact hc.trans (perturb_orthant g k gd hs hC hE he he')

#print axioms compare_perturb
end KiwiLean.P4b.Gauss
