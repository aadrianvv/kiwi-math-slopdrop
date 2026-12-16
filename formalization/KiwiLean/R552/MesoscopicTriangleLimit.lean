import KiwiLean.R552.MesoscopicEnergy

/-! # Triangle density consequence of the mesoscopic local energy -/

set_option autoImplicit false

open Set Filter
open scoped BigOperators Topology Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem orderedTriangle_density_le_energy {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/d ≤ 1/4) (hm : x*τ^2 = d) :
    orderedFreeTriangles G ∅/(d:ℝ)^3 ≤ 8*(gibbsMean G x (degreeTriangleObservable G)/τ^3) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hscale := vacancy_scale_from_tau hdR hm
  have hTri := gibbsMean_orderedFreeTriangles_ge G hreg hd hx hxU (div_pos hτ hdR) hτU hscale
  have hPos : 0 ≤ gibbsMean G x (freeDegreeSquare G) := by
    refine gibbsMean_nonneg G hx.le (fun M => ?_)
    unfold freeDegreeSquare freeEdgeSum
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => sq_nonneg _)
  have he : gibbsMean G x (orderedFreeTriangles G) ≤ gibbsMean G x (degreeTriangleObservable G) := by
    unfold degreeTriangleObservable
    rw [gibbsMean_add]
    linarith only [hPos]
  have hB := hTri.trans he
  have hT := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 8/τ^3)
  convert hT using 1 <;> field_simp [hdR.ne',hτ.ne']
  norm_num

variable {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (H : ∀ n : ℕ, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]

theorem tendsto_orderedTriangle_density_of_energy (d : ℕ → ℕ) {τ x : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hScale : ∀ᶠ n in atTop, 0 < τ n ∧ τ n/(d n:ℝ) ≤ 1/4 ∧
      0 < x n ∧ x n ≤ 1/24 ∧ x n*(τ n)^2 = (d n:ℝ))
    (hE : Tendsto (fun n => gibbsMean (H n) (x n) (degreeTriangleObservable (H n))/(τ n)^3)
      atTop (𝓝 0)) :
    Tendsto (fun n => orderedFreeTriangles (H n) ∅/(d n:ℝ)^3) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n => 8*(gibbsMean (H n) (x n) (degreeTriangleObservable (H n))/(τ n)^3))
    (Eventually.of_forall fun n => ?_) ?_ ?_
  · unfold orderedFreeTriangles
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun w _ => by split <;> norm_num
  · filter_upwards [hd,hreg,hScale] with n hn hR hS
    exact orderedTriangle_density_le_energy (H n) hn hR hS.2.2.1 hS.2.2.2.1 hS.1 hS.2.1 hS.2.2.2.2
  · simpa only [mul_zero] using hE.const_mul 8

#print axioms tendsto_orderedTriangle_density_of_energy

end KiwiLean.R552
