import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! # R405: Montel with no boundary escape for the hyperbolic lift

A compactly pinned sequence of holomorphic maps into the unit disk has an
interior-valued limit on a uniform neighborhood of the pin. We prove exactly
the local statement needed to contradict a Julia point, by Schwarz and
Arzelà–Ascoli. No global maximum-principle or assumed normality of lifts. -/

namespace KiwiLean.R405
open Set Filter Topology Metric BoundedContinuousFunction
open scoped NNReal

theorem schwarz_disk_lipschitz {F : ℂ → ℂ} {c : ℂ} {R d : ℝ} (hR : 0<R)
    (hd : d≤R/8) (hF : DifferentiableOn ℂ F (ball c R))
    (hbound : ∀ z ∈ ball c R, ‖F z‖≤1) {x y : ℂ}
    (hx : x∈closedBall c d) (hy : y∈closedBall c d) :
    dist (F x) (F y) ≤ (4/R)*dist x y := by
  have bx := mem_closedBall.mp hx
  have by' := mem_closedBall.mp hy
  have incl : ball y (R/2) ⊆ ball c R := by
    intro w hw
    have := mem_ball.mp hw
    exact mem_ball.mpr (by linarith [dist_triangle w y c])
  have hyR : y∈ball c R := mem_ball.mpr (by linarith)
  have hxy : x∈ball y (R/2) := mem_ball.mpr (by linarith [dist_triangle_right x y c])
  have hmap : MapsTo F (ball y (R/2)) (closedBall (F y) 2) := by
    intro w hw
    exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
      (by linarith [hbound _ (incl hw),hbound _ hyR]))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hF.mono incl) hmap hxy
  convert h using 2; ring

/-- Uniform convergence on a fixed closed disk together with a strict interior
bound means that later composition with the covering projection is legitimate. -/
theorem pinned_holomorphic_disk_subsequence (F : ℕ → ℂ → ℂ) {c : ℂ} {R ρ : ℝ}
    (hR : 0<R) (hρ : ρ<1)
    (hdiff : ∀ n, DifferentiableOn ℂ (F n) (ball c R))
    (hbound : ∀ n z, z∈ball c R → ‖F n z‖≤1)
    (hbase : ∀ n, ‖F n c‖≤ρ) :
    ∃ d : ℝ, d=R*(1-ρ)/8 ∧ 0<d ∧ d<R ∧ ∃ (g : ℂ→ℂ) (φ : ℕ→ℕ), StrictMono φ ∧
      TendstoUniformlyOn (fun n => F (φ n)) g atTop (closedBall c d) ∧
      DifferentiableOn ℂ g (ball c d) ∧
      (∀ n z, z∈closedBall c d → ‖F n z‖≤(1+ρ)/2) ∧
      (∀ z∈closedBall c d, ‖g z‖≤(1+ρ)/2) := by
  classical
  have hρ0 := (norm_nonneg _).trans (hbase 0)
  let d := R*(1-ρ)/8
  have hd : 0<d := by dsimp [d]; positivity
  have hd8 : d≤R/8 := by dsimp [d]; nlinarith [mul_nonneg hR.le hρ0]
  have hdR : d<R := by linarith
  let B := closedBall c d
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hBR : B ⊆ ball c R := fun z hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hdR)
  let W (n : ℕ) : B →ᵇ ℂ := mkOfCompact ⟨fun z => F n z,
    continuousOn_iff_continuous_domRestrict.mp ((hdiff n).continuousOn.mono hBR)⟩
  let L : ℝ≥0 := ⟨4/R,by positivity⟩
  have hW : ∀ n, LipschitzWith L (W n) := by
    intro n
    exact LipschitzWith.of_dist_le_mul fun x y =>
      schwarz_disk_lipschitz hR hd8 (hdiff n) (hbound n) x.2 y.2
  have hWb (n : ℕ) (z : B) : ‖W n z‖≤(1+ρ)/2 := by
    have h := schwarz_disk_lipschitz hR hd8 (hdiff n) (hbound n) z.2
      (mem_closedBall_self hd.le)
    have hsc : 4/R * d = (1-ρ)/2 := by dsimp [d]; field_simp; ring
    have hc : dist (F n z) (F n c) ≤ (1-ρ)/2 := h.trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall.mp z.2) (by positivity)).trans_eq hsc)
    change ‖F n z‖≤_
    have ht := dist_triangle (F n z) (F n c) (0:ℂ)
    simp only [dist_zero_right] at ht
    linarith [hbase n]
  have equ : Equicontinuous ((↑) : range W → B → ℂ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    rintro ⟨_,⟨n,rfl⟩⟩; exact hW n
  have hc := arzela_ascoli (closedBall (0:ℂ) ((1+ρ)/2)) (isCompact_closedBall _ _) (range W)
    (fun f z hf => by obtain ⟨n,rfl⟩ := hf; exact mem_closedBall_zero_iff.mpr (hWb n z)) equ
  obtain ⟨p,_,φ,hφ,hp⟩ := hc.tendsto_subseq (x:=W) (fun n => subset_closure (mem_range_self n))
  let g (z : ℂ) := if hz : z∈B then p ⟨z,hz⟩ else 0
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hp
  have hu' : TendstoUniformlyOn (fun n => F (φ n)) g atTop B := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn
    intro z hz
    have H := hn (⟨z,hz⟩ : B)
    change dist (p ⟨z,hz⟩) (F (φ n) z) < ε at H
    dsimp only [g]
    rw [dite_eq_left hz]
    exact H
  have hdiff' := (hu'.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun n => (hdiff (φ n)).mono (ball_subset_ball hdR.le)) isOpen_ball
  refine ⟨d,rfl,hd,hdR,g,φ,hφ,hu',hdiff',fun n z hz => hWb n ⟨z,hz⟩,?_⟩
  intro z hz
  exact le_of_tendsto (hu'.tendsto_at hz).norm
    (.of_forall fun n => hWb (φ n) ⟨z,hz⟩)

#print axioms pinned_holomorphic_disk_subsequence
end KiwiLean.R405