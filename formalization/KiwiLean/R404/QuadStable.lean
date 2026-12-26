import KiwiLean.R404.QuadMatch

/-! Convergence of normalized coordinates and their angular
differences when matched physical marks stay separated. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : ℕ → Set Site} {z : ℕ → ℂ}

def Stable (V : ℕ → Set Site) (z : ℕ → ℂ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ m : ℝ, 0 < m → ∃ k : ℕ,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≥ n, Match (V n) (V j) (z n) (z j) B m δ k

theorem Stable.limit (h : Stable V z) (D : ∀ n, DiskMap (V n)) :
    ∃ a : ℂ, Tendsto (fun n => (D n).project (z n)) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε ep
  obtain ⟨B,bp,good⟩ := h
  obtain ⟨m,mp,sm⟩ := fence_small B _ (half_pos ep)
  obtain ⟨k,go⟩ := good m mp
  let δ := ε/4*(1/2)^k
  obtain ⟨n,ok⟩ := (go δ (by unfold δ;positivity)).exists
  refine ⟨n,?_⟩
  intro j hj
  rw [dist_comm]
  apply ((ok j hj).compare (D n) (D j) bp mp).trans_le
  have eq : 2*δ/(1/2)^k = ε/2 := by unfold δ;field_simp;ring
  rw [eq]
  linarith

theorem angular_limit {a : ℕ → ℝ} (D : ∀ n, Pointed (V n))
    (base : Stable V (fun n => (D n).edge 0)) (target : Stable V (fun n => (D n).edge (a n))) :
    ∃ d : ℂ, Tendsto (fun n => direction (a n)) atTop (𝓝 d) := by
  obtain ⟨p,hp⟩ := base.limit fun n => (D n).toDiskMap
  obtain ⟨q,hq⟩ := target.limit fun n => (D n).toDiskMap
  have unit : ‖p‖ = 1 := tendsto_nhds_unique hp.norm (tendsto_const_nhds.congr fun n => by
    rw [Pointed.edge_project,norm_mul,(D n).unit,Boundary.unit,mul_one])
  refine ⟨_,((hp.inv₀ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))).mul hq).congr ?_⟩
  intro n
  rw [Pointed.edge_project,at_zero,mul_one]
  exact (D n).relative_edge (a n)

#print axioms angular_limit

end
end KiwiLean.R404.Triangular.QuadLimit
