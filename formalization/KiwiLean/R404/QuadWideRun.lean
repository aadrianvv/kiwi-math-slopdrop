import KiwiLean.R404.QuadSelection
import KiwiLean.R404.QuadFourLimit

/-! Convergence for arbitrary moving near-full boundary runs
with limiting endpoint heights. The same tolerance works
simultaneously for all four endpoints. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def Near (w : Bool) (δ : ℝ) (l h : ℕ → ℤ) := ∀ᶠ n in atTop,
  Run w n (l n) (h n) ∧ |((l n-1+rise w:ℤ):ℝ)+n| ≤ δ*n ∧
  |((h n+rise w:ℤ):ℝ)-n| ≤ δ*n

theorem full : ∃ δ > (0:ℝ), ∀ {l h u v : ℕ → ℤ}, Height true l h → Height false u v →
    Near true δ l h → Near false δ u v →
    ∃ p, Tendsto (fun n => (siteLaw critical).real
      (crossing n (l n) (h n) (u n) (v n))) atTop (𝓝 p) := by
  obtain ⟨δ,dp,est⟩ := close_runs
  refine ⟨δ,dp,?_⟩
  intro l h u v a b left right
  choose D z eq marks using fun n => select n (l n) (h n) (u n) (v n)
  have good := (left.and right).mono fun n p =>
    And.intro p.1.1 (And.intro p.2.1 (marks n p.1.1 p.2.1))
  have gap : ∀ᶠ n in atTop, Gap (z n) (5/4) := by
    have fine := mesh_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))
    filter_upwards [left,right,fine,est] with n i j tiny ok
    have m := marks n i.1 j.1
    have distinct (x y : ℝ) (lo : 0 ≤ x) (hi : y < 2*π) (lt : x < y) :
        (D n).edge x ≠ (D n).edge y := fun e => lt.ne ((D n).edge_inj
      (a:=0) (b:=y) (by linarith) ⟨lo,lt.le⟩ ⟨lo.trans lt.le,le_rfl⟩ e)
    exact separation (eq n) tiny.le m
      (ok _ _ _ i.1 i.2.1 i.2.2 _ m.a _ m.b
        (distinct _ _ le_rfl (m.next.trans (m.last.trans m.endpt)) m.start))
      (ok _ _ _ j.1 j.2.1 j.2.2 _ m.c _ m.d
        (distinct _ _ (m.start.trans m.next).le m.endpt m.last))
  obtain ⟨t,spaced,lim⟩ := order_limit eq a b good gap
  refine ⟨Phi t,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  obtain ⟨R,d,dpos,price⟩ := spaced.uniform ep
  filter_upwards [radius_big.eventually (eventually_ge_atTop R),
    Metric.tendsto_nhds.mp lim d dpos,good] with n big close m
  rw [← realize m.1 m.2.1 m.2.2,Real.dist_eq]
  exact price (domain n) (D n) big _ close

#print axioms full
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
