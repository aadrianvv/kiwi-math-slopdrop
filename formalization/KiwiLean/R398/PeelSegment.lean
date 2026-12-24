import KiwiLean.R398.PeelAuxiliary

/-!
# A block checked solely by mark lifts and the exit rule

The hypotheses no longer depend on an occupation width K. Once a
geometric segment is given the layer may be chosen after the Cardy
constants, as needed in the occupation argument.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure Segment {ι : Type} (X : ι → Frame) (i : ι) (ε C : ℝ) where
  Q : Quad
  R : Quad
  sameQ : Q.sites = (X i).sites
  sameR : R.sites = (X i).sites
  tree : Tree X (X i).sites (X i).white Q R
  step : tree.queries
  gap : ε ≤ 2*π-(X i).state.angle
  exit : ∀ ω, Exit (mesh ε) (tree.result ω).2
    (dt (X i).state (X (tree.result ω).1).state)
  other : ∀ ω, Transport (mesh ε) (X i).state.angle
    ((X (tree.result ω).1).state.angle - (tree.result ω).2)
    (dt (X i).state (X (tree.result ω).1).state)
  reg : Marked tree.first Cardy.regular (mesh ε) C (fun ω => (tree.result ω).2)
    (fun ω => dt (X i).state (X (tree.result ω).1).state)
  sk : Marked tree.second skew (mesh ε) C (fun ω => (tree.result ω).2)
    (fun ω => dt (X i).state (X (tree.result ω).1).state)

def Segment.round {ι : Type} {X : ι → Frame} {i : ι} {ε C K A : ℝ}
    (s : Segment X i ε C) (size : Layer ε K A) (large : 3072 ≤ A) (bound : C ≤ A)
    (small : C*mesh ε^3 ≤ 1/2) : Round X i ε K A where
  Q := s.Q
  R := s.R
  sameQ := s.sameQ
  sameR := s.sameR
  tree := s.tree
  step := s.step
  gap := s.gap
  kinetic ω := kinetic size s.gap (s.exit ω) (s.other ω)
  reg := s.reg.tested regular_central (mesh_pos size.positive) size.tiny large bound small s.exit
  sk := s.sk.tested skew_central (mesh_pos size.positive) size.tiny large bound small s.exit

theorem layer_eventually {q K C A : ℝ} (qp : 0 < q) (large : 36 ≤ K) (cp : 0 ≤ C)
    (bound : 3072 ≤ A) :
    ∀ᶠ R : ℝ in atTop, Layer (R^(-q)) K A ∧ C * mesh (R^(-q))^3 ≤ 1/2 := by
  have pos : 0 < C+1 := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop qp).eventually (eventually_ge_atTop 3),
    mesh_small qp (by linarith : 1 ≤ K),fine_mesh qp (by norm_num : (0:ℝ) < 1/100),
    fine_mesh qp (by positivity : 0 < 1/(2*(C+1)))] with R rp ep thin tiny size
  have p := zero_lt_one.trans_le rp
  have small : R^(-q) ≤ 1/3 := by
    rw [rpow_neg p.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ep
  have up := mesh_pos (by positivity : 0 < R^(-q))
  refine ⟨⟨by positivity,small,tiny,thin,large,by linarith⟩,?_⟩
  have m := pow_le_of_le_one up.le (tiny.trans (by norm_num)) (by decide : (3:ℕ) ≠ 0)
  rw [le_div_iff₀ (by positivity)] at size
  linarith only [mul_le_mul_of_nonneg_left m cp,up,size]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
