import KiwiLean.R404.Dec23JointBulkWallPrice
import KiwiLean.R404.Dec23SinglePrefixPrice
/-! Multiplicative inner/edge factors: the same pivot must pass its
bulk-depth test and the wall-scale test outside it. Each test is covered
by actual independent original-site cylinders; sharing a cut set does
not cause any extra combinatorial factor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal RectPivotal GPSLocal ArmScaleCost
open scoped ENNReal Classical BigOperators

theorem anchored_local_pivot_witness {c:Site}{r T k N M m:ℕ}(v:Board c T) (R S:ℕ→ℕ)
    (budget:k≤m+2) (rp:0<r) (rT:r≤T) (up:StrictMono R) (upS:StrictMono S) (r0:3≤R 0) (s0:3≤S 0) (gap:R N≤S 0)
    (room:0<N→boxAround v.val (R N)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (apart:0<N→Disjoint (boxAround v.val (R N)) (boxAround c r∪{y|latticeDist c y=T}))
    (ports:0<M→Disjoint (boxAround v.val (S M)) (innerPort c r))
    (far:0<M→Disjoint (boxAround v.val (S M)) (boxAround c r) ∨ Disjoint (boxAround v.val (S M)) {y|latticeDist c y=T})
    (p:Icc (0:ℝ) 1){K A B b θ ρ d η:ℝ}(K0:0≤K) (A0:0≤A) (B0:0≤B) (b0:0≤b) (bθ:b<θ) (θρ:θ<ρ) (d0:0≤d) (dη:d<η)
    (four:∀j≤N,(siteLaw p).real (phaseRun 2 v.val R 0 j)≤K*ρ^j) (six:RunPower p N (phaseRun 4 v.val R) A b)
    (three:RunPower p M (threeRun v.val S) B d):
    ∃L:Set Config, shellTimeFlag k c r T v.val⊆L ∧ ReadsSites (boxAround v.val (S M)) L ∧ (siteLaw p).real L≤
      ((K+K*suffixBudget A (θ-b) m/(ρ-θ))*ρ^N) * (suffixBudget B (η-d) (m+1)*η^M):=by
  let I:=compressed (phaseRun 2 v.val R) (phaseRun 4 v.val R) (m+1) 0 N
  let O:=compressed (threeRun v.val S) (threeRun v.val S) (m+1) 0 M
  have ig:shellTimeFlag k c r T v.val⊆I:=by
    by_cases h:0<N
    · exact compressed_actual_flag (m:=m+1) v R budget up r0 (room h) (apart h)
    · have eq:N=0:=by omega
      intro w _
      exact Or.inl (by simp only [eq,phaseRun,ite_eq_left rfl,mem_univ])
  have og:shellTimeFlag k c r T v.val⊆O:=by
    by_cases h:0<M
    · exact compressed_edge_flag (m:=m+1) v S budget rp rT upS s0 (ports h) (far h)
    · have eq:M=0:=by omega
      intro w _
      exact Or.inl (by simp only [eq,threeRun,ite_eq_left rfl,mem_univ])
  have inc:shellTimeFlag k c r T v.val⊆I∩O:=fun _ w=>⟨ig w,og w⟩
  have iread:=compressed_reads (nested_run_board v.val up.monotone) (m+1) _ _ (phase_reads_grid 2 v.val R) (phase_reads_grid 4 v.val R) 0 N (Nat.zero_le _)
  have oread:=compressed_reads (nested_run_board v.val upS.monotone) (m+1) _ _ (three_reads_grid v.val S) (three_reads_grid v.val S) 0 M (Nat.zero_le _)
  have ir:=single_prefix_run_power (nested_run_board v.val up.monotone) p N _ _
      (phase_reads_grid 2 v.val R) (phase_reads_grid 4 v.val R) K0 A0 b0 bθ θρ 0
      (fun j _ jN=>by simpa only [Nat.sub_zero] using four j jN) six m N (Nat.zero_le _) le_rfl
  have orr:=pure_run_power (nested_run_board v.val upS.monotone) p M _ (three_reads_grid v.val S)
      B0 d0 dη three (m+1) 0 M (Nat.zero_le _) le_rfl
  have split:(siteLaw p).real (I∩O)=(siteLaw p).real I*(siteLaw p).real O:=
    measureReal_inter_of_reads p ((nested_run_board v.val up.monotone).finite _ _)
      ((nested_run_board v.val upS.monotone).finite _ _) (two_grids_disjoint v.val R S N M gap) iread oread
  refine ⟨I∩O,inc,?_,?_⟩
  · intro w q agree
    exact and_congr (iread w q (fun y hy=>agree y ((show latticeDist v.val y≤R N-1 from hy.1).trans ((Nat.sub_le _ _).trans (gap.trans (upS.monotone (Nat.zero_le M)))))))
      (oread w q (fun y hy=>agree y ((show latticeDist v.val y≤S M-1 from hy.1).trans (Nat.sub_le _ _))))
  · simpa only [Nat.sub_zero] using split.trans_le (mul_le_mul ir orr measureReal_nonneg (measureReal_nonneg.trans ir))

#print axioms anchored_local_pivot_witness
end KiwiLean.R404.Triangular.ArmMenger