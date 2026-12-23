import KiwiLean.R404.Dec23SinglePrefixPrice
import KiwiLean.R404.Dec23RawGridArmPower
/-! Honest anchored bulk use: the initial four-arm estimate is needed
only from one predetermined microscopic inner radius. No r-dependent
four-arm constants or uniform critical quasi-multiplicativity are
needed to retain the local, exact 5/4 exponent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal ArmScaleCost
open scoped ENNReal Classical BigOperators

theorem anchored_phase_to_grid {p:Icc (0:ℝ) 1}(k:ℕ) (x:Site){K e:ℝ}(K1:1≤K) (e0:0≤e)
    (a N:ℕ) (a2:2≤a)
    (raw:∀t:ℕ,a≤t→t<geomGrid a N→phaseCost p k x a t≤K*((a:ℝ)/t)^e):
    ∀j≤N,(siteLaw p).real (phaseRun k x (geomGrid a) 0 j)≤(K*2^e)*(((2:ℝ)^e)⁻¹)^j:=by
  let H(s t:ℕ):Set Config:=if s=a then phaseEvent k x s t else ∅
  have K0:=zero_le_one.trans K1
  have all:RunPower p N (simpleRun H a) (K*(2:ℝ)^e) (((2:ℝ)^e)⁻¹):=by
    apply raw_power_to_grid H K1 e0 a N a2
    intro s t _ st tN
    by_cases q:s=a
    · subst s;simpa only [H,ite_eq_left rfl] using raw t st tN
    · simp only [H,ite_eq_right q,measureReal_empty]
      exact mul_nonneg K0 (Real.rpow_nonneg (by positivity) _)
  intro j jN
  simpa [phaseRun,simpleRun,H,geomGrid] using all 0 j (Nat.zero_le _) jN

theorem anchored_local_pivot_price {c:Site}{r T k N m:ℕ}(v:Board c T) (R:ℕ→ℕ)
    (budget:k≤m+2) (up:StrictMono R) (r0:3≤R 0)
    (room:boxAround v.val (R N)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (apart:Disjoint (boxAround v.val (R N)) (boxAround c r∪{y|latticeDist c y=T}))
    (p:Icc (0:ℝ) 1){K A b θ ρ:ℝ}(K0:0≤K) (A0:0≤A) (b0:0≤b) (bθ:b<θ) (θρ:θ<ρ)
    (four:∀j≤N,(siteLaw p).real (phaseRun 2 v.val R 0 j)≤K*ρ^j) (six:RunPower p N (phaseRun 4 v.val R) A b):
    (siteLaw p).real (shellTimeFlag k c r T v.val)≤(K+K*suffixBudget A (θ-b) m/(ρ-θ))*ρ^N:=by
  have inc:=compressed_actual_flag (m:=m+1) v R budget up r0 room apart
  have bound:=single_prefix_run_power (nested_run_board v.val up.monotone) p N _ _
      (phase_reads_grid 2 v.val R) (phase_reads_grid 4 v.val R) K0 A0 b0 bθ θρ 0
      (fun j _ jN=>by simpa only [Nat.sub_zero] using four j jN) six m N (Nat.zero_le _) le_rfl
  exact (measureReal_mono inc (measure_ne_top _ _)).trans (by simpa only [Nat.sub_zero] using bound)

#print axioms anchored_phase_to_grid
#print axioms anchored_local_pivot_price
end KiwiLean.R404.Triangular.ArmMenger