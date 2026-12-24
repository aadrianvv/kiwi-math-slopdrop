import KiwiLean.R552.BoundedDefect
import KiwiLean.R552.OptimumGap
import KiwiLean.R552.MesoscopicTrace
import KiwiLean.R552.MesoscopicEnergy

/-!
# The fixed positive end-window reduction, ABSOLUTE §§1–4

For fixed q,s with q nonzero and degree going to infinity, a coefficient
at least as large as the reference forces vanishing discrepancy at qd.
In particular no near-block hypothesis, vacancy law, discrepancy bound,
or free-graph estimate is supplied by the caller. The final conversion
of vanishing discrepancy to a strict inequality for non-block graphs is
the separate high-activity argument of LINEAR §§3–5.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552

theorem fixed_window_discrepancy {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] {q s : ℕ} [NeZero q] {d : ℕ → ℕ}
    (H : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ n, Fintype.card (W n) = 2*q*d n)
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (H n) (q*d n-s)) :
    Tendsto (fun n => logDiscrepancy (H n) q (d n) (q*(d n : ℝ))) atTop (𝓝 0) := by
  have hb := fixed_defect_bounded H hd (Eventually.of_forall hord) hv
  obtain ⟨τ,x,ht,he⟩ := exists_vanishing_mesoscopic_energy H (NeZero.pos q) d hd hreg hord hb
  have hw := Switch.trace_from_energy H hd hreg (Eventually.of_forall hord) ht he
  exact fixed_defect_gap_of_ratio H hd hreg hord hw hv

#print axioms fixed_window_discrepancy
end KiwiLean.R552
