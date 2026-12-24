import KiwiLean.R398.PeelCapture

/-!
# From fresh lattice tests to the Laplace transform

The active cells require binary quadrilateral scans with Cardy
accuracy and deterministic mark motion. The end cells require a
valid physical frontier and either a long clock or a small chance
that a white extension of the exposed boundary will reach the
specified subdisk in a chart of the current domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

structure FrontierTrace {U : Set Site} (T : Trace U) (ε K A M b : ℝ) : Prop where
  start : ∀ i : T.Index, (T.block i).Active →
    (T.block i).start.clock ≤ log (radius U)/2
  reveal : ∀ i : T.Index, (T.block i).Active → Revealed (T.block i) ε K A
  ends : ∀ i, (branch T i).Nonempty →
    Terminal U (branch T i) (T.state T.height i) ε (3*ε^(1/2:ℝ)) (M*ε^b)

def FrontierPower : Prop :=
  ∃ q b A M K₀ : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧ ∀ K : ℝ, K₀ ≤ K →
    ∃ R₀ : ℝ, ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, FrontierTrace T (radius U ^ (-q)) K A M b

theorem FrontierTrace.revealed {U : Set Site} {T : Trace U} {ε K A M b : ℝ}
    (h : FrontierTrace T ε K A M b) (fin : U.Finite) (ep : 0 < ε)
    (small : 3*ε^(1/2:ℝ) ≤ 1/2) (large : 6 ≤ M) :
    RevealTrace T ε K A M b := by
  have mp : 0 < M := by linarith
  refine ⟨h.start,h.reveal,?_⟩
  apply (capture T fin (by positivity) small (by positivity) h.ends).mono _ le_rfl
  rw [← mul_assoc,show (2:ℝ)*3=6 by norm_num]
  exact mul_le_mul_of_nonneg_right large (by positivity)

theorem thin {q : ℝ} (qp : 0 < q) :
    ∀ᶠ R : ℝ in atTop, 3 * (R^(-q))^(1/2:ℝ) ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop qp).eventually (eventually_ge_atTop (36:ℝ))] with R le large
  have pos := zero_lt_one.trans_le le
  have sq : ((R^(-q))^(1/2:ℝ))^2 = R^(-q) := by
    rw [← sqrt_eq_rpow,sq_sqrt (by positivity)]
  have scale : R^(-q) ≤ 1/36 := by
    rw [rpow_neg pos.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) large
  nlinarith only [sq,scale]

theorem FrontierPower.reveal (H : FrontierPower) : RevealPower := by
  obtain ⟨q,b,A,M,K₀,qp,bp,ap,mp,witness⟩ := H
  obtain ⟨N,hn⟩ := eventually_atTop.mp (thin qp)
  refine ⟨q,b,A,M,K₀,qp,bp,ap,?_⟩
  intro K large
  obtain ⟨R₀,start⟩ := witness K large
  refine ⟨max R₀ (max 1 N),?_⟩
  intro U dom big
  obtain ⟨r,big⟩ := max_le_iff.mp big
  obtain ⟨rp,enough⟩ := max_le_iff.mp big
  obtain ⟨T,front⟩ := start U dom r
  have p := zero_lt_one.trans_le rp
  exact ⟨T,front.revealed dom.1 (by positivity) (hn _ enough) mp⟩

theorem FrontierPower.transform_power (H : FrontierPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := H.reveal.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
