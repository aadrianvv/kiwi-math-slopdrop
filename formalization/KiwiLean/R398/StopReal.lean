import KiwiLean.R398.StopCount

/-!
# Reduction to real moments and occupation

The complex-frequency drift and block count have disappeared. The
remaining hypotheses concern the clock and angles only, plus the
geometric terminal capture.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem Captures.mono {U : Set Site} {Z : Config → State} {ε δ δ' e e' : ℝ}
    (h : Captures U Z ε δ e) (le : δ ≤ δ') (err : e ≤ e') : Captures U Z ε δ' e' := by
  obtain ⟨E,m,small,ok⟩ := h
  refine ⟨E,m,small.trans err,?_⟩
  intro ω out
  rcases ok ω out with long|⟨a,p,t,f⟩
  · exact Or.inl long
  · exact Or.inr ⟨a,p,t,f.trans le⟩

structure RealTrace {U : Set Site} (T : Trace U) (ε K D c M b : ℝ) : Prop where
  bound : ∀ ω, (T.terminal ω).clock ≤ budget U
  tick : ∀ i : T.Index, (T.block i).Active →
    c * mesh ε ^ 2 * (T.block i).mass ≤ (T.block i).mean (dt (T.block i).start)
  moments : ∀ i : T.Index, (T.block i).Active → Moments (T.block i) ε K D
  occupation : (∑ i : T.Index, (T.block i).occupation ε) ≤ M * budget U
  capture : Captures U T.terminal ε (M * ε ^ (1/2:ℝ)) (M * ε ^ b)

def envelope (K D c M : ℝ) := max (1/c) (max M (driftK K D))

theorem RealTrace.controlled {U : Set Site} {T : Trace U} {ε K D c M b : ℝ}
    (H : RealTrace T ε K D c M b) (fin : U.Finite) (rp : 1 ≤ radius U)
    (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K) (tiny : 2*K*mesh ε ≤ ε)
    (cp : 0 < c) : Controlled T ε b (envelope K D c M) := by
  have bn := zero_lt_one.trans_le (budget_one rp)
  have f : 1/c ≤ envelope K D c M := le_max_left _ _
  have g : M ≤ envelope K D c M := (le_max_left _ _).trans (le_max_right _ _)
  have h : driftK K D ≤ envelope K D c M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(T.count fin cp H.bound H.tick).trans (mul_le_mul_of_nonneg_right f bn.le),
    H.occupation.trans (mul_le_mul_of_nonneg_right g bn.le),?_,
    H.capture.mono (mul_le_mul_of_nonneg_right g (by positivity))
      (mul_le_mul_of_nonneg_right g (by positivity))⟩
  intro i s line
  exact (T.complex_drift fin ep small kp tiny H.moments i s line).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      ((T.block i).price_nonneg ep))

def RealPower : Prop :=
  ∃ q b K D c M R₀ : ℝ, 0 < q ∧ 0 < b ∧ 1 ≤ K ∧ 0 < c ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ T : Trace U, RealTrace T (radius U ^ (-q)) K D c M b

theorem mesh_small {q K : ℝ} (qp : 0 < q) (kp : 1 ≤ K) :
    ∀ᶠ R : ℝ in atTop, 2*K*mesh (R^(-q)) ≤ R^(-q) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop qp).eventually (eventually_ge_atTop (2*K))] with R rp large
  have pos := zero_lt_one.trans_le rp
  have small : R^(-q) ≤ 1 := rpow_le_one_of_one_le_of_nonpos rp (by linarith)
  have h : 2*K*R^(-q) ≤ 1 := by
    rw [rpow_neg pos.le,← div_eq_mul_inv,div_le_one (by positivity)]
    exact large
  have p := zero_lt_one.trans_le kp
  unfold mesh
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) small
    (by decide : 2 ≤ 10)) (by positivity : 0 ≤ 2*K)).trans
      (by linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ R^(-q))])

theorem RealPower.history (H : RealPower) : HistoryPower := by
  obtain ⟨q,b,K,D,c,M,R₀,qp,bp,kp,cp,witness⟩ := H
  obtain ⟨S,hs⟩ := eventually_atTop.mp (mesh_small qp kp)
  have pos : 0 < envelope K D c M := lt_max_of_lt_left (by positivity)
  refine ⟨q,b,envelope K D c M,max R₀ (max 1 S),qp,bp,pos,?_⟩
  intro U dom large
  obtain ⟨start,rest⟩ := max_le_iff.mp large
  obtain ⟨rp,enough⟩ := max_le_iff.mp rest
  have p := zero_lt_one.trans_le rp
  obtain ⟨T,real⟩ := witness U dom start
  exact ⟨T,real.controlled dom.1 rp (by positivity)
    (rpow_le_one_of_one_le_of_nonpos rp (by linarith)) kp (hs _ enough) cp⟩

theorem RealPower.transform_power (H : RealPower) : ∃ c : ℝ, 0 < c ∧ TransformPower c :=
  H.history.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop
