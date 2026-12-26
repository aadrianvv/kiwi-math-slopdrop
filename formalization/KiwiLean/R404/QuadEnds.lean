import KiwiLean.R404.QuadSquareOrder

/-! Translate convergence of the two physical endpoint
heights into convergence of the ordered arc coordinates. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate
namespace Square

theorem endpoints {w : Bool} {l h : ℕ → ℤ} {p q : ℕ → ℂ} {a b : ℝ}
    (low : Tendsto (fun n => (((l n-1+rise w:ℤ):ℝ)/lengthScale n)) atTop (𝓝 a))
    (high : Tendsto (fun n => (((h n+rise w:ℤ):ℝ)/lengthScale n)) atTop (𝓝 b))
    (fit : ∀ᶠ n in atTop, Run w n (l n) (h n))
    (s : ∀ᶠ n in atTop, p n ∈ Arc.joins (sites n) (column w n (l n) (h n)))
    (t : ∀ᶠ n in atTop, q n ∈ Arc.joins (sites n) (column w n (l n) (h n)))
    (ne : ∀ᶠ n in atTop, p n ≠ q n)
    (short : ∀ᶠ n in atTop, conj ((charts n).project (p n)) * (charts n).project (q n) ∈ minor) :
    ∃ u v, Tendsto (fun n => (charts n).project (p n)) atTop (𝓝 u) ∧
      Tendsto (fun n => (charts n).project (q n)) atTop (𝓝 v) := by
  let L n := triangle w n (l n-1)
  let H n := triangle w n (h n)
  let X n := if p n ∈ L n then p n else q n
  let Y n := if p n ∈ L n then q n else p n
  have data : ∀ᶠ n in atTop, X n ∈ L n ∩ inside n ∧ Y n ∈ H n ∩ inside n := by
    filter_upwards [fit,s,t,ne] with n ok sp tq diff
    have ip : p n ∈ inside n := frontier_subset_closure sp.1
    have iq : q n ∈ inside n := frontier_subset_closure tq.1
    unfold X Y
    split
    · next a =>
        have m := (ok.junction tq).resolve_left fun b => diff (unique _ _ _ a b)
        exact ⟨⟨a,ip⟩,m,iq⟩
    next a =>
      have m := (ok.junction sp).resolve_left a
      have j := (ok.junction tq).resolve_right fun b => diff (unique _ _ _ m b)
      exact ⟨⟨j,iq⟩,m,ip⟩
  have m := at_mark (w:=w) (j:=fun n => l n-1) (z:=X) low (data.mono fun _ i => i.1.1)
  have k := at_mark (w:=w) (j:=h) (z:=Y) high (data.mono fun _ i => i.2.1)
  obtain ⟨u,tx⟩ := chart_limit (data.mono fun _ i => i.1.2) m
  obtain ⟨v,ty⟩ := chart_limit (data.mono fun _ i => i.2.2) k
  refine stable_order tx ty ?_ short
  exact Eventually.of_forall fun n => by unfold X Y;split <;> simp

#print axioms endpoints
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
